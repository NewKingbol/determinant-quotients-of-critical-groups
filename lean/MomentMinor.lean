module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Orbit coefficients and period relations

The orbit calculation tests an equation on the free orbits by applying an
additive coefficient functional and weighting each row by its dimension.

A minor from two expressions in a regular pair is divisible by the common
multiplier. The period polynomials in separate variables form such a pair
even when the coefficient ring has zero divisors.
-/

public section

namespace MomentMinor

section Orbits

variable {ι R F : Type*} [Fintype ι] [CommRing R] [CommRing F]

/-- Column cancellation for a coefficient supported on the free orbits.
The residual terms come from orbits with nontrivial stabilizer. -/
theorem orbit_coefficient (ε : R →+* F) (β : R →+ F) (degree : ι → F)
    (A : ι → ι → R) (w residual out : ι → R)
    (hdegree : ∀ j, ∑ i, degree i * ε (A i j) = 0)
    (hlow : ∀ j v, β (v * w j) = ε v * β (w j))
    (hres : ∀ i, β (residual i) = 0)
    (heq : ∀ i, out i = (∑ j, A i j * w j) + residual i) :
    ∑ i, degree i * β (out i) = 0 := by
  simp only [heq, map_add, hres, add_zero, map_sum, hlow, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hdegree, zero_mul, Finset.sum_const_zero]

end Orbits

section Elimination

variable {R T : Type*} [CommRing R] [CommRing T]
variable {U V L f g a b c d : R}

/-- Eliminate the two relations without dividing by the common multiplier. -/
theorem minor_dvd (hU : IsLeftRegular U) (hV : ∀ w : R, U ∣ V * w → U ∣ w)
    (hf : L * f = U * a + V * b) (hg : L * g = U * c + V * d) :
    L ∣ a * d - b * c := by
  have h : U ∣ V * (d * f - b * g) := by
    refine ⟨a * g - c * f, ?_⟩
    linear_combination g * hf - f * hg
  obtain ⟨k, hk⟩ := hV _ h
  refine ⟨k, hU ?_⟩
  change U * (a * d - b * c) = U * (L * k)
  linear_combination L * hk - d * hf + b * hg

/-- Every augmentation annihilating the multiplier annihilates the minor. -/
theorem minor_zero (hU : IsLeftRegular U) (hV : ∀ w : R, U ∣ V * w → U ∣ w)
    (ε : R →+* T) (hL : ε L = 0)
    (hf : L * f = U * a + V * b) (hg : L * g = U * c + V * d) :
    ε a * ε d - ε b * ε c = 0 := by
  obtain ⟨k, hk⟩ := minor_dvd hU hV hf hg
  rw [← map_mul, ← map_mul, ← map_sub, hk, map_mul, hL, zero_mul]

end Elimination

open Polynomial

section Regularity

variable {D : Type*} [CommRing D]

/-- A monic polynomial in the first variable acts injectively coefficientwise. -/
theorem regular_C {P : D[X]} (hp : P.Monic) : IsLeftRegular (C P : D[X][X]) := by
  intro f g h
  rw [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]
  intro i
  have hi := congrArg (fun p : D[X][X] => p.coeff i) h
  simp only [coeff_C_mul] at hi
  exact hp.isRegular.1 hi

/-- A monic polynomial stays regular after reducing its coefficients modulo U. -/
theorem regular_mod_C (U : D) {V : D[X]} (hv : V.Monic) (w : D[X])
    (h : C U ∣ V * w) : C U ∣ w := by
  let π := Ideal.Quotient.mk (Ideal.span {U})
  have ker (p : D[X]) : C U ∣ p ↔ p.map π = 0 := by
    rw [C_dvd_iff_dvd_coeff, AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]
    simp only [coeff_map, coeff_zero, π, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
  rw [ker, Polynomial.map_mul] at h
  exact (ker w).mpr ((hv.map π).mul_right_eq_zero_iff.mp h)

end Regularity

section Periods

variable {D : Type*} [CommRing D]

/-- Evaluation at one in both variables. -/
noncomputable def augmentation : D[X][X] →+* D :=
  (evalRingHom (1 : D)).comp (evalRingHom (1 : D[X]))

/-- Two cyclic period relations, valid over any commutative ring. -/
theorem period_minor_zero {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    {L f g a b c d : D[X][X]} (hL : augmentation L = 0)
    (hf : L * f = C ((X : D[X]) ^ n - 1) * a + (X ^ m - 1) * b)
    (hg : L * g = C ((X : D[X]) ^ n - 1) * c + (X ^ m - 1) * d) :
    augmentation a * augmentation d - augmentation b * augmentation c = 0 := by
  exact minor_zero (regular_C (monic_X_pow_sub_one hn))
    (regular_mod_C _ (monic_X_pow_sub_one hm)) augmentation hL hf hg

end Periods

section MixedOrders

/-- With source orders h and k and target orders n and m, the
    determinant of the unscaled coordinates picks up the factor n*m
    after cancellation of the smaller source order k. -/
theorem mixed_orders {R : Type*} [CommRing R]
    {h k n m a b c d u v w z : R} (hk : IsLeftRegular k)
    (ha : n * a = h * u) (hb : m * b = h * w)
    (hc : n * c = k * v) (hd : m * d = k * z)
    (hminor : k ∣ a * d - b * c) :
    n * m ∣ h * (u * z - v * w) := by
  obtain ⟨q, hq⟩ := hminor
  refine ⟨q, hk ?_⟩
  change k * (h * (u * z - v * w)) = k * (n * m * q)
  calc
    _ = (h * u) * (k * z) - (h * w) * (k * v) := by ring
    _ = n * m * (a * d - b * c) := by rw [← ha, ← hd, ← hb, ← hc]; ring
    _ = _ := by rw [hq]; ring

end MixedOrders

#print axioms orbit_coefficient
#print axioms minor_dvd
#print axioms minor_zero
#print axioms regular_C
#print axioms regular_mod_C
#print axioms period_minor_zero
#print axioms mixed_orders

end MomentMinor
