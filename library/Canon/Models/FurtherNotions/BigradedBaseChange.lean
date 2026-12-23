/-
Matrices over the coefficient ring of a bigraded complex after a change of the ring.
-/
import Canon.Lemmas.StatementNotions.BorderedKnot.HomotopyEquivalence

/-!
# Maps of bigraded complexes after a change of coefficients

A matrix over `F[v]` between the bases of two bigraded complexes gives a linear map over every ring
with a map from `F[v]`: the value at `v = 1` and the value at `v = 0` are such changes of the ring.

This file contains lemmas and an auxiliary definition for them only.

## Main definitions

* `FurtherNotions.BigradedBaseChange.baseMap`: the linear map of a matrix.
-/

namespace FurtherNotions

namespace BigradedBaseChange

open BorderedKnot BigradedVComplex Polynomial

set_option maxSynthPendingDepth 3

attribute [local instance] Classical.propDecidable

variable {w : ℚ} {C C' C'' : BigradedVComplex w} {R : Type*} [CommRing R] (φ : (ZMod 2)[X] →+* R)

/-- The linear map over `R` whose matrix is the image of a matrix over `F[v]`. -/
noncomputable def baseMap (P : Matrix C.Gen C'.Gen (ZMod 2)[X]) :
    (C.Gen →₀ R) →ₗ[R] C'.Gen →₀ R :=
  Finsupp.linearCombination _ fun g => ∑ h, Finsupp.single h (φ (P g h))

/-- The coordinates of an image. -/
theorem baseMap_apply (P : Matrix C.Gen C'.Gen (ZMod 2)[X]) (z : C.Gen →₀ R) (h : C'.Gen) :
    baseMap φ P z h = ∑ g, z g * φ (P g h) := by
  rw [baseMap, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single h, Finsupp.single_eq_same,
    smul_eq_mul]
  · exact fun k _ hk => Finsupp.single_eq_of_ne hk.symm
  · simp

/-- The map of a product. -/
theorem baseMap_mul (P : Matrix C.Gen C'.Gen (ZMod 2)[X]) (Q : Matrix C'.Gen C''.Gen (ZMod 2)[X]) :
    baseMap φ (P * Q) = baseMap φ Q ∘ₗ baseMap φ P := by
  refine LinearMap.ext fun z => Finsupp.ext fun k => ?_
  simp only [LinearMap.comp_apply, baseMap_apply, Matrix.mul_apply, map_sum, map_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- The map of a sum. -/
theorem baseMap_add (P Q : Matrix C.Gen C'.Gen (ZMod 2)[X]) :
    baseMap φ (P + Q) = baseMap φ P + baseMap φ Q := by
  refine LinearMap.ext fun z => Finsupp.ext fun k => ?_
  simp only [LinearMap.add_apply, Finsupp.add_apply, baseMap_apply, Matrix.add_apply, map_add,
    mul_add, Finset.sum_add_distrib]

/-- The map of the identity. -/
theorem baseMap_one : baseMap φ (1 : Matrix C.Gen C.Gen (ZMod 2)[X]) = LinearMap.id := by
  refine LinearMap.ext fun z => Finsupp.ext fun k => ?_
  rw [baseMap_apply, Finset.sum_eq_single k (fun g _ hg => by simp [hg]) (by simp)]
  simp

/-- The coordinates of the image of a basis element. -/
theorem baseMap_single (P : Matrix C.Gen C'.Gen (ZMod 2)[X]) (g : C.Gen) (h : C'.Gen) :
    baseMap φ P (Finsupp.single g 1) h = φ (P g h) := by
  rw [baseMap_apply, Finset.sum_eq_single g (fun k _ hk => by simp [hk]) (by simp)]
  simp

end BigradedBaseChange

end FurtherNotions
