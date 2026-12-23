/-
Graded vector spaces concentrated in degree zero.
-/
import Canon.Published5.SignedBraiding
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Graded vector spaces concentrated in degree zero

## Main results

* `Published5.isFiniteDimensional_of_subsingleton`: a graded vector space concentrated in degree
  `0` is finite dimensional when its part of degree `0` is.
* `Published5.signedBraiding_of_subsingleton`: the signed braiding with a graded vector space
  concentrated in degree `0` has no sign.
* `Published5.isInternal_of_subsingleton`: a graded vector space concentrated in degree `0` is the
  direct sum of its parts of given multidegrees, when everything has the same multidegree.
-/

open CategoryTheory GradedObject.Monoidal MonoidalCategory

open scoped DirectSum TensorProduct

universe u

noncomputable section

namespace Published5

variable {K : Type u} [Field K]

/-- A graded vector space concentrated in degree `0` is finite dimensional when its part of degree
`0` is. -/
theorem isFiniteDimensional_of_subsingleton {V : GradedObject ℤ (ModuleCat.{u} K)}
    (h : ∀ i ≠ 0, Subsingleton (V i)) (h₀ : Module.Finite K (V 0)) :
    GradedObject.isFiniteDimensional ℤ K V := by
  refine Module.Finite.of_surjective (DirectSum.lof K ℤ (fun i => V i) 0) fun x => ⟨x 0, ?_⟩
  refine DFinsupp.ext fun i => ?_
  by_cases hi : i = 0
  · subst hi
    exact DFinsupp.single_eq_same
  · have := h i hi
    exact Subsingleton.elim _ _

/-- The signed braiding with a graded vector space concentrated in degree `0` has no sign. -/
theorem signedBraiding_of_subsingleton (r : ℕ) {V : GradedObject ℤ (ModuleCat.{u} K)}
    (h : ∀ i ≠ 0, Subsingleton (V i)) (W : GradedObject ℤ (ModuleCat.{u} K)) :
    signedBraiding r V W = (β_ V W).hom := by
  funext j
  refine tensorObj_ext (X₁ := V) (X₂ := W) _ _ fun k l hkl => ?_
  have h₁ : ιTensorObj V W k l j hkl ≫ signedBraiding r V W j = ((r - 1 : ℤ) * k * l).negOnePow •
      ((β_ (V k) (W l)).hom ≫ ιTensorObj W V l k j (by rw [add_comm, hkl])) :=
    ι_tensorObjDesc _ _ _ _
  have h₂ : ιTensorObj V W k l j hkl ≫ (braiding V W).hom j =
      (β_ (V k) (W l)).hom ≫ ιTensorObj W V l k j (by rw [add_comm, hkl]) :=
    ι_tensorObjDesc (X₁ := V) (X₂ := W) (fun k l h => (β_ (V k) (W l)).hom ≫
      ιTensorObj W V l k j (by rw [add_comm, h])) k l hkl
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  by_cases hk : k = 0
  · have hs : ((r - 1 : ℤ) * k * l).negOnePow = 1 := by
      rw [hk, mul_zero, zero_mul, Int.negOnePow_zero]
    rw [hs, one_smul]
  · have := h k hk
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    rw [Subsingleton.elim x 0, TensorProduct.zero_tmul, map_zero, map_zero]

/-- A graded vector space concentrated in degree `0` is the direct sum of its parts of given
multidegrees, when everything has the multidegree `c`. -/
theorem isInternal_of_subsingleton {V : GradedObject ℤ (ModuleCat.{u} K)}
    (h : ∀ i ≠ 0, Subsingleton (V i)) {n : ℕ} (c : Fin n → ℤ) (hc : ∑ i, c i = 0) (m : ℤ) :
    DirectSum.IsInternal fun k : {k : Fin n → ℤ // ∑ i, k i = m} =>
      (if k.1 = c then ⊤ else ⊥ : Submodule K (V m)) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  by_cases hm : m = 0
  · subst hm
    refine ⟨fun k => ?_, top_le_iff.1 (le_iSup_of_le ⟨c, hc⟩ (if_pos rfl).ge)⟩
    by_cases hk : k.1 = c
    · refine Disjoint.mono_right (iSup₂_le fun l hl => ?_) disjoint_bot_right
      exact (if_neg fun h => hl (Subtype.ext (h.trans hk.symm))).le
    · exact Disjoint.mono_left (if_neg hk).le disjoint_bot_left
  · have := h m hm
    exact ⟨fun k => by simp [Subsingleton.elim (ite _ _ _) ⊥], Subsingleton.elim _ _⟩

/-- The parts of the unit of graded vector spaces whose degree is not `0` are zero. -/
theorem subsingleton_tensorUnit (i : ℤ) (hi : i ≠ 0) :
    Subsingleton ((𝟙_ (GradedObject ℤ (ModuleCat.{u} K)) : GradedObject ℤ (ModuleCat.{u} K)) i) :=
  ModuleCat.subsingleton_of_isZero
    (isInitialTensorUnitApply (C := ModuleCat.{u} K) i hi).isZero

end Published5
