/-
Based simplicial maps to the classifying simplicial set of the Picard 2-group, through their data.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.CylinderMap
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyBased

/-!
# Based maps and their data

* `TensorCat.BimodClass.NerveData.isPicardBased_ofMap`: based maps have based data.
* `TensorCat.BimodClass.NerveData.exists_based_homotopy_iff`: a based homotopy of based maps is
  data on the cylinder that are constant on the line over the base object.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Published5

universe w v' u'

namespace TensorCat.BimodClass.NerveData

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

section General

variable {J : Type} [Category.{w + 2} J] {S : BimodClass.{w, w, w + 1, w + 2} k C}

/-- A map with value `v` at the object has data with that simplex on it. -/
theorem simplex_mk₀_ofMap (φ : nerve J ⟶ S.sSet) (j : J) :
    (ofMap φ).simplex (ComposableArrows.mk₀ j) = value φ (ComposableArrows.mk₀ j) :=
  ConcreteCategory.congr_hom (congr_app (toMap_ofMap φ) (op ⦋0⦌)) (ComposableArrows.mk₀ j)

end General

variable [IsAlgClosed k] [CharZero k] [BraidedCategory C.carrier] [IsFusion k C.carrier]

/-- Data whose simplices are degenerate at the base vertex are constant. -/
theorem isTrivial_of_simplex_eq {I : Type u'} [Category.{v'} I]
    {D : (picardTwoGroup k C).NerveData I}
    (h : ∀ {n : ℕ} (σ : ComposableArrows I n),
      D.simplex σ = (picardPoint C).pullback _ (OrderHom.const _ (0 : Fin 1))) : D.IsTrivial where
  obj_eq f := congrArg (fun x => x.edge (0 : Fin 2) 1 (by decide)) (h (ComposableArrows.mk₁ f))
  comp_heq {a b c f g l} p := by
    subst p
    exact congr_arg_heq (fun x => x.triangle (i := (0 : Fin 3)) (j := 1) (l := 2) (by decide)
      (by decide)) (h (ComposableArrows.mk₂ f g))
  assoc_heq {a b c d f g l fg gl m} p q p' q' := by
    subst p q q'
    exact congr_arg_heq (fun x => x.tetrahedron (i := (0 : Fin 4)) (j := 1) (l := 2) (m := 3)
      (by decide) (by decide) (by decide)) (h (ComposableArrows.mk₃ f g l))

variable {J : Type} [Category.{w + 2} J] {j : J}

/-- The data of a based map are based. -/
theorem isPicardBased_ofMap {φ : nerve J ⟶ picardNerve C}
    (h : φ.app (op ⦋0⦌) (ComposableArrows.mk₀ j) = picardPoint C) :
    (ofMap (S := picardTwoGroup k C) φ).IsPicardBased j :=
  (simplex_mk₀_ofMap (S := picardTwoGroup k C) φ j).trans h

/-- A based homotopy of based maps is data on the cylinder, constant on the line over the base
object, with the data of the two maps at its ends. -/
theorem exists_based_homotopy_iff {φ₀ φ₁ : nerve J ⟶ picardNerve C}
    (h : φ₀.app (op ⦋0⦌) (ComposableArrows.mk₀ j) = picardPoint C) :
    (∃ K : nerve J ⊗ Δ[1] ⟶ picardNerve C, ι₀ ≫ K = φ₀ ∧ ι₁ ≫ K = φ₁ ∧
      (Subcomplex.ofSimplex (X := nerve J) (n := 0) (ComposableArrows.mk₀ j)).ι ▷ Δ[1] ≫ K =
        fst _ _ ≫ (Subcomplex.ofSimplex (X := nerve J) (n := 0) (ComposableArrows.mk₀ j)).ι ≫
          φ₀) ↔
    ∃ D : (picardTwoGroup k C).NerveData (J × Fin 2),
      (D.comap (Prod.sectR j (Fin 2))).IsTrivial ∧
        D.comap (Prod.sectL J 0) = ofMap φ₀ ∧ D.comap (Prod.sectL J 1) = ofMap φ₁ := by
  have hv : ∀ {n : ℕ}, value (S := picardTwoGroup k C) φ₀ (n := n) ((Functor.const _).obj j) =
      (picardPoint C).pullback _ (OrderHom.const _ (0 : Fin 1)) := fun {n} =>
    (value_const (S := picardTwoGroup k C) φ₀ j).trans
      (congrArg (fun x : (picardTwoGroup k C).Simplex (Fin 1) =>
        x.pullback _ (OrderHom.const _ (0 : Fin 1))) h)
  refine (exists_homotopy_iff (S := picardTwoGroup k C) φ₀ φ₁ j).trans
    (exists_congr fun D => ⟨?_, ?_⟩)
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨isTrivial_of_simplex_eq fun σ => (h₂ σ).trans hv, ?_, ?_⟩
    · rw [← h₀, ofMap_toMap]
    · rw [← h₁, ofMap_toMap]
  · rintro ⟨h₂, h₀, h₁⟩
    exact ⟨(congrArg toMap h₀).trans (toMap_ofMap φ₀),
      (congrArg toMap h₁).trans (toMap_ofMap φ₁),
      fun τ => (h₂.simplex_eq τ _).trans hv.symm⟩

end TensorCat.BimodClass.NerveData

end
