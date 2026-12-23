/-
The Brauer–Picard categorical group exists.
-/
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Basic
import Canon.Lemmas.TensorCat.CompositePostcomp
import Canon.Lemmas.TensorCat.Picard.EquivalenceProduct
import Canon.Lemmas.TensorCat.Picard.InverseUnits
import Canon.Lemmas.TensorCat.Picard.UnitCoherence
import Canon.TensorCat.Picard.BrauerPicard
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The Brauer–Picard categorical group

The invertible objects of the monoidal groupoid of bimodule categories and classes of
equivalences over a finite tensor category `C` form a categorical group, presented by the class
of invertible bimodule categories.

* `TensorCat.EquivClassCat.isInvertible_iff`: a bimodule category is invertible exactly when its
  class is a unit.
* `TensorCat.brauerPicardPresentation`: the presentation.
* `TensorCat.exists_brauerPicardPresentation`: the categorical group `BrPic(C)` exists.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [Field k] {C : FinTensorCat.{u, u, u + 1} k}

namespace EquivClassCat

/-- A bimodule category is invertible exactly when its class is a unit. -/
theorem isInvertible_iff (M : EquivClassCat C C) :
    M.as.IsInvertible ↔ IsUnit (toSkeleton M) :=
  exists_inverse_iff_isUnit M

variable (C) in
/-- The invertible bimodule categories. -/
def invertible : ObjectProperty (EquivClassCat C C) :=
  fun M => M.as.IsInvertible

instance : (invertible C).IsMonoidal where
  prop_unit := FinBimodCat.isInvertible_regular C
  prop_tensor M N hM hN := (isInvertible_iff _).2 (by
    rw [Skeleton.toSkeleton_tensorObj]
    exact ((isInvertible_iff M).1 hM).mul ((isInvertible_iff N).1 hN))

instance : IsCategoricalGroup (invertible C).FullSubcategory where
  all_isIso f := isIso_of_reflects_iso f (invertible C).ι
  isUnit_skeleton x := by
    obtain ⟨X, rfl⟩ : ∃ X, toSkeleton X = x := _root_.Quotient.exists_rep x
    obtain ⟨N, ⟨c⟩, ⟨c'⟩⟩ := X.property
    let Y : (invertible C).FullSubcategory := ⟨⟨N⟩, ⟨X.obj.as, ⟨c'⟩, ⟨c⟩⟩⟩
    obtain ⟨e⟩ :=
      nonempty_iso_of_composite (N := Y.obj) (L := 𝟙_ (EquivClassCat C C)) c
    obtain ⟨e'⟩ := nonempty_iso_of_composite (M := Y.obj) (N := X.obj)
      (L := 𝟙_ (EquivClassCat C C)) c'
    refine isUnit_iff_exists.2 ⟨toSkeleton Y, ?_, ?_⟩
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact _root_.Quotient.sound ⟨(invertible C).isoMk e⟩
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact _root_.Quotient.sound ⟨(invertible C).isoMk e'⟩

end EquivClassCat

open EquivClassCat

variable (C) in
/-- The invertible bimodule categories with the classes of their equivalences, as a presentation
of the Brauer–Picard categorical group. -/
def brauerPicardPresentation :
    BrauerPicardPresentation k C (invertible C).FullSubcategory where
  isCategoricalGroup := inferInstance
  obj X := ⟨X.obj.as, X.property⟩
  map f := rep f.hom
  map_isEquiv f := ⟨Class.rep_isEquivalence f.hom, Class.rep_isEquivalence f.hom⟩
  map_id X := rep_id X.obj
  map_comp f g := rep_comp f.hom g.hom
  map_injective h := ObjectProperty.hom_ext _ (EquivClassCat.hom_ext h)
  map_surjective F hF := ⟨ObjectProperty.homMk (homMk F hF.2), rep_homMk F hF.2⟩
  exists_obj M := ⟨⟨⟨M.1⟩, M.2⟩, 𝟙 M.1, (brauerPicardClass k C).isHom_id M,
    inferInstanceAs (𝟭 M.1.carrier).IsEquivalence⟩
  exists_unit := ⟨𝟙 _, (brauerPicardClass k C).isHom_id _,
    inferInstanceAs (𝟭 C.carrier).IsEquivalence⟩
  tensor X Y := prod X.obj Y.obj
  tensor_isComposite _ _ := trivial
  map_tensor f g := isInduced_rep_tensorHom f.hom g.hom
  map_associator X Y Z := isAssociator_rep_associator X.obj Y.obj Z.obj
  exists_unitor := FinBimodCat.Composite.exists_unitor_equivalence
    (prod (𝟙_ (EquivClassCat C C)) (𝟙_ (EquivClassCat C C))) _ (Class.rep_isEquivalence _) (𝟙 (FinBimodCat.regular C))
    (inferInstanceAs (𝟭 C.carrier).IsEquivalence)

/-- **The Brauer–Picard categorical group exists**: some categorical group is presented by the
invertible bimodule categories over `C`, their equivalences up to isomorphism, the relative
tensor product and its associativity equivalences. -/
theorem exists_brauerPicardPresentation (C : FinTensorCat.{u, u, u + 1} k) :
    ∃ (P : Type (u + 2)) (_ : Category.{u + 2} P) (_ : MonoidalCategory P),
      IsCategoricalGroup P ∧ Nonempty (BrauerPicardPresentation k C P) :=
  ⟨(invertible C).FullSubcategory, inferInstance, inferInstance, inferInstance,
    ⟨brauerPicardPresentation C⟩⟩

end TensorCat
