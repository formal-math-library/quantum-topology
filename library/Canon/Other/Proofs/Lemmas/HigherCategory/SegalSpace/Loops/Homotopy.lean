import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Diagram.Path
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Segal

/-!
# Homotopy invariance of maps of loops

Two maps in one component of the mapping space are the two ends of a map into the paths of the
target, and the ends of paths are levelwise weak equivalences. So one of two such maps is a weak
equivalence on loops as soon as the other is.

## Main results

* `Canon.MultiSimplicialSpace.isLevelwiseWeakEquivalence_loopsMap_iff_of_π₀_eq`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

/-- Maps in one component of the mapping space are the ends of a map into paths. -/
theorem pathDiagram.exists_eval_eq_of_π₀_eq {J : Type} [SmallCategory J] {X Z : J ⥤ SSet.{u}}
    (hZ : IsInjectivelyFibrant Z) {f g : X ⟶ Z}
    (h : SSet.π₀.mk (mapSpace.ofHom f) = SSet.π₀.mk (mapSpace.ofHom g)) :
    ∃ q : X ⟶ pathDiagram Z, q ≫ pathDiagram.eval Z 0 = f ∧ q ≫ pathDiagram.eval Z 1 = g := by
  obtain ⟨H, h₀, h₁⟩ := mapSpace.exists_homotopy_of_π₀_eq hZ h
  let q : X ⟶ pathDiagram Z :=
    { app := fun j ↦ curry ((β_ (Δ[1] : SSet.{u}) (X.obj j)).hom ≫ H.app j)
      naturality := fun j j' b ↦ uncurry_injective (by
        rw [uncurry_natural_left, uncurry_curry]
        refine Eq.trans ?_ (uncurry_natural_right _ _).symm
        rw [uncurry_curry, BraidedCategory.braiding_naturality_right_assoc, Category.assoc]
        exact congrArg (_ ≫ ·) (H.naturality b)) }
  refine ⟨q, ?_, ?_⟩ <;> ext j : 2 <;> refine (comp_evalVertex _ _).trans ?_ <;>
    rw [uncurry_curry, ← Category.assoc]
  · refine Eq.trans ?_ (h₀ j)
    exact congrArg (· ≫ H.app j) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  · refine Eq.trans ?_ (h₁ j)
    exact congrArg (· ≫ H.app j) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

namespace MultiSimplicialSpace

variable {k : ℕ} {X Y : MultiSimplicialSpace.{u} (k + 1)}

/-- Whether a map into an injectively fibrant space is a weak equivalence on loops only depends on
its component. -/
theorem isLevelwiseWeakEquivalence_loopsMap_iff_of_π₀_eq (hY : IsInjectivelyFibrant Y)
    {f g : X ⟶ Y} (h : SSet.π₀.mk (mapSpace.ofHom f) = SSet.π₀.mk (mapSpace.ofHom g))
    (c : X.Object) :
    IsLevelwiseWeakEquivalence (loopsMap (k := k) (n := 1) f c) ↔
      IsLevelwiseWeakEquivalence (loopsMap (k := k) (n := 1) g c) := by
  obtain ⟨q, rfl, rfl⟩ := pathDiagram.exists_eval_eq_of_π₀_eq hY h
  have hK := IsInjectivelyFibrant.kanComplex_obj hY
  have he : ∀ e, IsLevelwiseWeakEquivalence (loopsMap (k := k) (n := 1) (pathDiagram.eval Y e)
      (Object.map q c)) := fun e ↦
    isLevelwiseWeakEquivalence_loopsMapTo (pathDiagram.isInjectivelyFibrant hY) hY
      (pathDiagram.isLevelwiseWeakEquivalence_eval hK e)
      (rfl : Object.map (pathDiagram.eval Y e) (Object.map q c) = _)
  have key : ∀ e, IsLevelwiseWeakEquivalence
      (loopsMap (k := k) (n := 1) (q ≫ pathDiagram.eval Y e) c) ↔
        IsLevelwiseWeakEquivalence (loopsMap (k := k) (n := 1) q c) := fun e ↦ by
    have hq : loopsMap (k := k) (n := 1) (q ≫ pathDiagram.eval Y e) c =
        loopsMap (k := k) (n := 1) q c ≫
          loopsMap (k := k) (n := 1) (pathDiagram.eval Y e) (Object.map q c) :=
      NatTrans.ext (funext fun _ ↦ SSet.hom_ext fun _ ↦
        ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl)
    rw [hq]
    refine forall_congr' fun j ↦ ?_
    rw [NatTrans.comp_app]
    exact IsWeakEquivalence.comp_iff_left (he e j)
  exact (key 0).trans (key 1).symm

end MultiSimplicialSpace

end Canon
