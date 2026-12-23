import Canon.Lemmas.Links3.Proofs.HigherCategory.ChainSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ChainPair
import Canon.Published3.SegalSpace.MappingSpaceProduct

/-!
# The two edges of a chain of two morphisms

`Canon.MultiSimplicialSpace.pairEdges` takes a chain of two morphisms through the objects `x 0`,
`x 1`, `x 2` to its two edges.  It is the Segal map `Published3.SegalSpace.chainSpace.segalMap` of
the three objects, up to the isomorphisms of the spaces of chains and of the spaces of morphisms.

## Main results

* `Published3.Links.PairEdges.pairEdges_agreement`
* `Published3.Links.PairEdges.isIso_lift_π`
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (pairEdges)

namespace Published3.Links.PairEdges

/-- The product of a family of two objects is their binary product. -/
theorem isIso_lift_π {C : Type*} [Category* C] [CartesianMonoidalCategory C] (F : Fin 2 → C)
    [HasProduct F] : IsIso (lift (Pi.π F 0) (Pi.π F 1)) := by
  refine ⟨Pi.lift (Fin.cons (fst (F 0) (F 1)) (Fin.cons (snd (F 0) (F 1)) finZeroElim)), ?_, ?_⟩
  · refine Pi.hom_ext _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simp
    · simp
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp
    · simp

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}

/-- The edges of a chain along equal maps of ordinals are equal. -/
theorem restrict_congr {a : ℕ} {x : Fin (a + 1) → X.Obj} {y : Fin 2 → X.Obj} {e e' : ⦋1⦌ ⟶ ⦋a⦌}
    (he : e = e') (h : ∀ i, x (e.toOrderHom i) = y i) (h' : ∀ i, x (e'.toOrderHom i) = y i) :
    SegalSpace.chainSpace.restrict e h = SegalSpace.chainSpace.restrict e' h' := by
  subst he
  rfl

/-- The components of the Segal map are the edges between consecutive vertices. -/
theorem segalMap_π {a : ℕ} (x : Fin (a + 1) → X.Obj) (i : Fin a) :
    SegalSpace.chainSpace.segalMap x ≫ Pi.π _ i =
      SegalSpace.chainSpace.restrict (SimplexCategory.mkOfSucc i)
        (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) :=
  Pi.lift_π _ i

/-- **The two edges of a chain of two morphisms** are its image under the Segal map. -/
theorem pairEdges_agreement (x : Fin 3 → X.Obj) :
    pairEdges x ≫ ((MappingSpace.homIso (x 0) (x 1)).hom ⊗ₘ (MappingSpace.homIso (x 1) (x 2)).hom) =
      (ChainSpace.chainSpaceIso x).hom ≫ SegalSpace.chainSpace.segalMap x ≫
        lift (Pi.π _ 0) (Pi.π _ 1) := by
  have h₂ : SimplexCategory.δ (2 : Fin 3) = SimplexCategory.mkOfSucc (0 : Fin 2) := by decide
  have h₀ : SimplexCategory.δ (0 : Fin 3) = SimplexCategory.mkOfSucc (1 : Fin 2) := by decide
  refine (lift_map _ _ _ _).trans (Eq.trans (congrArg₂ lift ?_ ?_)
    ((congrArg _ (comp_lift _ _ _)).trans (comp_lift _ _ _)).symm)
  · exact (ChainSpace.chainArrow_agreement (SimplexCategory.δ (2 : Fin 3)) x).trans
      (congrArg _ ((restrict_congr h₂ _ _).trans (segalMap_π x 0).symm))
  · exact (ChainSpace.chainArrow_agreement (SimplexCategory.δ (0 : Fin 3)) x).trans
      (congrArg _ ((restrict_congr h₀ _ _).trans (segalMap_π x 1).symm))

end Published3.Links.PairEdges
