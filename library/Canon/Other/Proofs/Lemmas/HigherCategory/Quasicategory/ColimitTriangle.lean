import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitUniqueness
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SquareTriangle

/-!
# Triangles of colimit cocones

In a family of triangles with one last side, over which the two other sides are colimit cocones,
the last side is an equivalence.

## Main results

* `SSet.IsColimitCylinder.isEquivalenceEdge_of_triangle`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace SSet

variable {K X : SSet.{u}}

/-- A family of triangles constant on the last side, with the other two sides colimit cylinders,
has an equivalence as last side. -/
theorem IsColimitCylinder.isEquivalenceEdge_of_triangle [Quasicategory X] (T : K ⊗ Δ[2] ⟶ X)
    {z z' : X _⦋0⦌} (e : Edge z z') (h₂ : IsColimitCylinder (K ◁ stdSimplex.δ 2 ≫ T) z)
    (h₁ : IsColimitCylinder (K ◁ stdSimplex.δ 1 ≫ T) z')
    (h₀ : K ◁ stdSimplex.δ 0 ≫ T = snd _ _ ≫ yonedaEquiv.symm e.edge) :
    IsEquivalenceEdge_o e := by
  let L : Homotopy (K ◁ stdSimplex.δ 2 ≫ T) (K ◁ stdSimplex.δ 1 ≫ T) :=
    { h := (α_ _ _ _).hom ≫ K ◁ squareToTriangle ≫ T
      rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim
      h₀ := by
        refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_
        refine congrArg (T.app m) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
        ext a : 3
        show (if (stdSimplex.objEquiv q.2).toOrderHom a = 0 then 0 else Fin.succ 0) =
          (SimplexCategory.δ (2 : Fin 3)).toOrderHom ((stdSimplex.objEquiv q.2).toOrderHom a)
        generalize (stdSimplex.objEquiv q.2).toOrderHom a = b
        fin_cases b <;> rfl
      h₁ := by
        refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_
        refine congrArg (T.app m) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
        ext a : 3
        show (if (stdSimplex.objEquiv q.2).toOrderHom a = 0 then 0 else Fin.succ 1) =
          (SimplexCategory.δ (1 : Fin 3)).toOrderHom ((stdSimplex.objEquiv q.2).toOrderHom a)
        generalize (stdSimplex.objEquiv q.2).toOrderHom a = b
        fin_cases b <;> rfl }
  refine h₂.isEquivalenceEdge (F := ι₀ ≫ K ◁ stdSimplex.δ 2 ≫ T) h₁ L e ?_ ?_
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_
    refine congrArg (T.app m) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
    ext a : 3
    rfl
  · rw [← h₀]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ ?_
    refine congrArg (T.app m) (Prod.ext rfl (stdSimplex.objEquiv.injective ?_))
    ext a : 3
    show (if (1 : Fin 2) = 0 then 0 else ((stdSimplex.objEquiv q.2).toOrderHom a).succ) =
      (SimplexCategory.δ (0 : Fin 3)).toOrderHom ((stdSimplex.objEquiv q.2).toOrderHom a)
    generalize (stdSimplex.objEquiv q.2).toOrderHom a = b
    fin_cases b <;> rfl

end SSet
