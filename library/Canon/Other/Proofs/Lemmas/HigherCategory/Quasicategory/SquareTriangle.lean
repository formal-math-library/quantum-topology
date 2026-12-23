import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# The square over the triangle
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

namespace SSet

/-- The map of the square to the triangle which collapses its side over `0`. -/
def squareToTriangle : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] where
  app m := ↾fun q ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun := fun i ↦ if (stdSimplex.objEquiv q.1).toOrderHom i = 0 then 0
        else ((stdSimplex.objEquiv q.2).toOrderHom i).succ
      monotone' := fun i i' h ↦ by
        dsimp only
        split_ifs with hi hi' hi'
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (le_antisymm (hi' ▸ (stdSimplex.objEquiv q.1).toOrderHom.monotone h)
            (Fin.zero_le _)) hi
        · exact Fin.succ_le_succ_iff.2 ((stdSimplex.objEquiv q.2).toOrderHom.monotone h) })
  naturality _ _ _ := rfl

end SSet
