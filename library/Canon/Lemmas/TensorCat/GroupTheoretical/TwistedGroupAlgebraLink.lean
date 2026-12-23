/-
The algebras A(L, ψ) are twisted group algebras.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.TwistedAlgebraModules
import Canon.TensorCat.VecG.TwistedGroupAlgebra

/-!
# `A(L, ψ)` as a twisted group algebra

* `TensorCat.isTwistedGroupAlgebra_twistedGroupAlgebra`: the algebra `A(L, ψ)` meets the
  hypotheses of the lemmas on modules over twisted group algebras.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory groupCohomology VecG

universe w

/-- `A(L, ψ)` is a twisted group algebra of `L` in the sense of the lemmas on its modules. -/
theorem isTwistedGroupAlgebra_twistedGroupAlgebra {k : Type w} [Field k] {G : Type} [Group G]
    (ω : mulCocycles₃ G kˣ) (L : Subgroup G) [Finite L] (ψ : L → L → kˣ)
    (hψ : IsTwistedCochain ω L ψ) :
    RightAction.IsTwistedGroupAlgebra (twistedGroupAlgebra ω L ψ hψ).X L ψ (Equiv.refl L) where
  deg_eq _ := rfl
  mat_mul a b := by
    classical
    exact (mat_twistedMul ω L ψ (a, b) (a * b)).trans (if_pos rfl)

end TensorCat
