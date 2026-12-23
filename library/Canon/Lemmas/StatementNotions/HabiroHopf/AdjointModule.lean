/-
The adjoint action of a Hopf algebra over a commutative ring.
-/
import Canon.Hopf.Adjoint
import Canon.Lemmas.CategoryTheory.Monoidal.ModuleHopf
import Canon.StatementNotions.HabiroHopf

/-!
# The adjoint action among modules

## Main results

* `StatementNotions.adjointAction_moduleHopf`: for a Hopf algebra over a commutative ring, the adjoint
  action formed in the braided category of modules is the usual one.
-/

universe u

open CategoryTheory MonoidalCategory
open scoped MonObj HopfObj TensorProduct

namespace StatementNotions

variable (R : Type u) [CommRing R] (H : Type u) [Ring H] [HopfAlgebra R H]

/-- **The adjoint action of a Hopf algebra over a commutative ring**, formed in the braided category
of modules, is `x ⊗ y ↦ ∑ x₁ y S(x₂)`. -/
theorem adjointAction_moduleHopf (x y : H) :
    (@adjointAction (ModuleCat.{u} R) _ _ _ (.of R H) (moduleHopf R H) 1).hom (x ⊗ₜ[R] y) =
      Hopf.adjoint R x y := by
  let := moduleHopf R H
  let X : ModuleCat.{u} R := .of R H
  have h : ((α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ (μ[X] ⊗ₘ 𝒮[X]) ≫ μ[X]).hom ∘ₗ
      (TensorProduct.mk R (H ⊗[R] H) H).flip y =
        LinearMap.mul' R H ∘ₗ TensorProduct.map (LinearMap.mulRight R y) (HopfAlgebra.antipode R) :=
    TensorProduct.ext' fun _ _ => rfl
  exact LinearMap.congr_fun h (Coalgebra.comul x)

end StatementNotions
