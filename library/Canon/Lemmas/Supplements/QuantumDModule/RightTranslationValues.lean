/-
The values of the right translations in Jordan's algebra of differential operators.
-/
import Canon.QuantumGroup.QuantumDModule.AdjointAction

/-!
# The values of the right translations

The right translations `∂_▷ : U' → D_U` commute with `U`, and they are the algebra map of
`existsUnique_rightTranslation`: for a map of modules `f : W → U'` and `F_W w = ∑ wᵢ ⊗ dᵢ` the value
at `f(w)` is `∑ dᵢ S(f(wᵢ))`.
-/

open Hopf Hopf.RibbonCompletion Hopf.RibbonCompletion.DiffOp

namespace Supplements.QuantumDModule

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  [𝓡.LOperators]

/-- The value of the right translations at the image of a module. -/
theorem rightTranslation_apply (W : Hopf.FDRep k U) (hW : 𝓡.category W)
    (f : W.V →ₗ[k] (locallyFinitePart k U).1)
    (hf : IsRepHom W.ρ (locallyFinitePart k U).2.2.act f) (w : W.V) :
    rightTranslation 𝓡 (f w) = contract 𝓡 ((locallyFinitePart k U).1.val.toLinearMap ∘ₗ f)
      ((LinearMap.applyₗ w).rTensor 𝓡.DiffOp (functionMatrix 𝓡 W hW)) :=
  mul_map_coadjoint_apply (existsUnique_functions 𝓡).choose_spec.1
    (existsUnique_coadjoint LOperators.hasEnoughModules).choose_spec.1 W hW f hf w

/-- The right translations commute with `U`. -/
theorem commute_rightTranslation (x : U) (y : (locallyFinitePart k U).1) :
    Commute (ofU 𝓡 x) (rightTranslation 𝓡 y) :=
  (ofHeisenberg_coadjoint 𝓡).2.2 x y

end Supplements.QuantumDModule
