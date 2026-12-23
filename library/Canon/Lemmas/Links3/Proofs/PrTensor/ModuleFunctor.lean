import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Basic
import Canon.PrTensor.DeligneKelly

/-!
# Cocontinuous module functors

Some proofs use the property `Canon.isCocontinuousModuleFunctor` of a module functor, which is
linear by definition: its underlying functor preserves small colimits. For functors between
categories in the presentable setting the official notion is `PrTensor.IsCocontinuousLinear`, which
asks for linearity as well. The two agree for all module functors.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.ModuleFunctor

universe u u₁

variable {k : Type u} [Field k] {C : Type u₁} [Category.{u} C] [MonoidalCategory C]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]

/-- **Cocontinuous module functors.** A module functor is cocontinuous exactly when its underlying
functor is cocontinuous linear. -/
theorem isCocontinuousModuleFunctor_iff (F : Canon.ModuleFunctor k C M L) :
    Canon.isCocontinuousModuleFunctor k C M L F ↔ PrTensor.IsCocontinuousLinear k F.functor :=
  ⟨fun h => ⟨F.additive, F.linear, h⟩, fun h => h.2.2⟩

end Published3.Links.ModuleFunctor
