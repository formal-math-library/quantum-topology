import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom.Adjoint
import Canon.Other.Proofs.Lemmas.Category.ModuleCategory.RightAdjoint

/-!
# The module functor structure on a right adjoint

The right adjoint of a module functor over a rigid monoidal category is a module functor. The
structure that the proof of the Morita theorems uses is the published one.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.RightAdjointLeftLinear

universe v v₁ v₂ u u₁ u₂

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₁} [Category.{v₁} M]
  [MonoidalLeftAction C M] {N : Type u₂} [Category.{v₂} N] [MonoidalLeftAction C N]
  {F : M ⥤ N} [F.LeftLinear C] {U : N ⥤ M}

/-- The two module functor structures on a right adjoint of a module functor are equal. -/
theorem rightAdjointLeftLinear_eq [RigidCategory C] (adj : F ⊣ U) :
    Canon.rightAdjointLeftLinear adj = adj.rightAdjointLeftLinear (C := C) :=
  rfl

end Published3.Links.RightAdjointLeftLinear
