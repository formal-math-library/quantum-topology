/-
Module functors compose, and a braided category is invertible over itself.
-/
import Canon.Lemmas.TensorCat.Picard.BraidedUnit
import Canon.TensorCat.Picard.ModuleCat

/-!
# Basic closure properties of module functors

* `TensorCat.SemisimpleModuleCat.isModuleFunctor_id`, `isModuleFunctor_comp`: identities and
  composites of module functors are module functors.
* `TensorCat.SemisimpleModuleCat.isInvertible_self`: the category itself is invertible.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]

namespace SemisimpleModuleCat

/-- The identity is a module functor. -/
theorem isModuleFunctor_id (M : SemisimpleModuleCat k C) : IsModuleFunctor (𝟙 M.toBimod) :=
  fun _ _ => rfl

/-- Module functors compose. -/
theorem isModuleFunctor_comp {M N P : SemisimpleModuleCat k C} {F : M.toBimod ⟶ N.toBimod}
    {G : N.toBimod ⟶ P.toBimod} (hF : IsModuleFunctor F) (hG : IsModuleFunctor G) :
    IsModuleFunctor (F ≫ G) := fun m x => by
  have h₁ := congrArg G.toFunctor.map (hF m x)
  exact congrArg₂ (· ≫ ·) h₁ (hG (F.toFunctor.obj m) x)

variable [IsSemisimple C.carrier]

/-- The category itself is invertible as a module category. -/
theorem isInvertible_self : (self C).IsInvertible :=
  ⟨self C, ⟨⟨selfComposite (self C), isModuleComposite_selfComposite (self C)⟩⟩⟩

end SemisimpleModuleCat

end TensorCat

end
