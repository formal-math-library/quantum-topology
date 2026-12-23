import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.FreeGenerator
import Canon.Published3.TensorCat.ActionFunctor

/-!
# The action functor of a module category as a balanced functor

## Main results

* `Published3.Links.ActionFunctor.ofOther_ofLeftAction`: for a linear category over a field, the
  balanced functor that the proofs make of a left action is the official one.
-/

universe w v u

namespace Published3.Links.ActionFunctor

open CategoryTheory MonoidalCategory TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [Linear k C] {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]

/-- A left action is right exact and linear in each variable in the sense of the proofs exactly when
it is in the official sense. -/
theorem isRightExactBilinear_iff :
    IsRightExactBilinear k (MonoidalLeftAction.curriedAction C N) ↔
      (∀ c : C, Canon.IsRightExactLinear k (MonoidalLeftAction.actionLeft N c)) ∧
        ∀ n : N, Canon.IsRightExactLinear k (MonoidalLeftAction.actionRight C n : C ⥤ N) :=
  and_congr (forall_congr' fun _ => isRightExactLinear_iff_other)
    (forall_congr' fun _ => isRightExactLinear_iff_other)

/-- **The action functor** of a left module category, as a balanced functor, is the official
one. -/
theorem ofOther_ofLeftAction
    (h₁ : ∀ c : C, Canon.IsRightExactLinear k (MonoidalLeftAction.actionLeft N c))
    (h₂ : ∀ n : N, Canon.IsRightExactLinear k (MonoidalLeftAction.actionRight C n : C ⥤ N)) :
    BalancedFunctor.ofOther (Canon.BalancedFunctor.ofLeftAction h₁ h₂) =
      balancedLeftAction k C N (isRightExactBilinear_iff.mpr ⟨h₁, h₂⟩) :=
  rfl

end Published3.Links.ActionFunctor
