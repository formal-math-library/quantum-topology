import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FramedTheories
import Canon.CobordismLurie.FullyDualizableAction

/-!
# The action of the orthogonal group on fully dualizable objects exists

By the cobordism hypothesis the framed theories with values in a symmetric monoidal
`(∞, n)`-category are its fully dualizable objects. So the action of `O(n)` on theories is one on
these objects.

## Main results

* `Supplements.exists_isFullyDualizableAction`
-/

universe w

open CategoryTheory HigherCat CobordismLurie

namespace Supplements

/-- **The orthogonal group acts on the fully dualizable objects** of every symmetric monoidal
`(∞, n)`-category with `n ≥ 1`. -/
theorem exists_isFullyDualizableAction {n : ℕ} (hn : 1 ≤ n)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (hC : IsSymmetricMonoidalComplete C) :
    ∃ A e, IsFullyDualizableAction C hC A e :=
  have ⟨φ, hι, hφ⟩ := AnyUniverse.exists_equivalence_liftedEvalPoint hn hC
  ⟨framedTheoriesMod n C, φ, hn, hφ, hι ▸ .refl _⟩

end Supplements
