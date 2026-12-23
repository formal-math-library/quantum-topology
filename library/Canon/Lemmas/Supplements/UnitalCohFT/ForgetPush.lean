/-
The push-forward along the map that forgets the last point.
-/
import Canon.AlgebraicGeometry.Moduli.UnitalCohFT

/-!
# The push-forward along the forgetful map

## Main results

* `Supplements.forgetPush_eq`: the only class dual to a given one is its push-forward.
-/

open ModuliIntersectionData

namespace Supplements

/-- The only class that is a push-forward of a class `α` by duality is the push-forward of `α`. -/
theorem forgetPush_eq {M : ModuliIntersectionData.{1}} {g n : ℕ} {h : 2 < 2 * g + n}
    {α : ComplexCohomology (M.space g (n + 1))} {β : ComplexCohomology (M.space g n)}
    (hβ : IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β)
    (hu : ∀ β', IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β' → β' = β) :
    UnitalCohFT.forgetPush h α = β := by
  have e : ∃! β, IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n) α β :=
    ⟨β, hβ, hu⟩
  rw [UnitalCohFT.forgetPush, dif_pos e]
  exact hu _ e.exists.choose_spec

end Supplements
