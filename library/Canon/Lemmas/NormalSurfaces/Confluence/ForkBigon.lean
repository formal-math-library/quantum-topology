/-
Two reductions of a state with a bigon.
-/
import Canon.Lemmas.NormalSurfaces.Confluence.Slide

/-!
# Two reductions of a state with a bigon

Let two bigon fills of one state be linked below its weight, and let so be fills of bigons on the
two sides of a flip.  Then every two reductions of a state with a bigon are linked below it: each
is linked to the fill of that bigon.

* `NormalSurfaces.State.linkedBelow_of_bigonFill`: the reduction to the two kinds of fills.
-/

open Relation

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {x a b : State g N}

/-- **Two reductions of a state with a bigon are linked below it**, when fills of bigons in one
state and on the two sides of a flip are. -/
theorem linkedBelow_of_bigonFill
    (hone : ∀ {y a b : State g N}, y.IsSpherical → BigonFill y a → BigonFill y b →
      LinkedBelow y.weight a b)
    (hflip : ∀ {y z a b : State g N}, Flip y z → BigonFill y a → BigonFill z b →
      LinkedBelow y.weight a b)
    (hx : x.IsSpherical) {c : State g N} (hc : BigonFill x c) (ha : Reduction x a)
    (hb : Reduction x b) : LinkedBelow x.weight a b := by
  have key : ∀ {a}, Reduction x a → LinkedBelow x.weight c a := by
    rintro a ⟨y, rfl | hf, hy⟩
    · exact hone hx hc hy
    · exact hflip hf hc hy
  exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (key ha)) (key hb)

end NormalSurfaces.State
