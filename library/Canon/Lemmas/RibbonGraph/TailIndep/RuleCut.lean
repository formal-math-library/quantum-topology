/-
Replacing one tail of a system of tails by a tail with the same band: bands, feet and bottoms.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.NarrowCut
import Canon.Lemmas.RibbonGraph.TailIndep.Ruled

/-!
# Replacing a tail by a tail with the same band

The feet of a system of tails of a ribbon diagram depend only on the columns, the widths and the
places of the bands on the centre line of the bottom face. So when one tail of a system is
replaced by a tail with the same column, width and place, for instance by the tail with the core
and the rows of its ruled part replaced (`RibbonGraphB.Diagram.Tail.rule`), the feet, the order of
the feet and the bottom of the cut diagram are not changed.

Narrowing the bands commutes with replacing a tail of a system
(`RibbonGraphB.Diagram.TailSystem.narrow_update`).
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

variable (τ : D.TailSystem) {c : Fin D.graph.coupons} {T : D.Tail c}

/-- Narrowing the bands of a system with one tail replaced. -/
theorem narrow_update (T : D.Tail c) (u : Fin D.graph.coupons → ℝ) :
    TailSystem.narrow (Function.update τ c T) u =
      Function.update (τ.narrow u) c (T.narrow (u c)) := by
  funext c'
  rcases eq_or_ne c' c with rfl | hne
  · rw [narrow_apply, Function.update_self, Function.update_self]
  · rw [narrow_apply, Function.update_of_ne hne, Function.update_of_ne hne, narrow_apply]

/-- Replacing a tail by a tail with the same place on the centre line of the bottom face does not
change the places of the tails of the system. -/
theorem update_shift (hs : T.shift = (τ c).shift) (c' : Fin D.graph.coupons) :
    (Function.update τ c T c').shift = (τ c').shift := by
  rcases eq_or_ne c' c with rfl | hne
  · rw [Function.update_self, hs]
  · rw [Function.update_of_ne hne]

section Feet

variable (hcol : T.column = (τ c).column) (hw : T.halfWidth = (τ c).halfWidth)
  (hs : T.shift = (τ c).shift)

include hcol hw hs

/-- Replacing a tail by a tail with the same column, width and place on the centre line of the
bottom face does not move the feet. -/
theorem foot_update (ℓ : D.graph.Leg) : TailSystem.foot (Function.update τ c T) ℓ = τ.foot ℓ := by
  unfold foot
  rw [legColumn_update τ hcol hw, update_shift τ hs]

/-- Replacing a tail by a tail with the same column, width and place on the centre line of the
bottom face does not change the set of feet. -/
theorem feet_update : TailSystem.feet (Function.update τ c T) = τ.feet := by
  unfold feet
  rw [show TailSystem.foot (Function.update τ c T) = τ.foot from
    funext (foot_update τ hcol hw hs)]

/-- Replacing a tail by a tail with the same column, width and place on the centre line of the
bottom face does not move the left ends of the intervals that hold the feet of the coupons. -/
theorem footLeft_update (c' : Fin D.graph.coupons) :
    TailSystem.footLeft (Function.update τ c T) c' = τ.footLeft c' := by
  unfold footLeft
  rw [update_shift τ hs, update_column τ hcol, update_halfWidth τ hw]

/-- Replacing a tail by a tail with the same column, width and place on the centre line of the
bottom face does not move the right ends of the intervals that hold the feet of the coupons. -/
theorem footRight_update (c' : Fin D.graph.coupons) :
    TailSystem.footRight (Function.update τ c T) c' = τ.footRight c' := by
  unfold footRight
  rw [update_shift τ hs, update_column τ hcol, update_halfWidth τ hw]

variable {τ}

/-- If the feet of a system of tails lie to the right of the points of the bottom of the diagram,
they still do when a tail is replaced by a tail with the same column, width and place on the centre
line of the bottom face. -/
theorem IsRightFooted.update (h : τ.IsRightFooted) :
    TailSystem.IsRightFooted (Function.update τ c T) := fun a ha c' => by
  rw [footLeft_update τ hcol hw hs]
  exact h a ha c'

/-- A list that holds the coupons in the order of their feet still does so when a tail is replaced
by a tail with the same column, width and place on the centre line of the bottom face. -/
theorem IsFootOrder.update {σ : List (Fin D.graph.coupons)} (h : τ.IsFootOrder σ) :
    TailSystem.IsFootOrder (Function.update τ c T) σ :=
  ⟨h.1, h.2.imp fun {c₁ c₂} h12 => by
    rw [footRight_update τ hcol hw hs, footLeft_update τ hcol hw hs]
    exact h12⟩

end Feet

end TailSystem

end Diagram

end RibbonGraphB
