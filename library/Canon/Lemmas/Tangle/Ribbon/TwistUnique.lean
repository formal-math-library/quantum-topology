/-
The ribbon structure of the category of framed tangles.
-/
import Canon.Lemmas.Tangle.Ribbon.FTRibbon

/-!
# The twist of the category of framed tangles

The straight ribbon with one full turn determines the ribbon structure of the category of framed
tangles.

## Main results

* `TangleB.FT.eq_twist_iff`.
-/

open CategoryTheory MonoidalCategory

namespace TangleB.FT

/-- The **twist of the category of framed tangles** is its only ribbon structure whose component at
one strand is the straight ribbon with one full turn. -/
theorem eq_twist_iff {θ : 𝟭 FT ≅ 𝟭 FT} :
    θ = twist ↔ TensorCat.IsRibbon θ ∧ θ.hom.app (of [true]) = fullTwist := by
  have h1 : twist.hom.app (of [true]) = fullTwist := twistHom_singleton true
  refine ⟨fun h => h ▸ ⟨isRibbon_twist, h1⟩, fun ⟨h, h2⟩ => ?_⟩
  have h2 : θ.hom.app (of [true]) = twist.hom.app (of [true]) := h2.trans h1.symm
  have hs (s : Bool) : θ.hom.app (of [s]) = twist.hom.app (of [s]) := by
    cases s with
    | false => exact (h.2 (of [true])).symm.trans (h2 ▸ isRibbon_twist.2 (of [true]))
    | true => exact h2
  refine Iso.ext (NatTrans.ext (funext fun v => ?_))
  induction v with
  | nil => exact h.1.app_unit.trans isTwist_twist.app_unit.symm
  | cons s v ih =>
    have hv := congrArg₂ (fun a b => (β_ _ _).hom ≫ (β_ _ _).hom ≫ (a ⊗ₘ b)) (hs s) ih
    exact (h.1 (of [s]) (of v)).trans (hv.trans (isTwist_twist (of [s]) (of v)).symm)

end TangleB.FT
