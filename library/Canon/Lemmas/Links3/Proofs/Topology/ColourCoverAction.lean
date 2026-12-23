/-
The folding map and the deck maps of the colour cover.
-/
import Canon.Lemmas.Links3.Proofs.Manifold3.ColourCover
import Canon.Lemmas.Manifold3.ColourCover.Copy

/-!
# The colour cover with its folding map and its reversals of signs

The colour cover of a pattern is Davis's basic construction for the group `{1, -1}²`, with the
unions of the discs of each colour as mirrors.  Its folding map and its reversals of signs are the
folding map and the action of the group on the basic construction.

## Main results

* `Published3.Links.ColourCoverAction.fold_homeomorph`
* `Published3.Links.ColourCoverAction.homeomorph_flip`
-/

namespace Published3.Links.ColourCoverAction

open ColourCover

variable {N : Type} [TopologicalSpace N] (P : Manifold3.ColourPattern N)

/-- **The folding map** of the colour cover is that of the basic construction. -/
theorem fold_homeomorph (q : P.Cover) :
    BasicConstruction.fold reflection P.colourSet (homeomorph P q) = P.base q := by
  obtain ⟨x, c, rfl⟩ := P.exists_mk q
  rfl

/-- **The reversal of signs** on the colour cover is the action on the basic construction of the
element with the sign `-1` at the colours that are reversed. -/
theorem homeomorph_flip (ε : Bool → Bool) (q : P.Cover) :
    homeomorph P (P.flip ε q) =
      BasicConstruction.action reflection P.colourSet (fun b => if ε b then -1 else 1)
        (homeomorph P q) := by
  obtain ⟨x, c, rfl⟩ := P.exists_mk q
  rw [P.flip_mk, homeomorph_mk]
  refine congrArg (fun g => BasicConstruction.mk reflection P.colourSet g x) (funext fun b => ?_)
  change _ = (if ε b then (-1 : ℤˣ) else 1) * if c b then -1 else 1
  cases c b <;> cases ε b <;> rfl

end Published3.Links.ColourCoverAction
