/-
Crossing records on closures of braids.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.CrossingRecord
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Closings

/-!
# Crossing records on closures of braids

A closure of a braid with its tube is a link in the 3-sphere with a tube, with the same class one
on every meridian, so an undecorated crossing of three closures becomes, when decorations are
complete, a crossing of their decorated exteriors.

## Main definitions

* `SeibergWitten.TorsionSide.BraidClosure.tubedLink`: the link with a tube of a closure.
* `SeibergWitten.TorsionSide.BraidClosure.Decoration.crossing`: the decorated crossing.
-/

open Knot Braid

noncomputable section

namespace SeibergWitten.TorsionSide.BraidClosure

attribute [local instance] TorusSystem.addCommGroupH

/-- The link with a tube of a closure. -/
def tubedLink (d : Σ x, BraidClosure x) : TubedLink :=
  ⟨d.2.numComponents, d.2.link.toSphere, d.2.tube, d.2.preservesOrientation,
    numComponents_pos d.2⟩

/-- A plain crossing of closures, decorated. -/
def Decoration.crossing {K : Comparison} {Γ : ClosingSigns (geometricSystem K)}
    (P : Decoration Γ) (hK : K.IsComplete) {d d' d₀ : Σ x, BraidClosure x}
    (C : Valuation.Crossing TubedLink.piece TubedLink.meridianClass (tubedLink d) (tubedLink d')
      (tubedLink d₀)) :
    Valuation.Crossing (𝒯 := geometricSystem K) P.piece meridianClass d d' d₀ :=
  hK.crossing (piece := fun d => (tubedLink d).piece) (fun d => P.base d) (C.comap tubedLink)

end SeibergWitten.TorsionSide.BraidClosure

end
