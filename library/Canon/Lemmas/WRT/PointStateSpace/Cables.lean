/-
Tangles which end at the cables of coloured banded points.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Product
import Canon.Lemmas.Skein.Relative.CollaredGluing
import Canon.Lemmas.WRT.PointStateSpace.CableStrands

/-!
# Tangles which end at the cables of banded points

The strands of the cables of coloured banded points are disjoint embedded smooth intervals.  The
bands of a tangle end there and are the product of the strands with the height near the boundary, so
they leave the boundary transversally: a tangle is a relative framed link.

## Main results

* `WRT.BandedPoints.IsTangle.of_isRelLink`: bands which are products near the boundary are
  transverse to it, and form a tangle.
-/

open scoped Manifold ContDiff
open BordismB Set Manifold

noncomputable section

namespace WRT.BandedPoints

variable {S : ExtendedSurface} {P : BandedPoints S}

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X]

/-- The bands of a tangle end at the cables, respecting the directions of the strands. -/
theorem IsTangle.isRelLink {c : EuclideanHalfSpace 1 × S.surface.carrier → X} {L : Set X}
    (h : P.IsTangle c L) : Skein.Directed.IsRelLink (𝓡∂ (2 + 1)) univ
      (fun j t => c (halfLineMk 0, P.cable j t)) L :=
  h.1.2

/-- **Bands which are products near the boundary form a tangle**: as the product of the strands with
the height in a thinner collar they are transverse to the boundary. -/
theorem IsTangle.of_isRelLink {c : EuclideanHalfSpace 1 × S.surface.carrier → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (hc' : Skein.IsCollarMap (𝓡∂ (2 + 1)) (𝓡 2) c) {L : Set X}
    (h : Skein.Directed.IsRelLink (𝓡∂ (2 + 1)) univ (fun j t => c (halfLineMk 0, P.cable j t)) L)
    {ε : ℝ} (hε : 0 < ε) (hL : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier,
      halfLineCoord q.1 < ε → (c q ∈ L ↔ q.2 ∈ P.cableSet)) : P.IsTangle c L :=
  ⟨FurtherNotions.TransverseEnds.isDirectedRelLink_of_isProductBelow hc hc' P.contMDiffOn_cable
    P.mfderivWithin_cable_ne_zero (fun _ _ _ ht _ ht' => cable_eq_cable ht ht') h hε hL, ε, hε, hL⟩

variable {M : ClosedOrientedManifold 2}

/-- Directed bands which are products near the outgoing end of a bordism form a tangle. -/
theorem IsTangle.of_outCollar {W : BordismB M S.surface} {L : Set W.carrier}
    (h : Skein.Directed.IsRelLink (𝓡∂ (2 + 1)) univ
      (fun j t => W.outCollar (halfLineMk 0, P.cable j t)) L)
    {ε : ℝ} (hε : 0 < ε) (hL : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier,
      halfLineCoord q.1 < ε → (W.outCollar q ∈ L ↔ q.2 ∈ P.cableSet)) :
    P.IsTangle W.outCollar L :=
  .of_isRelLink W.isLocalDiffeomorph_outCollar W.isCollarMap_outCollar h hε hL

/-- Directed bands which are products near the incoming end of a bordism form a tangle. -/
theorem IsTangle.of_inCollar {W : BordismB S.surface M} {L : Set W.carrier}
    (h : Skein.Directed.IsRelLink (𝓡∂ (2 + 1)) univ
      (fun j t => W.inCollar (halfLineMk 0, P.cable j t)) L)
    {ε : ℝ} (hε : 0 < ε) (hL : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier,
      halfLineCoord q.1 < ε → (W.inCollar q ∈ L ↔ q.2 ∈ P.cableSet)) :
    P.IsTangle W.inCollar L :=
  .of_isRelLink W.isLocalDiffeomorph_inCollar W.isCollarMap_inCollar h hε hL

/-- The middle lines of the bands of a tangle have the tangle as framing. -/
theorem IsTangle.isRelFramingOf {W : BordismB M S.surface} {L K : Set W.carrier}
    (h : P.IsTangle W.outCollar L) (hK : Skein.Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ
      (fun j t => W.outCollar (halfLineMk 0, P.cable j t)) L K) :
    Skein.IsRelFramingOf (𝓡∂ (2 + 1)) univ
      (fun j t => W.outCollar (halfLineMk 0, P.cable j t)) L K :=
  ⟨h.1.1, hK.2⟩

end WRT.BandedPoints
