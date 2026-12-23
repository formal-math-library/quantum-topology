import Canon.Other.Proofs.Lemmas.Knot.Flyping.Assembly
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Reading
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.WhiteEuler

/-!
# Two readings of one pair of surfaces

The white surface of the cells of each of two frames is read in the cells of the other. When
each reading has two endpoints for each crossing, the Euler characteristics of the surfaces make
both readings maximal in excess, and matching chains make the codes flype-related.

## Main results

* `Canon.Flyping.flypeEquiv_of_readings`
-/

noncomputable section

namespace Canon.Flyping

open UnorientedDiagram

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {D D' : UnorientedDiagram} {L : Link}

/-- **Two readings.** When the white surface of cells for each of two codes of one prime link, the
second mirrored, is read in the cells for the other with two endpoints for each crossing, and the
chains of the two states correspond but for the sides of the arcs, the codes are flype-related. -/
theorem flypeEquiv_of_readings (hL : L.IsPrime) (hD : D.Represents L) (hD' : D'.Represents L)
    (h : D.IsAlternating) (h' : D'.IsAlternating) (hr : D.IsReduced) (hr' : D'.IsReduced)
    {S₁ : FrameCells (Frame.ofDiagram h) E} {S₂ : FrameCells (Frame.ofDiagram h').mirror E}
    (Q₁ : S₁.Reading S₂.whiteTriangles) (Q₂ : S₂.Reading S₁.whiteTriangles)
    (hk : Nat.card Q₁.state.Endpoint = 2 * D.numCrossings)
    (hk' : Nat.card Q₂.state.Endpoint = 2 * D'.numCrossings)
    (ψ : {x // Q₁.state.IsSystemHalf x = true} ≃ {x // Q₂.state.IsSystemHalf x = true})
    (hturn : ∀ x, ψ (Q₁.state.toArcSystem.chain.turn x) =
      Q₂.state.toArcSystem.chain.turn (ψ x))
    (hlink : ∀ x, ψ (Q₁.state.toArcSystem.chain.link x) =
      Q₂.state.toArcSystem.chain.link (ψ x))
    (hacross : ∀ x, ψ (Q₁.state.toArcSystem.chain.turn (Q₁.state.toArcSystem.chain.across x)) =
      Q₂.state.toArcSystem.chain.across (ψ x)) : D.FlypeEquiv D' := by
  obtain ⟨hp, hc, h₀, hn⟩ := isConnected_of_isPrime hD hL hr h
  obtain ⟨hp', hc', h₀', hn'⟩ := isConnected_of_isPrime hD' hL hr' h'
  obtain ⟨hnn, hbb⟩ := numBlack_ofDiagram_eq h h' hD hD' hL hr hr'
  have hred₁ : (Frame.ofDiagram h).IsReduced := isReduced_ofDiagram h hp hr
  have hred₂ : (Frame.ofDiagram h').mirror.IsReduced := (isReduced_ofDiagram h' hp' hr').mirror
  have hsum := (isSpherical_ofDiagram h hp hc hn).2
  have hsum' := (isSpherical_ofDiagram h' hp' hc' hn').2
  have hx₁ := Q₁.eulerChar_add_le hred₁ (k := D.numCrossings) hk.ge
  have hx₂ := Q₂.eulerChar_add_le hred₂ (k := D'.numCrossings) hk'.ge
  rw [S₂.eulerChar_whiteTriangles hred₂, Frame.numWhite_mirror] at hx₁
  rw [S₁.eulerChar_whiteTriangles hred₁] at hx₂
  simp only [Fintype.card_fin] at hx₁ hx₂ hsum hsum'
  refine flypeEquiv_of_mirroredStates h h' hp hp' hc hc' h₀ h₀' hn hn' hr hr' Q₁.state Q₂.state
    (Q₁.isNonCrossing hred₁) (Q₂.isNonCrossing hred₂) Q₁.band_eq Q₂.band_eq ?_ ?_ hk hk' ψ hturn
    hlink hacross
  · omega
  · omega

end Canon.Flyping
