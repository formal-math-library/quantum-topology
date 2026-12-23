import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.FlatResidue
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SelfSumRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SpinSum
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Closed

/-!
# Presentations of a sum of a manifold with itself

A sum of a connected manifold with itself is its sum with `S¹ × S²`, so it is presented by a
presentation of the manifold with a flat unknot beside it, every sublink of which adds no residue.

## Main results

* `Canon.SpatialFramedLink.exists_presentsSpin_selfSum`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.SpatialFramedLink

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {P N : ClosedOrientedManifold 3}

/-- A sum of a connected presented manifold with itself is presented with an unknot framed zero
added, with the residue and flatness kept. -/
theorem exists_presentsSpin_selfSum [ConnectedSpace P.carrier] {a b : E3 → P.carrier}
    {ψ : ↥(puncturedAt (𝓡 3) (a 0) ⊓ puncturedAt (𝓡 3) (b 0)) → N.carrier}
    (h : IsSelfSumBy P.orientation N.orientation a b ψ)
    {sP : ManifoldSpinStructure P.orientation 3} {sN : ManifoldSpinStructure N.orientation 3}
    (hs : sP.AgreesAlong sN ψ (a '' closedBall 0 1 ∪ b '' closedBall 0 1))
    {A : SpatialFramedLink} {CA : Finset (Fin A.numComponents)} {mA : ZMod 16}
    (hA : A.PresentsSpin CA sP) (rA : A.HasRokhlinResidue CA mA) :
    ∃ (G : SpatialFramedLink) (C : Finset (Fin G.numComponents)), G.PresentsSpin C sN ∧
      G.HasRokhlinResidue C mA ∧ (A.IsFlat → G.IsFlat) := by
  obtain ⟨i, j, φ₁, φ₂, hsum, hagree⟩ := h.exists_isOrientedConnectedSumBy
  obtain ⟨τ, φ, σ, hτ, g⟩ := CircleSurgery.isIntegralSurgery_unlink_one_zero
  have := g.connectedSpace
  have hτ' : CircleFraming.flatUnknot.toLink.HasTubeFramings τ
      CircleFraming.flatUnknot.framingNumber := by
    rw [show CircleFraming.flatUnknot.framingNumber = fun _ => 0 from
      funext CircleFraming.framingNumber_flatUnknot]
    exact hτ
  obtain ⟨r, hr, p, L, hap, CB, hl, hu, hP, -⟩ :=
    exists_presentsSpin_join hsum (hagree sP sN hs) hA hτ' g
  refine ⟨_, _, hP, ?_, fun fA => fA.join_moved isFlat_flatUnknot hr hap hl hu⟩
  simpa using rA.join_moved (isFlat_flatUnknot.2 CB) hr hap hl hu

end Canon.SpatialFramedLink

end
