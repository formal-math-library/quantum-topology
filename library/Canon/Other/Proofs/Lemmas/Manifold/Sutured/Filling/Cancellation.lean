import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.CancellationPush
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Demotion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Flatten
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.HandleRemoval
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Irreducible

/-!
# The claim across a cancellation

When a disc sheet of a demotion crosses the sutures once at the suture that is not filled any more
and once at a suture that was not filled, the claim for the demotion gives it for the piece: a
competitor of the filling is moved to one that crosses the core of the handle once, flattened in
the handle, and then it bounds the parts of the edge of the filling without this handle.

## Main results

* `Canon.Sutured.IsFilling.side_demotion_eq`
* `Canon.Sutured.claim_of_cancellation`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {M : Type} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
variable {γ : ℝ → M}

section Side

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
variable {ι : N → M} {P P' : Piece N} {Q : Piece M} {a : N} {e : N → ℂ × ℝ → M} {τ : N → ℝ → ℝ}

omit [SigmaCompactSpace M] [T2Space M] [IsManifold (𝓡 3) ∞ M] [T2Space N]
  [IsManifold (𝓡 3) ∞ N] in
/-- Without the handle at one suture the side of a filling is the piece with the handles that are
kept. -/
theorem IsFilling.side_demotion_eq (hQ : IsFilling ι γ P Q) (hdem : IsDemotion P P')
    (hfill : P.filled = P'.filled ∪ connectedComponentIn P.sutures a) (ha : a ∈ P.filled)
    (haf : a ∉ P'.filled)
    (hch : ∀ x ∈ P.filled, IsHandleChart ι γ P Q x (e x) (τ x))
    (hconst : ∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x, e y = e x ∧ τ y = τ x)
    (hdisj : ∀ x ∈ P.filled, ∀ y ∈ P.filled, y ∉ connectedComponentIn P.filled x →
      Disjoint (e x '' handleBox) (e y '' handleBox))
    (hcov : ∀ y ∈ Q.side \ ι '' P.side, ∃ x ∈ P.filled, y ∈ e x '' handleBox) :
    ι '' P.side ∪ Q.side ∩ (⋃ x ∈ P'.filled, e x '' handleBox) =
      Q.side \ e a '' {p ∈ handleBox | ‖p.1‖ < 1} := by
  obtain ⟨hh, hs, hsub, -⟩ := hdem
  have hsut : P'.sutures = P.sutures := by simp [Piece.sutures, hh, hs]
  have hcomp : ∀ x ∈ P'.filled, a ∉ connectedComponentIn P.filled x := fun x hx hax => by
    refine haf (connectedComponentIn_subset _ x ?_)
    rwa [Piece.connectedComponentIn_filled hx, hsut,
      ← Piece.connectedComponentIn_filled (hsub hx)]
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro z (hz | ⟨hzQ, hz⟩)
    · refine ⟨hQ.subset hz, fun ⟨p, hp, hpz⟩ => hp.2.not_ge ?_⟩
      exact ((hch a ha).mem_side p hp.1).1 (hpz ▸ hz)
    · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz
      exact ⟨hzQ, fun ⟨p, hp, hpz⟩ => disjoint_left.1 (hdisj x (hsub hx) a ha (hcomp x hx)) hzx
        ⟨p, hp.1, hpz⟩⟩
  · by_cases hzA : z ∈ ι '' P.side
    · exact .inl hzA
    obtain ⟨x, hx, hzx⟩ := hcov z ⟨hz.1, hzA⟩
    rcases hfill.le hx with hx' | hx'
    · exact .inr ⟨hz.1, mem_iUnion₂.2 ⟨x, hx', hzx⟩⟩
    · rw [← Piece.connectedComponentIn_filled ha] at hx'
      rw [(hconst a ha x hx').1] at hzx
      obtain ⟨p, hp, rfl⟩ := hzx
      exact absurd ⟨p, ⟨hp, not_le.1 fun h1 => hzA (((hch a ha).mem_side p hp).2 h1)⟩, rfl⟩ hz.2

end Side

variable {P P' : Piece SphereThree}

/-- The claim for a demotion by a cancellation gives it for the piece. -/
theorem claim_of_cancellation (hM : Chartwise.SpheresBoundBalls (univ : Set M))
    (o : ManifoldOrientation (𝓡 3) M) (hc : IsCancellation P P') (h : Claim γ P') : Claim γ P := by
  intro ι Q hQ hI
  obtain ⟨hdem, a, b, hfill, hb, φ, hφ, hD, hab⟩ := hc
  have haR : a ∈ P'.rim φ ∩ P'.sutures := hab.ge (mem_insert a {b})
  have haS : a ∈ P.sutures := by
    have hsut : P'.sutures = P.sutures := by simp [Piece.sutures, hdem.1, hdem.2.1]
    exact hsut ▸ haR.2
  have ha : a ∈ P.filled := hfill.ge (.inr (mem_connectedComponentIn haS))
  have haf : a ∉ P'.filled := fun hf => hφ.ne_one_of_filled a hf haR.1.2
  obtain ⟨e, τ, hch, hconst, hdisj, hcov⟩ := hQ.exists_charts
  obtain ⟨Q', hQ', hside, hsign, hI'⟩ :=
    hQ.exists_demotion_charts hdem hI hch hconst hdisj hcov
  have hside' := hside.trans (hQ.side_demotion_eq hdem hfill ha haf hch hconst hdisj hcov)
  have ht : Q'.IsTaut := h ι Q' hQ' hI'
  have hchart := hch a ha
  obtain ⟨hplus, hminus⟩ := hchart.eulerCharacteristic_parts_eq o hQ' hdem hside' hsign
  refine ⟨hI.spheresBoundBalls hM, by rw [hplus, hminus, ht.balanced], fun g hg => ?_⟩
  obtain ⟨g₁, l, u, t₀, hg₁, hχ₁, haxis, ht₀, h0, huniq, hcross⟩ :=
    hQ.exists_competitor_crossing_once hch hconst hdisj hcov hdem hfill hb hφ hD hab hg
  obtain ⟨g₂, hg₂, hχ₂, hflat⟩ :=
    hchart.exists_flat_competitor hQ hg₁ haxis ht₀ h0 huniq hcross
  rw [hχ₁, hχ₂, hplus]
  exact hchart.eulerCharacteristic_flat_le o hQ' hdem ht hside' hsign hg₂ hflat

end Canon.Sutured

end
