import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Cancellation.Construct
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Reverse
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SourcePairs
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Flows with one source and one sink

Cancelling a source against a saddle of index one for as long as there are two sources, then
doing the same to the reversed flow, turns a flow with branches to extrema on a connected
manifold into one with one source and one sink of the same genus.

## Main definitions

* `LinearZeroFlow.ofReverse`: a flow on the reversed manifold, run backwards on the manifold;
* `LinearZeroFlow.CancelKeeps P`: some cancellation of each saddle between sources keeps `P`.

## Main results

* `LinearZeroFlow.exists_cancel`: a source and a saddle joined to another source cancel;
* `LinearZeroFlow.exists_one_source`, `exists_heegaardFlow_of_cancelKeeps`,
  `exists_heegaardFlow_of_linearZeroFlow`;
* `exists_heegaardFlow`: every connected manifold has a flow with one source and one sink;
* `exists_heegaardFlow_sphere`: the three-sphere has one of every genus.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

namespace LinearZeroFlow

variable {M : ClosedOrientedManifold 3}

/-- A flow on the reversed manifold, run backwards, as a flow on the manifold. -/
def ofReverse (H : LinearZeroFlow M.reverse) : LinearZeroFlow M where
  field := H.reverse.field
  flow := H.reverse.flow
  zeros := H.reverse.zeros
  isFlow := H.reverse.isFlow
  contMDiff_field := H.reverse.contMDiff_field
  isLinearZero := H.reverse.isLinearZero
  exists_mem_zeros := H.reverse.exists_mem_zeros
  exists_tendsto_atBot := H.reverse.exists_tendsto_atBot
  exists_tendsto_atTop := H.reverse.exists_tendsto_atTop

/-- Of two sources joined by the branches of a saddle one can be cancelled against the saddle. -/
theorem exists_cancel (H : LinearZeroFlow M) (hH : H.HasBranchesToExtrema) {p p' q x y : M.carrier}
    (hp : p ∈ H.zeros 0) (hp' : p' ∈ H.zeros 0) (hne : p ≠ p') (hq : q ∈ H.zeros 1)
    (hxp : Tendsto (fun t => H.flow t x) atBot (𝓝 p))
    (hxq : Tendsto (fun t => H.flow t x) atTop (𝓝 q))
    (hyp : Tendsto (fun t => H.flow t y) atBot (𝓝 p'))
    (hyq : Tendsto (fun t => H.flow t y) atTop (𝓝 q)) :
    ∃ H' : LinearZeroFlow M, H'.HasBranchesToExtrema ∧
      (H'.zeros 0).card + 1 = (H.zeros 0).card ∧ (H'.zeros 1).card + 1 = (H.zeros 1).card ∧
      (H'.zeros 2).card = (H.zeros 2).card ∧ (H'.zeros 3).card = (H.zeros 3).card := by
  classical
  obtain ⟨P⟩ := exists_cancellingChart hp hp' hne hq hxp hxq hyp hyq
  obtain ⟨H', hH', -, h0, h1, h2⟩ := P.exists_cancel hp hq hp' hne hH
  exact ⟨H', hH', by rw [h0, Finset.card_erase_add_one hp],
    by rw [h1, Finset.card_erase_add_one hq], by rw [h2 2 le_rfl], by rw [h2 3 (by omega)]⟩

/-- A cancellation of a source against a saddle joined to another source keeping `P`. -/
def CancelKeeps (P : LinearZeroFlow M → Prop) : Prop :=
  ∀ (H : LinearZeroFlow M) {p p' q x y : M.carrier}, H.HasBranchesToExtrema → P H →
    p ∈ H.zeros 0 → p' ∈ H.zeros 0 → p ≠ p' → q ∈ H.zeros 1 →
    Tendsto (fun t => H.flow t x) atBot (𝓝 p) → Tendsto (fun t => H.flow t x) atTop (𝓝 q) →
    Tendsto (fun t => H.flow t y) atBot (𝓝 p') → Tendsto (fun t => H.flow t y) atTop (𝓝 q) →
    ∃ H' : LinearZeroFlow M, H'.HasBranchesToExtrema ∧ P H' ∧
      (H'.zeros 0).card + 1 = (H.zeros 0).card ∧ (H'.zeros 1).card + 1 = (H.zeros 1).card ∧
      (H'.zeros 2).card = (H.zeros 2).card ∧ (H'.zeros 3).card = (H.zeros 3).card

/-- Cancellation leaves one source, keeping what the single cancellations keep. -/
theorem exists_one_source [ConnectedSpace M.carrier] {P : LinearZeroFlow M → Prop}
    (hstep : CancelKeeps P) (H : LinearZeroFlow M) (hH : H.HasBranchesToExtrema) (hP : P H) :
    ∃ H' : LinearZeroFlow M, H'.HasBranchesToExtrema ∧ P H' ∧ (H'.zeros 0).card = 1 ∧
      H'.genus = H.genus ∧ (H'.zeros 2).card = (H.zeros 2).card ∧
      (H'.zeros 3).card = (H.zeros 3).card := by
  induction hn : (H.zeros 0).card using Nat.strong_induction_on generalizing H with
  | _ n ih =>
  have hpos : 0 < (H.zeros 0).card := (nonempty_zeros_zero hH).card_pos
  by_cases h1 : (H.zeros 0).card = 1
  · exact ⟨H, hH, hP, h1, rfl, rfl, rfl⟩
  obtain ⟨p, hp, p', hp', hne, q, hq, x, y, h₁, h₂, h₃, h₄⟩ :=
    exists_saddle_between_sources hH (by omega)
  obtain ⟨H₁, hH₁, hP₁, c0, c1, c2, c3⟩ := hstep H hH hP hp hp' hne hq h₁ h₂ h₃ h₄
  obtain ⟨H', hH', hP', d0, dg, d2, d3⟩ := ih _ (by omega) H₁ hH₁ hP₁ rfl
  refine ⟨H', hH', hP', d0, dg.trans ?_, d2.trans c2, d3.trans c3⟩
  simp only [genus]
  omega

/-- The zeros of a flow run backwards on the manifold. -/
theorem ofReverse_zeros (H : LinearZeroFlow M.reverse) {i : ℕ} (hi : i ≤ 3) :
    (ofReverse H).zeros i = H.zeros (3 - i) := H.reverse_zeros hi

end LinearZeroFlow

open LinearZeroFlow

variable {M : ClosedOrientedManifold 3}

/-- A flow with branches to extrema becomes one with one source and one sink of the same genus,
keeping what the cancellations on the manifold and on the reversed one keep. -/
theorem exists_heegaardFlow_of_cancelKeeps [ConnectedSpace M.carrier]
    {P : LinearZeroFlow M → Prop} {Q : LinearZeroFlow M.reverse → Prop} (hP : CancelKeeps P)
    (hQ : CancelKeeps Q) (hPQ : ∀ H, P H → Q H.reverse) (hQP : ∀ H, Q H → P (ofReverse H))
    (H : LinearZeroFlow M) (hH : H.HasBranchesToExtrema) (h : P H) :
    ∃ H' : HeegaardFlow M, P H'.toLinearZeroFlow ∧ H'.toLinearZeroFlow.genus = H.genus := by
  have : ConnectedSpace M.reverse.carrier := inferInstanceAs (ConnectedSpace M.carrier)
  obtain ⟨H₁, hH₁, h₁, a0, ag, -, -⟩ := exists_one_source hP H hH h
  obtain ⟨H₂, hH₂, h₂, b0, -, b2, b3⟩ :=
    exists_one_source hQ H₁.reverse hH₁.reverse (hPQ _ h₁)
  rw [reverse_zeros H₁ (by omega)] at b2 b3
  refine ⟨{ toLinearZeroFlow := ofReverse H₂
            hasBranchesToExtrema := hH₂.reverse
            card_zeros_zero := ?_
            card_zeros_three := ?_ }, hQP _ h₂, ?_⟩
  · rw [ofReverse_zeros _ (by omega)]; exact b3.trans a0
  · rw [ofReverse_zeros _ (by omega)]; exact b0
  · rw [← ag]
    have e0 : ((ofReverse H₂).zeros 0).card = (H₁.zeros 0).card := by
      rw [ofReverse_zeros _ (by omega)]; exact b3
    have e1 : ((ofReverse H₂).zeros 1).card = (H₁.zeros 1).card := by
      rw [ofReverse_zeros _ (by omega)]; exact b2
    simp only [genus, e0, e1]

/-- A flow with branches to extrema becomes one with one source and one sink of the same genus. -/
theorem exists_heegaardFlow_of_linearZeroFlow [ConnectedSpace M.carrier] (H : LinearZeroFlow M)
    (hH : H.HasBranchesToExtrema) :
    ∃ H' : HeegaardFlow M, H'.toLinearZeroFlow.genus = H.genus := by
  have step : ∀ N : ClosedOrientedManifold 3, CancelKeeps (M := N) fun _ => True :=
    fun N H₀ _ _ _ _ _ hH₀ _ hp hp' hne hq h₁ h₂ h₃ h₄ => by
      obtain ⟨H', hH', c⟩ := exists_cancel H₀ hH₀ hp hp' hne hq h₁ h₂ h₃ h₄
      exact ⟨H', hH', trivial, c⟩
  obtain ⟨H', -, hg⟩ := exists_heegaardFlow_of_cancelKeeps (step M) (step M.reverse)
    (fun _ _ => trivial) (fun _ _ => trivial) H hH trivial
  exact ⟨H', hg⟩

/-- Every connected manifold has a flow with one source and one sink. -/
theorem exists_heegaardFlow (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    Nonempty (HeegaardFlow M) := by
  obtain ⟨H, hH⟩ := exists_linearZeroFlow_hasBranchesToExtrema M
  obtain ⟨H', -⟩ := exists_heegaardFlow_of_linearZeroFlow H hH
  exact ⟨H'⟩

/-- The three-sphere has a flow with one source and one sink of every genus. -/
theorem exists_heegaardFlow_sphere (g : ℕ) :
    ∃ H : HeegaardFlow orientedSphereThree, H.toLinearZeroFlow.genus = g := by
  have : ConnectedSpace orientedSphereThree.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  obtain ⟨H, hH, -, hg⟩ := exists_linearZeroFlow_sphere g
  obtain ⟨H', hg'⟩ := exists_heegaardFlow_of_linearZeroFlow H hH
  exact ⟨H', hg'.trans hg⟩

end Canon
