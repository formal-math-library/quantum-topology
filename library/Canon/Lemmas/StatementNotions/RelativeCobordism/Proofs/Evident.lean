/-
Digging along the arcs of a tangle, with both faces parametrised by their evident maps.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Composite.EvidentDig
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugClass
import Canon.Lemmas.StatementNotions.RelativeCobordism.FacePoints

/-!
# Evident digging

`IsDugFrom M B` says that `M` is dug evidently from `B` in the sense of
`BottomTopTangle.IsEvidentDig`, which parametrises the handles by the points of a circle.

## Main results

* `StatementNotions.isDugFrom_iff`.
-/

open Set FiniteTypeFoundations BottomTopTangle

namespace StatementNotions

variable {s t : ℕ}

/-- **A cobordism is dug from a tangle just when it is so evidently.** -/
theorem isDugFrom_iff {M : Cobordism t s} {B : BottomTopTangle t s} :
    IsDugFrom M B ↔ ∃ j, B.IsEvidentDig M j := by
  constructor
  · rintro ⟨j, hj, hr, hs, hb, ht, hbt, htt⟩
    refine ⟨j, hj, hr, hs, fun x hx => ?_, fun k x ζ => ?_, fun x hx => ?_, fun k x ζ => ?_⟩
    · exact (ht x ⟨x, square_mem x.2.1 x.2.2.1 hx⟩ rfl).trans (top_eq_faceUnder B rfl)
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
      exact htt k x θ _ (by rw [handleTube_exp, coe_tubeStrip k x.2])
    · exact (hb x ⟨x, square_mem x.2.1 x.2.2.1 hx⟩ rfl).trans (bottom_eq_faceUnder B rfl)
    · obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
      exact hbt k x θ _ (by rw [handleTube_exp, coe_tubeStrip k x.2])
  · rintro ⟨j, h⟩
    refine ⟨j, h.isEmbedding, h.range_eq, h.side_eq, fun q q' e => ?_, fun q q' e => ?_,
      fun i x θ q e => ?_, fun i x θ q e => ?_⟩
    · rw [h.bottom_flat q (mem_flatPart_of_coe_eq e), bottom_eq_faceUnder B e]
    · rw [h.top_flat q (mem_flatPart_of_coe_eq e), top_eq_faceUnder B e]
    · rw [eq_handleTube e, h.bottom_tube]
      rfl
    · rw [eq_handleTube e, h.top_tube]
      rfl

end StatementNotions
