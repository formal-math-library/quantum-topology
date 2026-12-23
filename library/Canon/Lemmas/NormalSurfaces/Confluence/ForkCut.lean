/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Confluence.FlipFill
import Canon.Lemmas.NormalSurfaces.Confluence.ForkCandidate

/-!
# Two reductions that one cut leaves joinable

Two reductions of a state without bigons band the ends of two gaps.  When the band at the first
pair, half way, leaves the second pair on one curve, the second pair can be joined after the flip
as well, so there are bigons for both gaps in states one flip apart; and filling the second gap
before and after the flip gives states one flip apart.  So the two fills are linked.

* `NormalSurfaces.State.IsGapPair.exists_congr`: the fills of a gap before and after a band.
* `NormalSurfaces.State.IsGapPair.linkedBelow_of_cut`: the criterion for two reductions to be
  linked.
-/

open Equiv StateCircles FlagSurface Relation

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q A B : State g N} {φ ψ χ ω : Q.Crossing}
  [Finite τ] (hrev : g.HasNoReversedEdge) (hQ : Q.IsSpherical)

include hrev hQ

/-- **The fills of a gap before and after a band** whose half leaves the ends of the gap on one
curve differ by at most one flip. -/
theorem IsGapPair.exists_congr (h : Q.IsGapPair χ ω B) {R : State g N} {f : τ × Fin 4}
    {u v : Point N} (hpts : R.pts = Q.pts) (hband : IsBandAt Q R f u v ∨ IsBandAt R Q f u v)
    (hR : R.IsSpherical) (hh : IsHalfSpherical Q R f)
    (hc : circleSetoid Q.sidePerm (halfEnd hpts f) χ ω) :
    ∃ B', R.IsGapPair (crossingCongr hpts χ) (crossingCongr hpts ω) B' ∧
      (B = B' ∨ Flip B B') := by
  rcases h with ⟨t, p, r, ⟨hg, he, rfl⟩ | ⟨hg, he, hB⟩⟩
  · exact ⟨_, ⟨t, p, r, .inl ⟨hg.congr hpts, he.congr hpts, rfl⟩⟩,
      (fillGap_eq_or_flip hrev hband hh hQ hR hg he hc).imp_left Eq.symm⟩
  have hd : R.dual.pts = Q.dual.pts := funext fun t => congrArg compl (congrFun hpts t)
  obtain ⟨x, y, hband'⟩ : ∃ x y, IsBandAt Q.dual R.dual f x y ∨ IsBandAt R.dual Q.dual f x y := by
    rcases hband with hb | hb
    · obtain ⟨x, y, hb⟩ := hb.exists_dual
      exact ⟨x, y, .inr hb⟩
    · obtain ⟨x, y, hb⟩ := hb.exists_dual
      exact ⟨x, y, .inl hb⟩
  have hc' : circleSetoid Q.dual.sidePerm (halfEnd hd f) (Q.crossingDualEquiv χ)
      (Q.crossingDualEquiv ω) :=
    circleSetoid_map Q.crossingDualEquiv Q.swap_sidePerm (halfEnd_dual hpts hd) hc
  refine ⟨(R.dual.fillGap t p r).dual,
    ⟨t, p, r, .inr ⟨hg.congr hd, he.congr hd, dual_dual _⟩⟩, ?_⟩
  rcases fillGap_eq_or_flip hrev hband' hh.dual (Q.isSpherical_dual_iff.2 hQ)
    (R.isSpherical_dual_iff.2 hR) hg he hc' with e | e
  · exact .inl (by rw [e, ← hB, dual_dual])
  · exact .inr (by simpa [← hB] using e.dual)

variable (hn : ∀ A, ¬ BigonFill Q A)
  (hone : ∀ {y a b : State g N}, y.IsSpherical → BigonFill y a → BigonFill y b →
    LinkedBelow y.weight a b)
  (hflip : ∀ {y z a b : State g N}, Flip y z → BigonFill y a → BigonFill z b →
    LinkedBelow y.weight a b)

include hn hone hflip

open Classical in
/-- **Two pairs that the first cut leaves joinable give linked fills.** -/
theorem IsGapPair.linkedBelow_of_cut (ha : Q.IsGapPair φ ψ A) (hja : Joinable φ ψ)
    (hb : Q.IsGapPair χ ω B)
    (hcut : circleSetoid Q.sidePerm (FlagMove.repair Q.endPerm φ ψ) χ ω) :
    LinkedBelow Q.weight A B := by
  rcases ha.exists_flip hQ hja with hbig | ⟨R, f, u, v, hf, hRA, hband, hh, hpts, hends⟩
  · exact absurd hbig (hn A)
  rw [← hends] at hcut
  obtain ⟨B', hB', hBB'⟩ := hb.exists_congr hrev hQ hpts hband hf.right hh hcut
  have hjb := hh.joinable_right (h := hpts) hf.right hband hcut
  have hlt : B.weight < Q.weight := hb.weight_lt
  refine EqvGen.trans _ B' _ ?_ ?_
  · rw [← hf.weight_eq]
    rcases hB'.exists_flip hf.right hjb with hbig | ⟨R', -, -, -, hf', hRB, -⟩
    · exact hone hf.right hRA hbig
    · exact hflip hf' hRA hRB
  · rcases hBB' with rfl | e
    · exact EqvGen.refl _
    · exact EqvGen.symm _ _ (linkedBelow_of_flip e hlt)

end NormalSurfaces.State
