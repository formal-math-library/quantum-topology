import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerPush
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.SideSplit

/-!
# The index of the collar of a cornered cut

The collar of a cornered cut is a product of the sheet and an interval, its sutures run round its
side, and the two halves of its edge are the copies of the sheet with what the window adds to
them. At a filled point of the level the curve passes from the window to a copy, where sign and
imaginary part differ, so both halves are seen. So the collar has non-negative index.

Original definition: the collar in the level argument for the genus bound in zero surgery.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsThin.index_collar_nonneg`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar.Bounds.IsThin

open Piece

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ} {L : Set N}

/-- The two halves of the edge of the collar split it at a cut level. -/
theorem isSplit_cornerHalf (hB : B.IsThin c ε) (hφ : P.IsSheet φ)
    (h : IsCutLevel P.pattern (P.cornerCut φ c ε) L) :
    (P.cornerCut φ c ε true).IsSplit L (P.cornerHalf φ c ε) := by
  set q := P.cornerCut φ c ε
  have hc := hB.height_pos
  have hchart : ∀ x ∈ (q true).filled ∩ L, x ∈ seam P.pattern q ∩ L ∧ x ∉ P.sutures := by
    rintro x ⟨hx, hxL⟩
    obtain ⟨h0, hg, -⟩ := hB.mem_seam_of_filled hφ hx
    have hseam : x ∈ seam P.pattern q :=
      ⟨h0, cornerCut_inter_side.symm.subset ⟨(show (0 : ℝ) ≤ P.height x from h0.ge), hg⟩⟩
    exact ⟨⟨hseam, hxL⟩, h.seam_notMem_sutures x ⟨hseam, hxL⟩⟩
  refine ⟨fun e => P.isClosed_cornerHalf hφ c ε e, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx e => ?_, fun e f hf hfs hfe => hB.exists_disc_of_cornerHalf hφ e hf hfs hfe⟩
  · rcases hx with ⟨h0, hs⟩ | ⟨hs, hg⟩
    · rcases le_total 0 (P.sign x) with ha | ha
      · exact Or.inl ⟨Or.inl ⟨h0, hs⟩, Or.inl ⟨h0, by simpa using ha⟩⟩
      · exact Or.inr ⟨Or.inl ⟨h0, hs⟩, Or.inl ⟨h0, by simpa using ha⟩⟩
    · rcases le_total 0 (φ x).im with ha | ha
      · exact Or.inl ⟨Or.inr ⟨hs, hg⟩, Or.inr ⟨hg, by simpa using ha⟩⟩
      · exact Or.inr ⟨Or.inr ⟨hs, hg⟩, Or.inr ⟨hg, by simpa using ha⟩⟩
  · obtain ⟨hxe, ⟨-, h1⟩, -, h2⟩ := hx
    have hxs : x ∈ P.side ∧ x ∈ (q true).side :=
      hxe.elim (fun h' => ⟨h'.2.1, h'.2⟩) fun h' => ⟨h'.1, h'.1, h'.2.le⟩
    simp only [cond_true, cond_false, one_mul, neg_one_mul, neg_nonneg] at h1 h2
    rcases h1 with ⟨h0, ha⟩ | ⟨hg, hu⟩ <;> rcases h2 with ⟨h0', ha'⟩ | ⟨hg', hu'⟩
    · exact Or.inl ⟨⟨h0, le_antisymm ha' ha⟩, hxs.2⟩
    · refine Or.inr ⟨⟨h0, hxs.1, hg'⟩, ?_⟩
      show (0 : ℝ) ≤ (bif true then -1 else 1) * (P.sign x * (φ x).im)
      simp only [cond_true, neg_one_mul, neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos ha hu'
    · refine Or.inr ⟨⟨h0', hxs.1, hg⟩, ?_⟩
      show (0 : ℝ) ≤ (bif true then -1 else 1) * (P.sign x * (φ x).im)
      simp only [cond_true, neg_one_mul, neg_nonneg]
      exact mul_nonpos_of_nonpos_of_nonneg ha' hu
    · exact absurd (le_antisymm hu' hu) (hB.im_ne_zero_of_copy hφ hxs.1 hg)
  · obtain ⟨hxs, hns⟩ := hchart x hx
    obtain ⟨g, O, hg, hO, hgr, hg0, hiff⟩ := h.seam_chart true x hxs
    have hxO : x ∈ O := (hgr ▸ hg0 ▸ mem_range_self 0 : x ∈ (q true).edge ∩ O).2
    filter_upwards [hO.mem_nhds hxO] with y hyO hys
    have hye : y ∈ (q true).edge := by
      rw [h.edge_eq]
      exact Or.inl (h.sutures_subset true hys)
    have hyr : y ∈ (q true).edge ∩ O := ⟨hye, hyO⟩
    rw [← hgr] at hyr
    obtain ⟨w, rfl⟩ := hyr
    have hw0 : 0 ≤ w.im := (hiff w).2.1.1 (h.sutures_subset true hys).1
    have hw : w.im = 0 := by
      refine le_antisymm ((hiff w).2.2.1.1 (by_contra fun hns' => (hiff w).2.2.2 ?_)) hw0
      exact (h.sutures_iff true _ (h.sutures_subset true hys) hns').1 hys
    set S : Set N := g '' {v | v.im = 0}
    have hS : IsPreconnected S := (convex_hyperplane Complex.imLm.isLinear 0).isPreconnected.image g
      hg.continuous.continuousOn
    have hSsub : S ⊆ seam P.pattern q \ P.pattern.sutures := by
      rintro _ ⟨v, hv : v.im = 0, rfl⟩
      have hve : g v ∈ P.pattern.edge := (hiff v).2.1.2 hv.ge
      refine ⟨⟨hve, IsCutLevel.mem_sheet (b := true) ?_ ((hiff v).2.2.1.2 hv.le)⟩, (hiff v).2.2.2⟩
      exact h.edge_subset_side true (hgr ▸ mem_range_self v : g v ∈ (q true).edge ∩ O).1
    exact h.filled_preconnected true S hSsub hS
      ⟨x, ⟨0, by simp, hg0⟩, hx.1⟩ ⟨w, hw, rfl⟩
  · obtain ⟨hxs, hns⟩ := hchart x hx
    obtain ⟨g, O, hg, hO, hgr, hg0, hiff⟩ := h.seam_chart true x hxs
    obtain ⟨h0, -, hau⟩ := hB.mem_seam_of_filled hφ hx.1
    have hgE : ∀ w, g w ∈ (q true).edge := fun w =>
      (hgr ▸ mem_range_self w : g w ∈ (q true).edge ∩ O).1
    set γ : ℝ → N := fun s => g ((s : ℂ) * Complex.I)
    have hγc : Continuous γ := hg.continuous.comp (Complex.continuous_ofReal.mul continuous_const)
    have hγ0 : γ 0 = x := by simp [γ, hg0]
    have hγC : ∀ s, γ s ∈ connectedComponentIn ((q true).edge ∩ L) x := fun s => by
      refine ((convex_hyperplane Complex.reLm.isLinear 0).isPreconnected.image g
        hg.continuous.continuousOn).subset_connectedComponentIn ⟨0, by simp, hg0⟩ ?_
        (mem_image_of_mem g (show ((s : ℂ) * Complex.I).re = 0 by simp))
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨hgE v, (hiff v).1.2 hv⟩
    set ς : ℝ := bif e then 1 else -1
    have hς : ς = 1 ∨ ς = -1 := by cases e <;> simp [ς]
    -- one of sign and imaginary part is strictly on the other side
    rcases lt_or_ge (ς * P.sign x) 0 with ha | ha
    · refine mem_closure_of_tendsto
        ((hγ0 ▸ hγc.tendsto 0 : Tendsto γ (𝓝 0) (𝓝 x)).mono_left nhdsWithin_le_nhds)
        (b := 𝓝[>] (0 : ℝ)) ?_
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ς * P.sign (γ s) < 0 :=
        (continuous_const.mul (P.continuous_sign.comp hγc)).continuousAt.eventually_lt
          continuousAt_const (by simpa [hγ0] using ha)
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs hs0
      refine ⟨hγC s, fun hW => ?_⟩
      rcases hW.2 with hW' | hW'
      · exact hs.not_ge hW'.2
      have hmem : γ s ∈ P.side := by
        rcases hW.1 with h' | h'
        exacts [h'.2.1, h'.1]
      have hside : γ s ∈ (q !true).side := ⟨hmem, hW'.1.ge⟩
      have hs' := (hiff _).2.2.1.1 hside
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero] at hs'
      exact hs'.not_gt hs0
    · have hu : ς * (φ x).im < 0 := by
        by_contra hu
        have h4 := mul_nonneg ha (not_lt.1 hu)
        rcases hς with h' | h' <;> rw [h'] at h4 <;> nlinarith
      refine mem_closure_of_tendsto
        ((hγ0 ▸ hγc.tendsto 0 : Tendsto γ (𝓝 0) (𝓝 x)).mono_left nhdsWithin_le_nhds)
        (b := 𝓝[<] (0 : ℝ)) ?_
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ς * (φ (γ s)).im < 0 :=
        (continuous_const.mul (Complex.continuous_im.comp
          (hφ.contMDiff.continuous.comp hγc))).continuousAt.eventually_lt
          continuousAt_const (by simpa [hγ0] using hu)
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs hs0
      refine ⟨hγC s, fun hW => ?_⟩
      rcases hW.2 with hW' | hW'
      · have hs' := (hiff _).2.1.1 hW'.1
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero] at hs'
        exact hs'.not_gt hs0
      · exact hs.not_ge hW'.2

/-- The collar of a thin cornered cut that is a cut level has non-negative index. -/
theorem index_collar_nonneg (hB : B.IsThin c ε) (hφ : P.IsSheet φ)
    (h : IsCutLevel P.pattern (P.cornerCut φ c ε) L) :
    0 ≤ (P.cornerCut φ c ε true).index L :=
  (h.isBorderedLevel true).index_nonneg (hB.isSplit_cornerHalf hφ h)

end Canon.Sutured.CutCollar.Bounds.IsThin
