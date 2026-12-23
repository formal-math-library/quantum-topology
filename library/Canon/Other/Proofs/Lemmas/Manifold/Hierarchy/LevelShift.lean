import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide

/-!
# Shifting a compact side to a small height

The flow of a collar of the edge carries the side moved to a small height onto the side, with the
signs of the moved function.

## Main results

* `Canon.Chartwise.IsCompactSide.exists_diffeomorph_sub`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- For small heights a diffeomorphism carries the side moved to the height onto the side. -/
theorem IsCompactSide.exists_diffeomorph_sub (hh : IsCompactSide h) :
    ∃ δ > (0 : ℝ), ∀ ε, 0 ≤ ε → ε ≤ δ → ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      ∀ x, (0 < h (Φ x) ↔ 0 < h x - ε) ∧ (h (Φ x) = 0 ↔ h x - ε = 0) := by
  have hc := hh.contMDiff.continuous
  have hC : IsCompact {x | h x = 0} :=
    hh.isCompact.of_isClosed_subset (isClosed_eq hc continuous_const) fun x hx => ge_of_eq hx
  obtain ⟨F, X, δ, Ω, hF, hCΩ, -, hδ⟩ := exists_isFlowCollar (H := h) isOpen_univ
    hh.contMDiff.contMDiffOn hC (subset_univ _) (fun x hx => hh.regular x hx) fun x hx => hx
  obtain ⟨m, hm, hmin⟩ : ∃ m > (0 : ℝ), ∀ x, x ∉ Ω → 0 ≤ h x → m ≤ h x := by
    have hK : IsCompact ({x | 0 ≤ h x} \ Ω) := hh.isCompact.diff hF.isOpen
    rcases ({x | 0 ≤ h x} \ Ω).eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun x hx hx0 => absurd (h0.le ⟨hx0, hx⟩) (notMem_empty x)⟩
    obtain ⟨q, hq, hqmin⟩ := hK.exists_isMinOn hne hc.continuousOn
    exact ⟨h q, hq.1.lt_of_ne fun h0 => hq.2 (hCΩ h0.symm), fun x hx hx0 => hqmin ⟨hx0, hx⟩⟩
  refine ⟨min δ m / 2, half_pos (lt_min hδ hm), fun ε hε hεle => ?_⟩
  have hεδ : ε < δ := by linarith [min_le_left δ m, lt_min hδ hm]
  have hεm : ε < m := by linarith [min_le_right δ m, lt_min hδ hm]
  let Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N :=
    { toFun := F (-ε)
      invFun := F ε
      left_inv := fun x => by rw [← hF.add, add_neg_cancel, hF.zero]
      right_inv := fun x => by rw [← hF.add, neg_add_cancel, hF.zero]
      contMDiff_toFun := hF.contMDiff_time _
      contMDiff_invFun := hF.contMDiff_time _ }
  refine ⟨Φ, fun x => ?_⟩
  show (0 < h (F (-ε) x) ↔ 0 < h x - ε) ∧ (h (F (-ε) x) = 0 ↔ h x - ε = 0)
  by_cases hmem : x ∈ Ω ∧ |h x + -ε| < δ
  · rw [(hF.move x hmem.1 _ hmem.2).2, ← sub_eq_add_neg]
    exact ⟨Iff.rfl, Iff.rfl⟩
  -- otherwise the flow line meets no zero up to the time
  have hne : ∀ s ∈ Icc (-ε) 0, h (F s x) ≠ 0 := fun s hs h0 => by
    obtain ⟨hxΩ, hx⟩ := hF.move _ (hCΩ h0) (-s)
      (by rw [h0, zero_add, abs_neg, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    rw [← hF.add, neg_add_cancel, hF.zero, h0, zero_add] at hx
    rw [← hF.add, neg_add_cancel, hF.zero] at hxΩ
    exact hmem ⟨hxΩ, by rw [hx, abs_lt]; constructor <;> linarith [hs.1, hs.2]⟩
  have hx0 : h x ≠ 0 := by simpa [hF.zero] using hne 0 ⟨by linarith, le_rfl⟩
  have hnever : h (F (-ε) x) ≠ 0 := hne _ ⟨le_rfl, by linarith⟩
  have hcont : ContinuousOn (fun s => h (F s x)) (Icc (-ε) 0) :=
    (hc.comp (hF.continuous_flow.comp (continuous_id.prodMk continuous_const))).continuousOn
  have hpre := isPreconnected_Icc (a := -ε) (b := (0 : ℝ)) |>.image _ hcont
  have hm' : h x ∈ (fun s => h (F s x)) '' Icc (-ε) 0 :=
    ⟨0, ⟨by linarith, le_rfl⟩, congrArg h (hF.zero x)⟩
  have hb : h (F (-ε) x) ∈ (fun s => h (F s x)) '' Icc (-ε) 0 :=
    ⟨-ε, ⟨le_rfl, by linarith⟩, rfl⟩
  have hzero : (0 : ℝ) ∉ (fun s => h (F s x)) '' Icc (-ε) 0 := fun ⟨s, hs, h0⟩ => hne s hs h0
  rcases hx0.lt_or_gt with hneg | hpos
  · have : h (F (-ε) x) < 0 := hnever.lt_or_gt.resolve_right fun hgt =>
      hzero (hpre.Icc_subset hm' hb ⟨hneg.le, hgt.le⟩)
    exact ⟨iff_of_false this.not_gt (by linarith), iff_of_false this.ne (by linarith)⟩
  · have : 0 < h (F (-ε) x) := hnever.lt_or_gt.resolve_left fun hlt =>
      hzero (hpre.Icc_subset hb hm' ⟨hlt.le, hpos.le⟩)
    have hεx : ε < h x := by
      by_cases hxΩ : x ∈ Ω
      · refine absurd ⟨hxΩ, abs_lt.2 ⟨?_, ?_⟩⟩ hmem <;>
          linarith [(abs_lt.1 (hF.abs_lt x hxΩ)).2]
      · exact hεm.trans_le (hmin x hxΩ hpos.le)
    exact ⟨iff_of_true this (sub_pos.2 hεx), iff_of_false this.ne' (sub_pos.2 hεx).ne'⟩

end Canon.Chartwise

end
