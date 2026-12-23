/-
A graph over the height is carried onto a vertical line by a strip motion.
-/
import Canon.Lemmas.Port.Analysis.DiffeomorphStep
import Canon.Lemmas.Sutured.VerticalArcs.StripMotion
import Mathlib.Analysis.ODE.Gronwall

/-!
# Horizontal shifts of graphs

A horizontal field with support in a window narrower than a turn moves a graph over the height
onto a vertical line of the window, keeping all heights.

## Main results

* `Sutured.exists_stripMotion_graph`
-/

open Complex Set Filter Function
open scoped Real ContDiff Topology

noncomputable section

namespace Sutured

/-- A graph over a compact set of heights inside a window is carried onto a vertical line of the
window by a strip motion that keeps all heights and rests outside the turns of the window. -/
theorem exists_stripMotion_graph {g : ℝ → ℝ} {W K : Set ℝ} (hW : IsOpen W) (hK : IsCompact K)
    (hKW : K ⊆ W) (hg : ContDiffOn ℝ ∞ g W) {a b c : ℝ} (hb : b ≤ a + 2 * π) (hc : c ∈ Ioo a b)
    (hgK : ∀ t ∈ K, g t ∈ Ioo a b) :
    ∃ G, IsStripMotion G ∧ (∀ τ z, (G τ z).im = z.im) ∧
      (∀ τ z, (∀ k : ℤ, z.re + k * (2 * π) ∉ Ioo a b) → G τ z = z) ∧
      (∀ τ z, z.im ∉ W → G τ z = z) ∧
      ∀ t ∈ K, G 1 (g t + t * I) = c + t * I := by
  obtain ⟨η, hη, hη1, hηs, hηW⟩ := Port.exists_contDiff_bump hK hW hKW
  -- the shift to make, cut off
  set d : ℝ → ℝ := fun t => η t * (c - g t) with hd_def
  have hd : ContDiff ℝ ∞ d := contDiff_iff_contDiffAt.2 fun t => by
    by_cases ht : t ∈ W
    · exact hη.contDiffAt.mul (contDiffAt_const.sub (hg.contDiffAt (hW.mem_nhds ht)))
    · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds fun h => ht (hηW h)] with s hs
      simp [hd_def, image_eq_zero_of_notMem_tsupport hs]
  have hdK : ∀ t ∈ K, d t = c - g t := fun t ht => by
    simp [hd_def, (hη1.self_of_nhdsSet t ht)]
  -- a window containing the segments
  set P : Set ℝ := insert c (g '' K) with hP
  have hPc : IsCompact P := (hK.image_of_continuousOn (hg.continuousOn.mono hKW)).insert c
  have hPab : P ⊆ Ioo a b := insert_subset hc (image_subset_iff.2 hgK)
  obtain ⟨lo, hlo, hlow⟩ := hPc.exists_isMinOn (insert_nonempty _ _) continuousOn_id
  obtain ⟨hi, hhi, hhigh⟩ := hPc.exists_isMaxOn (insert_nonempty _ _) continuousOn_id
  obtain ⟨ρ, hρ, hρ1, hρs, hρab⟩ := Port.exists_contDiff_bump (isCompact_Icc (a := lo) (b := hi))
    isOpen_Ioo fun x hx =>
      ⟨(hPab hlo).1.trans_le hx.1, hx.2.trans_lt (hPab hhi).2⟩
  set V : ℂ → ℂ := fun z => ((ρ z.re * d z.im : ℝ) : ℂ) with hV_def
  have hV : ContDiff ℝ ∞ V :=
    ofRealCLM.contDiff.comp ((hρ.comp reCLM.contDiff).mul (hd.comp imCLM.contDiff))
  have hV0 : ∀ z, z ∉ tsupport ρ ×ℂ tsupport η → V z = 0 := fun z hz => by
    simp only [mem_reProdIm, not_and_or] at hz
    rcases hz with h | h <;> simp [hV_def, hd_def, image_eq_zero_of_notMem_tsupport h]
  have hC : IsCompact (tsupport ρ ×ℂ tsupport η) := hρs.isCompact.reProdIm hηs.isCompact
  have hVs : HasCompactSupport V := HasCompactSupport.intro hC hV0
  obtain ⟨Θ, hΘs, hΘ0, hΘd, hΘadd, hΘfix⟩ := SmoothFlow.exists_contDiff_flow hV hVs
  -- heights do not change
  have him : ∀ τ z, (Θ τ z).im = z.im := fun τ z => by
    have h : ∀ s, HasDerivAt (fun s => (Θ s z).im) 0 s := fun s => by
      simpa [hV_def, comp_def] using imCLM.hasFDerivAt.comp_hasDerivAt s (hΘd s z)
    have := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) τ 0
    simpa [hΘ0] using this
  have hfam : Manifold.IsSupportedFamily {z : ℂ | a < z.re ∧ z.re < b} Θ :=
    ⟨hΘs, hΘ0, ⟨fun τ => Θ (-τ), hΘs.comp (contDiff_fst.neg.prodMk contDiff_snd), fun τ z =>
      ⟨show Θ (-τ) (Θ τ z) = z by rw [← hΘadd, neg_add_cancel, hΘ0],
        show Θ τ (Θ (-τ) z) = z by rw [← hΘadd, add_neg_cancel, hΘ0]⟩⟩,
      _, hC, fun z hz => hρab hz.1, fun τ z hz => hΘfix τ z (hV0 z hz)⟩
  obtain ⟨G, hG, hGe, hG0⟩ := IsStripMotion.of_supportedFamily (hc.1.trans hc.2) hb hfam
    fun e _ τ z => by rw [him]
  refine ⟨G, hG, fun τ z => ?_, hG0, fun τ z hzW => ?_, fun t ht => ?_⟩
  · by_cases h : ∃ k : ℤ, z.re + k * (2 * π) ∈ Ioo a b
    · obtain ⟨k, hk⟩ := h
      have hz : z = (z + k * (2 * π : ℝ)) + ((-k : ℤ) : ℂ) * (2 * π : ℝ) := by push_cast; ring
      rw [hz, hG.periodic_int, hGe τ _ (Ioo_subset_Icc_self (by simpa using hk))]
      simp [him]
    · simp only [not_exists] at h
      rw [hG0 τ z h]
  · by_cases h : ∃ k : ℤ, z.re + k * (2 * π) ∈ Ioo a b
    · obtain ⟨k, hk⟩ := h
      have hfix : Θ τ (z + k * (2 * π : ℝ)) = z + k * (2 * π : ℝ) := by
        refine hΘfix τ _ (hV0 _ fun hm => hzW ?_)
        simpa using hηW hm.2
      have h1 := hGe τ (z + k * (2 * π : ℝ)) (Ioo_subset_Icc_self (by simpa using hk))
      rwa [hfix, hG.periodic_int, add_left_inj] at h1
    · simp only [not_exists] at h
      exact hG0 τ z h
  -- on the segment the field is constant
  set x₀ := g t with hx₀
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, x₀ + s * (c - x₀) ∈ Icc lo hi := fun s hs => by
    have h1 : lo ≤ x₀ := hlow (show x₀ ∈ P from mem_insert_of_mem _ ⟨t, ht, rfl⟩)
    have h2 : x₀ ≤ hi := hhigh (show x₀ ∈ P from mem_insert_of_mem _ ⟨t, ht, rfl⟩)
    have h3 : lo ≤ c := hlow (mem_insert c _)
    have h4 : c ≤ hi := hhigh (mem_insert c _)
    exact (convex_Icc lo hi).add_smul_sub_mem ⟨h1, h2⟩ ⟨h3, h4⟩ hs
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s : ℝ => ((x₀ + s * (c - x₀) : ℝ) : ℂ) + t * I)
      (V (((x₀ + s * (c - x₀) : ℝ) : ℂ) + t * I)) (Icc 0 1) s := fun s hs => by
    have hval : V (((x₀ + s * (c - x₀) : ℝ) : ℂ) + t * I) = ((c - x₀ : ℝ) : ℂ) := by
      have h1 : ρ (x₀ + s * (c - x₀)) = 1 := hρ1.self_of_nhdsSet _ (hmem s hs)
      have e1 : (((x₀ + s * (c - x₀) : ℝ) : ℂ) + t * I).re = x₀ + s * (c - x₀) := by simp
      have e2 : (((x₀ + s * (c - x₀) : ℝ) : ℂ) + t * I).im = t := by simp
      show ((ρ _ * d _ : ℝ) : ℂ) = _
      rw [e1, e2, h1, hdK t ht, one_mul]
    rw [hval]
    simpa using ((((hasDerivAt_id s).mul_const (c - x₀)).const_add x₀).ofReal_comp.add_const
      ((t : ℂ) * I)).hasDerivWithinAt
  obtain ⟨L, B, hL, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hV.of_le (by simp)) hVs
  have key := ODE_solution_unique (v := fun _ => V) (K := L) (fun _ => hL)
    (f := fun s => Θ s (x₀ + t * I)) (g := fun s : ℝ => ((x₀ + s * (c - x₀) : ℝ) : ℂ) + t * I)
    (a := 0) (b := 1) (hΘs.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun u _ => (hΘd u _).hasDerivWithinAt) (by fun_prop)
    (fun u hu =>
      ((hline u (Ico_subset_Icc_self hu)).mono Ico_subset_Icc_self).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Iio 1, isOpen_Iio, hu.2, fun w hw => ⟨le_trans hu.1 hw.2, hw.1⟩⟩))
    (by simp [hΘ0]) (right_mem_Icc.2 zero_le_one)
  rw [hGe 1 _ (Ioo_subset_Icc_self (by simpa using hgK t ht))]
  simpa [show x₀ + (1 : ℝ) * (c - x₀) = c by ring] using key

end Sutured
