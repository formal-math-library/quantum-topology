/-
The curve from the edge of a disc to a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeFront
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckIntegral

/-!
# The curve from an edge to a handle

The curve that begins at the edge of a holomorphic disc and leads to a small handle is smooth, and
its derivatives are bounded, uniformly in the edge and the size of the handle. In the neck it may
change fast.

## Main result

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_edgeCurve_le`
-/

open Complex Filter Manifold MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w δ d σ κ ℓ : ℝ} {C : ℕ → ℝ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {P : ℂ → S} {ν : ℂ × ℝ → ℂ} {f : ℝ × ℝ → ℂ}

/-- The edge is a smooth function. -/
theorem IsEdge.contDiff_re (hf : IsEdge σ κ ℓ C ν f) (hℓ : 0 < ℓ) :
    ContDiff ℝ ∞ fun s => (f (s, 0)).re := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ Ioo (-ℓ) ℓ) := isOpen_univ.prod isOpen_Ioo
  rw [contDiff_iff_contDiffAt]
  intro s
  exact reCLM.contDiff.contDiffAt.comp s ((hf.contDiffOn.contDiffAt (x := (s, 0)) (hO.mem_nhds
    ⟨mem_univ _, by constructor <;> linarith⟩)).comp s (contDiffAt_id.prodMk contDiffAt_const))

/-- The derivatives of the edge. -/
theorem IsEdge.abs_deriv_le (hf : IsEdge σ κ ℓ C ν f) (hℓ : 0 < ℓ) (s : ℝ) (k : ℕ) :
    |deriv^[k + 1] (fun s => (f (s, 0)).re) s| ≤ C (k + 1) * Real.exp (-κ * |s|) := by
  have h1 : DerivBoundAt (fun k => C (k + 1)) (Real.exp (-κ * |s|))
      (fun s : ℝ => ((deriv (fun s => (f (s, 0)).re) ((0 : ℝ × ℝ) +
        ContinuousLinearMap.inl ℝ ℝ ℝ s).1 : ℝ) : ℂ)) s := by
    refine DerivBoundAt.comp_affine (Φ := fun p : ℝ × ℝ =>
      ((deriv (fun s => (f (s, 0)).re) p.1 : ℝ) : ℂ)) ?_ (ContinuousLinearMap.norm_inl_le_one ℝ ℝ ℝ)
    rw [zero_add]
    exact hf.derivBoundAt_deriv hℓ s 0
  have h2 := (h1.clm reCLM).norm_le k
  simp only [reCLM_norm, one_mul, reCLM_apply, ofReal_re, zero_add, ContinuousLinearMap.inl_apply,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, iteratedDeriv_eq_iterate] at h2
  exact h2

/-- The curve in the page has bounded derivatives. -/
private theorem derivBoundAt_edge {ξ : ℝ × ℝ → ℂ} (hf : IsEdge σ κ ℓ C ν f) {μ s t : ℝ}
    (hξ : ξ =ᶠ[𝓝 (s, t)] fun p => f (p.1, μ - p.2)) (ht : μ - t ∈ Ioo (-ℓ) ℓ) :
    ContDiffAt ℝ ∞ ξ (s, t) ∧ DerivBoundAt (fun k => C (k + 1)) (Real.exp (-κ * |s|))
      (fun x => fderiv ℝ ξ x (1, 0)) (s, t) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun p => by
    rw [one_mul]
    refine max_le (norm_fst_le p) (le_trans ?_ (norm_snd_le p))
    change ‖-p.2‖ ≤ ‖p.2‖
    rw [norm_neg]
  have hLp (p : ℝ × ℝ) : (0, μ) + L p = (p.1, μ - p.2) := by
    ext
    · simp [L]
    · change μ + -p.2 = μ - p.2
      ring
  simp only [← hLp] at hξ
  have hO : IsOpen ((univ : Set ℝ) ×ˢ Ioo (-ℓ) ℓ) := isOpen_univ.prod isOpen_Ioo
  have hA : ContDiff ℝ ∞ fun p => (0, μ) + L p := contDiff_const.add L.contDiff
  have hmem : (0, μ) + L (s, t) ∈ (univ : Set ℝ) ×ˢ Ioo (-ℓ) ℓ := by
    rw [hLp]
    exact ⟨mem_univ _, ht⟩
  have h1 := hf.contDiffOn.contDiffAt (hO.mem_nhds hmem)
  refine ⟨(h1.comp (s, t) hA.contDiffAt).congr_of_eventuallyEq hξ, ?_⟩
  have h2 : DerivBoundAt (fun k => C (k + 1)) (Real.exp (-κ * |s|))
      (fun p => fderiv ℝ f ((0, μ) + L p) (1, 0)) (s, t) := by
    refine DerivBoundAt.comp_affine (Φ := fun p => fderiv ℝ f p (1, 0)) ?_ hL
    rw [hLp]
    exact hf.derivBoundAt_fderiv s ht (by simp)
  refine h2.congr_eventuallyEq ?_
  filter_upwards [hξ.fderiv (𝕜 := ℝ), hA.continuous.continuousAt.eventually (hO.mem_nhds hmem)]
    with p h3 h4
  rw [h3]
  have h5 := (hf.contDiffOn.contDiffAt (hO.mem_nhds h4)).differentiableAt (by simp)
  have h6 := h5.hasFDerivAt.comp p (L.hasFDerivAt.const_add (0, μ))
  refine (DFunLike.congr_fun h6.fderiv ((1 : ℝ), (0 : ℝ))).trans ?_
  simp [L]

/-- The integral of a smooth function to a fixed time. -/
private theorem contDiff_integral_sub {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (D : ℝ) :
    (∀ t, HasDerivAt (fun t => ∫ u in t..D, g u) (-g t) t) ∧
      ContDiff ℝ ∞ fun t => ∫ u in t..D, g u := by
  have h1 (t : ℝ) : HasDerivAt (fun t => ∫ u in t..D, g u) (-g t) t :=
    intervalIntegral.integral_hasDerivAt_left (hg.continuous.intervalIntegrable _ _)
      (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt
  refine ⟨h1, contDiff_infty_iff_deriv.2 ⟨fun t => (h1 t).differentiableAt, ?_⟩⟩
  rw [funext fun t => (h1 t).deriv]
  exact hg.neg

/-- **The curve from an edge to a handle** is bounded, except in the neck. -/
theorem IsSqueeze.exists_edgeCurve_le (hν : IsSqueeze w δ P ν) (hw : 0 < w) (hδ : 0 < δ)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z))
    (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) {d : ℝ} (hd : 2 < d)
    (H : Handle w d) :
    ∃ K : ℝ, ∀ᶠ μ in 𝓝[>] 0, ∀ D f, IsEdge σ κ ℓ C ν f → IsNeck H μ D ν →
      let h := neckHeight H.stretch μ D
      let ξ := edgeCurve σ μ d D (stripTurn μ ν h) f
      ContDiffOn ℝ ∞ ξ (univ ×ˢ Ioo (-(ℓ / 2)) D) ∧ (∀ s, ∀ t ∈ Ico (D - μ) D, ξ (s, t) = 0) ∧
      (∀ k, ∃ C', ∀ s, ∀ t ∈ Ioo (-(ℓ / 2)) D,
        ‖iteratedFDeriv ℝ k (fun x => fderiv ℝ ξ x (1, 0)) (s, t)‖ ≤ C' * Real.exp (-κ * |s|)) ∧
      ∀ s, ∀ t ∈ Ico 0 D, let ξ' x := fderiv ℝ ξ x (1, 0)
        |(ξ (s, t)).im| + |(ξ' (s, t)).im| ≤ K * μ * h t ∧
          ‖ξ' (s, t)‖ + ‖fderiv ℝ ξ' (s, t) (1, 0)‖ ≤ K * Real.exp (-κ * |s|) ∧
          ‖fderiv ℝ ξ (s, t) (0, 1)‖ + ‖fderiv ℝ ξ' (s, t) (0, 1)‖ ≤
            if t ≤ D - μ * d then K else K / μ := by
  obtain ⟨B, hB⟩ := hν.exists_edgeCurve_eq_add hP hw hδ hσ hκ.le hℓ C hd H
  obtain ⟨k, hk, -, hk'⟩ := hν.exists_neckHeight_eq hδ H
  obtain ⟨K₀, hK₀, hint⟩ := H.exists_integral_neckHeight_le (by linarith)
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hd2 : 0 < d - 2 := by linarith
  set k₂ := k + 1 + 2 / (d - 2) with hk₂
  set K₁ := (|B 0| + |B 1|) / (k * Real.exp (-2)) + (|C 1| + |C 2| + 2 * |B 1| + 2 * |B 2|) with hK₁
  set K₂ := (K₀ + 1) * (k₂ + 1) * (|C 0| + 2 * |C 1| + 2 * |C 2| + |C 3|) with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨K₁ + K₂, ?_⟩
  filter_upwards [hB, hk' (d + 3) 1 one_pos, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds one_pos),
    nhdsWithin_le_nhds (gt_mem_nhds (show 0 < ℓ / 2 by positivity))]
    with μ h1 h2 hμ hμ1 hμℓ D f hf hN
  replace hμ : 0 < μ := hμ
  obtain ⟨hD, h3, h4⟩ := h2 D hN
  obtain ⟨R, hR⟩ := h1 D f hf hN
  intro h ξ
  set θ : ℝ → ℝ := fun s => (f (s, 0)).re with hθdef
  have hθ : ContDiff ℝ ∞ θ := hf.contDiff_re hℓ
  have hh : ContDiff ℝ ∞ h := contDiff_neckHeight H.contDiff_stretch
  have hhpos (t : ℝ) : 0 < h t := neckHeight_pos H.stretch_pos hμ.ne' t
  have hgc : ContDiff ℝ ∞ fun u => neckCut μ d D u * h u := contDiff_neckCut.mul hh
  obtain ⟨hG', hG⟩ := contDiff_integral_sub hgc D
  set G : ℝ → ℝ := fun t => ∫ u in t..D, neckCut μ d D u * h u with hGdef
  -- the three parts of the curve
  have edge (s t : ℝ) (ht : t < μ / 16) : ξ =ᶠ[𝓝 (s, t)] fun p => f (p.1, μ - p.2) := by
    filter_upwards [continuousAt_snd.eventually (gt_mem_nhds ht)] with p hp
    exact edgeCurve_eq_of_le hμ (le_of_lt hp)
  have front (s t : ℝ) (ht : t ∈ Ioo (-μ) (2 * μ)) :
      ξ =ᶠ[𝓝 (s, t)] fun p => θ p.1 + μ * R (p.1, p.2 / μ) := by
    filter_upwards [continuousAt_snd.eventually (isOpen_Ioo.mem_nhds ht)] with p hp
    have h5 := (hR p.1 (p.2 / μ) ⟨by rw [lt_div_iff₀ hμ]; linarith [hp.1],
      by rw [div_lt_iff₀ hμ]; exact hp.2⟩).2
    rwa [mul_div_cancel₀ _ hμ.ne'] at h5
  have strip (s t : ℝ) (ht : t ∈ Ioo μ D) : ξ =ᶠ[𝓝 (s, t)]
      fun p => neckCut μ d D p.2 * θ p.1 + G p.2 * (σ * I * deriv θ p.1) := by
    filter_upwards [continuousAt_snd.eventually (isOpen_Ioo.mem_nhds ht)] with p hp
    exact edgeCurve_eq_of_ge hμ hp.1.le hp.2.le
  have key : ∃ B' : ℕ → ℝ, ∀ s, ∀ t ∈ Ioo (-(ℓ / 2)) D, ContDiffAt ℝ ∞ ξ (s, t) ∧
      DerivBoundAt B' (Real.exp (-κ * |s|)) (fun x => fderiv ℝ ξ x (1, 0)) (s, t) := by
    obtain ⟨B₁, hB₁⟩ := exists_derivBoundAt_front B (fun k => C (k + 1)) hμ
    obtain ⟨B₂, hB₂⟩ := exists_derivBoundAt_strip (σ := σ) (fun k => C (k + 1))
      (contDiff_neckCut (d := d) (μ := μ) (D := D)) hG μ D
    refine ⟨fun k => |C (k + 1)| + |B₁ k| + |B₂ k|, fun s t ht => ?_⟩
    have hw0 := (Real.exp_pos (-κ * |s|)).le
    rcases lt_or_ge t (μ / 16) with h5 | h5
    · obtain ⟨h6, h7⟩ := derivBoundAt_edge hf (edge s t h5) ⟨by linarith, by linarith [ht.1]⟩
      exact ⟨h6, h7.mono (fun k => by
        linarith [le_abs_self (C (k + 1)), abs_nonneg (B₁ k), abs_nonneg (B₂ k)]) hw0⟩
    rcases le_or_gt t μ with h6 | h6
    · have h7 : t ∈ Ioo (-μ) (2 * μ) := ⟨by linarith, by linarith⟩
      obtain ⟨h8, h9⟩ := hB₁ hw0 (front s t h7) hθ (hR s (t / μ) ⟨by
        rw [lt_div_iff₀ hμ]; linarith, by rw [div_lt_iff₀ hμ]; linarith⟩).1
        (hf.derivBoundAt_deriv hℓ s t)
      exact ⟨h8, h9.mono (fun k => by
        linarith [le_abs_self (B₁ k), abs_nonneg (C (k + 1)), abs_nonneg (B₂ k)]) hw0⟩
    · obtain ⟨h8, h9⟩ := hB₂ ⟨h6.le, ht.2.le⟩ (strip s t ⟨h6, ht.2⟩) hθ
        (hf.derivBoundAt_deriv hℓ s t)
      exact ⟨h8, h9.mono (fun k => by
        linarith [le_abs_self (B₂ k), abs_nonneg (C (k + 1)), abs_nonneg (B₁ k)]) hw0⟩
  obtain ⟨B', hB'⟩ := key
  refine ⟨fun p hp => (hB' p.1 p.2 hp.2).1.contDiffWithinAt, fun s t ht => ?_, fun k =>
    ⟨B' k, fun s t ht => (hB' s t ht).2.norm_le k⟩, fun s t ht => ?_⟩
  · have h5 : ∫ u in t..D, neckCut μ d D u * h u = 0 := by
      refine (intervalIntegral.integral_congr fun u hu => ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le ht.2.le] at hu
      simp only [neckCut_eq_zero hd hμ (ht.1.trans hu.1), zero_mul]
    refine (edgeCurve_eq_of_ge hμ (by nlinarith [ht.1]) ht.2.le).trans ?_
    rw [h5, neckCut_eq_zero hd hμ ht.1]
    simp
  rcases le_or_gt t μ with h5 | h5
  · have h6 : t ≤ D - μ * (d + 1) := by linarith
    refine IsCurveBound.mono (isCurveBound_front (C := C) (B := B) (k := k * Real.exp (-2)) hμ
      hμ1.le hκ.le (front s t ⟨by linarith [ht.1], by linarith⟩) hθ (hR s (t / μ) ⟨by
        rw [lt_div_iff₀ hμ]; linarith [ht.1], by rw [div_lt_iff₀ hμ]; linarith⟩).1
      (hf.abs_deriv_le hℓ s 0) (hf.abs_deriv_le hℓ s 1) (by positivity) ?_ (by linarith))
      (by linarith) hμ (hhpos t).le
    change _ ≤ neckHeight H.stretch μ D t
    rw [h3 t h6]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hk.le
    rw [le_div_iff₀ hμ]
    linarith
  · have h6 : h t ≤ k₂ := by
      have h7 : 0 ≤ 2 / (d - 2) := by positivity
      rcases le_total t (D - μ * (d + 1)) with h8 | h8
      · refine (h3 t h8).trans_le ((mul_le_of_le_one_right hk.le (Real.exp_le_one_iff.2 ?_)).trans
          (by linarith))
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hμ.le
      · exact (h4 t h8).trans (by linarith)
    have h7 (u : ℝ) : |neckCut μ d D u * h u| ≤ h u := by
      rw [abs_mul, abs_of_pos (hhpos u)]
      exact mul_le_of_le_one_left (hhpos u).le (abs_neckCut_le u)
    refine IsCurveBound.mono (isCurveBound_strip (C := C) hμ hμ1.le hκ.le hσ1 hK₀
      (strip s t ⟨h5, ht.2⟩) hθ contDiff_neckCut hG ?_ (hf.abs_deriv_le hℓ s 0)
      (hf.abs_deriv_le hℓ s 1) (hf.abs_deriv_le hℓ s 2) (abs_neckCut_le t) ?_ ?_ ?_ h6)
      (by linarith) hμ (hhpos t).le
    · exact (abs_re_le_norm _).trans (hf.norm_le s 0 ⟨by linarith, hℓ⟩)
    · refine (abs_deriv_neckCut_le hd hμ t).trans ?_
      split_ifs
      · exact le_rfl
      · gcongr
        linarith
    · refine (intervalIntegral.abs_integral_le_integral_abs ht.2.le).trans
        ((intervalIntegral.integral_mono_on ht.2.le (hgc.continuous.abs.intervalIntegrable _ _)
          (hh.continuous.intervalIntegrable _ _) fun u _ => h7 u).trans (hint μ D t hμ ht.2.le))
    · rw [(hG' t).deriv, abs_neg]
      exact h7 t

end SeibergWitten.HeegaardPlug
