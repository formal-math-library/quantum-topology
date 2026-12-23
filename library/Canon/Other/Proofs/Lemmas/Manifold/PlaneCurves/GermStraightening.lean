import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Link.WindowPush
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Straightening the germ of a curve that leaves the real axis

A curve that leaves the real axis transversally is near its foot the graph of a function of the
height. A diffeomorphism of the plane that keeps all heights, fixes the axis and is supported near
one vertical line carries the graph of one such function near the axis onto that of another.
-/

noncomputable section

open Complex Set Filter Function Metric
open scoped Topology ContDiff Manifold

namespace Canon.PlaneCurves

/-- A smooth function with nonzero derivative at a point has a smooth inverse near it. -/
lemma exists_localInverse_contDiffOn {h : ℝ → ℝ} {U : Set ℝ} {t₀ : ℝ} (hU : IsOpen U)
    (ht₀ : t₀ ∈ U) (hh : ContDiffOn ℝ ∞ h U) (hd : deriv h t₀ ≠ 0) :
    ∃ (τ : ℝ → ℝ) (W : Set ℝ), IsOpen W ∧ h t₀ ∈ W ∧ ContDiffOn ℝ ∞ τ W ∧
      ∀ᶠ t in 𝓝 t₀, τ (h t) = t := by
  have hat : ∀ t ∈ U, ContDiffAt ℝ ∞ h t := fun t ht => hh.contDiffAt (hU.mem_nhds ht)
  have hd0 := ((hat t₀ ht₀).differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hd
  set e := (hat t₀ ht₀).toOpenPartialHomeomorph h hd0 (by simp) with he
  set V := e.source ∩ (U ∩ deriv h ⁻¹' {0}ᶜ)
  have hV : IsOpen V := e.open_source.inter
    ((hh.continuousOn_deriv_of_isOpen hU (by simp)).isOpen_inter_preimage hU isOpen_compl_singleton)
  have htV : t₀ ∈ V :=
    ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ hd0 (by simp), ht₀, hd⟩
  refine ⟨e.symm, e '' V, e.isOpen_image_of_subset_source hV inter_subset_left, ⟨t₀, htV, rfl⟩,
    ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine (e.contDiffAt_symm_deriv (f₀' := deriv h s) hs.2.2 (e.map_source hs.1) ?_
      ?_).contDiffWithinAt
    · rw [e.left_inv hs.1]
      exact ((hat s hs.2.1).differentiableAt (by simp)).hasDerivAt
    · rw [e.left_inv hs.1]
      exact hat s hs.2.1
  · filter_upwards [hV.mem_nhds htV] with t ht
    exact e.left_inv ht.1

/-- A curve that leaves the real axis transversally is near its foot a graph over the height. -/
lemma exists_graph_of_transverse {u : ℝ → ℂ} {U : Set ℝ} {t₀ : ℝ} (hU : IsOpen U) (ht₀ : t₀ ∈ U)
    (hu : ContDiffOn ℝ ∞ u U) (him : (u t₀).im = 0) (hd : (deriv u t₀).im ≠ 0) :
    ∃ (g : ℝ → ℝ) (W : Set ℝ), IsOpen W ∧ (0 : ℝ) ∈ W ∧ ContDiffOn ℝ ∞ g W ∧
      g 0 = (u t₀).re ∧ ∀ᶠ t in 𝓝 t₀, u t = g (u t).im + (u t).im * I := by
  have hh : ContDiffOn ℝ ∞ (fun t => (u t).im) U := imCLM.contDiff.comp_contDiffOn hu
  have hdh : deriv (fun t => (u t).im) t₀ = (deriv u t₀).im :=
    (imCLM.hasFDerivAt.comp_hasDerivAt t₀
      (((hu.contDiffAt (hU.mem_nhds ht₀)).differentiableAt (by simp)).hasDerivAt)).deriv
  obtain ⟨τ, W, hW, hW0, hτ, hev⟩ := exists_localInverse_contDiffOn hU ht₀ hh (by rwa [hdh])
  refine ⟨fun y => (u (τ y)).re, W ∩ τ ⁻¹' U,
    hτ.continuousOn.isOpen_inter_preimage hW hU, ?_, ?_, ?_, ?_⟩
  · refine ⟨by rwa [him] at hW0, ?_⟩
    show τ 0 ∈ U
    rw [← him, hev.self_of_nhds]
    exact ht₀
  · exact reCLM.contDiff.comp_contDiffOn
      (hu.comp (hτ.mono inter_subset_left) fun y hy => hy.2)
  · show (u (τ 0)).re = _
    rw [← him, hev.self_of_nhds]
  · filter_upwards [hev] with t ht
    show u t = ((u (τ (u t).im)).re : ℂ) + _
    rw [ht, re_add_im]

/-- A diffeomorphism that keeps all heights, fixes the real axis and is supported near one
vertical line carries one graph over the height near the axis onto another with the same foot. -/
theorem exists_diffeomorph_germ {g g' : ℝ → ℝ} {W : Set ℝ} (hW : IsOpen W) (h0 : (0 : ℝ) ∈ W)
    (hg : ContDiffOn ℝ ∞ g W) (hg' : ContDiffOn ℝ ∞ g' W) (heq : g 0 = g' 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ H G : ℂ → ℂ, ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ G ∧ LeftInverse G H ∧ RightInverse G H ∧
      (∀ z, (H z).im = z.im) ∧ (∀ z : ℂ, ε ≤ |z.re - g 0| ∨ z.im = 0 → H z = z) ∧
      ∀ᶠ y in 𝓝 (0 : ℝ), H (g y + y * I) = g' y + y * I := by
  let χ : ContDiffBump (g 0) := ⟨ε / 2, ε, by positivity, by linarith⟩
  obtain ⟨C, hC⟩ := (χ.hasCompactSupport.deriv).exists_bound_of_continuous
    ((χ.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (g 0))
  set δ : ℝ → ℝ := fun y => g' y - g y
  have hδ : ContDiffOn ℝ ∞ δ W := hg'.sub hg
  obtain ⟨r, hr, hrW, hsmall⟩ : ∃ r > 0, closedBall (0 : ℝ) (2 * r) ⊆ W ∧
      ∀ y ∈ closedBall (0 : ℝ) (2 * r), C * |δ y| ≤ 1 / 2 := by
    have hc : ContinuousAt δ 0 := hδ.continuousOn.continuousAt (hW.mem_nhds h0)
    have hz : δ 0 = 0 := by simp [δ, heq]
    have hev : ∀ᶠ y in 𝓝 (0 : ℝ), y ∈ W ∧ C * |δ y| ≤ 1 / 2 :=
      Filter.Eventually.and (hW.mem_nhds h0)
        ((continuousAt_const.mul hc.abs).eventually (ge_mem_nhds (by simp [hz])))
    obtain ⟨r, hr, hsub⟩ := (nhds_basis_closedBall.eventually_iff).1 hev
    refine ⟨r / 2, half_pos hr, fun y hy => (hsub ?_).1, fun y hy => (hsub ?_).2⟩ <;>
      rwa [mul_div_cancel₀ _ two_ne_zero] at hy
  let η : ContDiffBump (0 : ℝ) := ⟨r, 2 * r, hr, by linarith⟩
  set d : ℝ → ℝ := fun y => η y • δ y
  have hd : ContDiff ℝ ∞ d :=
    contDiff_bump_smul η.contDiff hW hδ (by rw [η.tsupport_eq]; exact hrW)
  have hdC : ∀ y, C * |d y| ≤ 1 / 2 := fun y => by
    by_cases hy : y ∈ closedBall (0 : ℝ) (2 * r)
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ hC0) (hsmall y hy)
      rw [show |d y| = |η y| * |δ y| from abs_mul _ _, abs_of_nonneg η.nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) η.le_one
    · have : d y = 0 := by
        simp only [d, η.zero_of_le_dist (le_of_lt (not_le.1 hy)), zero_smul]
      simp [this]
  set v : ℝ × ℝ → ℝ := fun p => d p.1 * χ p.2
  have hv : ContDiff ℝ ∞ v := (hd.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_fibre hv fun p w => by
    have h1 : HasFDerivAt v (d p.1 • (deriv χ p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        χ p.2 • (deriv d p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      (((hd.differentiable (by simp) p.1).hasDerivAt).comp_hasFDerivAt p hasFDerivAt_fst).mul
        (((χ.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p
          hasFDerivAt_snd)
    rw [h1.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, add_zero, Real.norm_eq_abs, abs_mul]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |d p.1| * |deriv χ p.2| ≤ |d p.1| * C :=
          mul_le_mul_of_nonneg_left (by simpa using hC p.2) (abs_nonneg _)
      _ ≤ 1 / 2 := by rw [mul_comm]; exact hdC _
  have hcoord : ContDiff ℝ ∞ fun z : ℂ => (z.im, z.re) :=
    imCLM.contDiff.prodMk reCLM.contDiff
  have hback : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2 : ℂ) + p.1 * I :=
    (ofRealCLM.contDiff.comp contDiff_snd).add
      ((ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
  refine ⟨fun z => ((Φ (z.im, z.re)).2 : ℂ) + (Φ (z.im, z.re)).1 * I,
    fun z => ((Φ.symm (z.im, z.re)).2 : ℂ) + (Φ.symm (z.im, z.re)).1 * I,
    hback.comp (Φ.contMDiff.contDiff.comp hcoord),
      hback.comp (Φ.symm.contMDiff.contDiff.comp hcoord),
    fun z => ?_, fun z => ?_, fun z => by simp [hΦ], fun z hz => ?_, ?_⟩
  · simp [re_add_im]
  · simp [re_add_im]
  · have hv0 : v (z.im, z.re) = 0 := by
      rcases hz with hz | hz
      · exact mul_eq_zero_of_right _ (χ.zero_of_le_dist (by rwa [Real.dist_eq]))
      · refine mul_eq_zero_of_left ?_ _
        simp [d, δ, hz, heq]
    simp [hΦ, hv0, re_add_im]
  · have hη1 : ∀ᶠ y in 𝓝 (0 : ℝ), η y = 1 := η.eventuallyEq_one
    have hgc : ContinuousAt g 0 := hg.continuousOn.continuousAt (hW.mem_nhds h0)
    have hχ1 : ∀ᶠ y in 𝓝 (0 : ℝ), χ (g y) = 1 := hgc.eventually χ.eventuallyEq_one
    filter_upwards [hη1, hχ1] with y h1 h2
    simp [hΦ, v, d, δ, h1, h2]

end Canon.PlaneCurves

end
