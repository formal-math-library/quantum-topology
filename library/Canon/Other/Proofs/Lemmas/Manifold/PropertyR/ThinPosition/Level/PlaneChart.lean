import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.LevelBand
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Coordinate charts of smooth functions on plane domains

A smooth function of the plane with a nonzero derivative along the first axis is, in a chart which
keeps the two sides of the horizontal line, a strictly increasing function of the real part. So a
function on a plane domain which is smooth and regular at an inner point, or read in a strip chart
at a point of the frontier and regular along it, is a coordinate there.

## Main results

* `Canon.exists_planeCoordinateChart`: the chart.
* `Canon.isLevelCoordinateAt_of_fderiv_ne_zero`: inner regular points.
* `Canon.isLevelCoordinateAt_of_stripChart`: regular points on the frontier.
* `Canon.isRegularLevel_of_levelCoordinate`: a level of such points is regular.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped ContDiff

namespace Canon

/-- The plane squeezed into a small open square. -/
private def squareSqueeze (ε : ℝ) (w : ℂ) : ℂ := ⟨ε * Real.arctan w.re, ε * Real.arctan w.im⟩

private theorem isOpenEmbedding_squareSqueeze {ε : ℝ} (hε : 0 < ε) :
    IsOpenEmbedding (squareSqueeze ε) := by
  have h : IsOpenEmbedding fun x : ℝ => ε * Real.arctan x :=
    (Homeomorph.mulLeft₀ ε hε.ne').isOpenEmbedding.comp
      (Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl)
  exact Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding.comp
    ((h.prodMap h).comp Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding)

/-- A function with a nonzero derivative along the first axis is, in a chart of the plane that keeps
the sides of the horizontal line, a strictly increasing function of the real part. -/
theorem exists_planeCoordinateChart {g : ℂ → ℝ} {z : ℂ} (hg : ContDiffAt ℝ ∞ g z)
    (h1 : fderiv ℝ g z 1 ≠ 0) {W : Set ℂ} (hW : W ∈ 𝓝 z) :
    ∃ (ψ : ℂ → ℂ) (φ : ℝ → ℝ), IsOpenEmbedding ψ ∧ ψ 0 = z ∧ range ψ ⊆ W ∧
      (∀ w, z.im ≤ (ψ w).im ↔ 0 ≤ w.im) ∧ StrictMono φ ∧ φ 0 = g z ∧
        ∀ w, g (ψ w) = φ w.re := by
  set Ψ : ℂ → ℂ := fun w => ⟨g w - g z, w.im - z.im⟩
  have hΨ : ∀ w, Ψ w = ((g w - g z : ℝ) : ℂ) + ((w.im - z.im : ℝ) : ℂ) * Complex.I := fun w =>
    Complex.ext (by simp [Ψ]) (by simp [Ψ])
  set B : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (fderiv ℝ g z) +
    (ContinuousLinearMap.smulRight Complex.imCLM Complex.I)
  have hB : Injective B := (injective_iff_map_eq_zero _).2 fun v hv => by
    have hre : fderiv ℝ g z v = 0 := by simpa [B] using congrArg Complex.re hv
    have him : v.im = 0 := by simpa [B] using congrArg Complex.im hv
    rw [show v = v.re • (1 : ℂ) from Complex.ext (by simp) (by simp [him]), map_smul,
      smul_eq_mul, mul_eq_zero, or_iff_left h1] at hre
    exact Complex.ext hre him
  let A : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (B : ℂ →ₗ[ℝ] ℂ)
    ⟨hB, LinearMap.injective_iff_surjective.1 hB⟩).toContinuousLinearEquiv
  have hΨs : ContDiffAt ℝ ∞ Ψ z := by
    rw [funext hΨ]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (hg.sub contDiffAt_const)).add
      ((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.sub contDiff_const)).contDiffAt.mul
        contDiffAt_const)
  have hd : HasFDerivAt Ψ (A : ℂ →L[ℝ] ℂ) z := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp z
      ((hg.differentiableAt (by simp)).hasFDerivAt.sub_const (g z))).add
      ((Complex.imCLM.hasFDerivAt (x := z)).sub_const z.im |>.smul_const Complex.I)
    refine (h.congr_of_eventuallyEq (.of_forall fun w => ?_)).congr_fderiv ?_
    · rw [hΨ]
      simp [Complex.real_smul]
    · exact ContinuousLinearMap.ext fun _ => rfl
  set e := hΨs.toOpenPartialHomeomorph Ψ hd (by simp)
  have he : ∀ w, e w = Ψ w := fun _ => rfl
  have hzs : z ∈ e.source := hΨs.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hz0 : Ψ z = 0 := Complex.ext (by simp [Ψ]) (by simp [Ψ])
  have hmem : e.symm ⁻¹' W ∩ e.target ∈ 𝓝 (0 : ℂ) := by
    refine inter_mem ?_ (e.open_target.mem_nhds (hz0 ▸ he z ▸ e.map_source hzs))
    refine (e.continuousAt_symm (hz0 ▸ he z ▸ e.map_source hzs)).preimage_mem_nhds ?_
    rwa [← hz0, ← he, e.left_inv hzs]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hmem
  set ε : ℝ := δ / 4 with hε
  have hε0 : 0 < ε := by positivity
  have hsq : ∀ w, squareSqueeze ε w ∈ e.symm ⁻¹' W ∩ e.target := fun w => by
    refine hball (mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_))
    have hb : ∀ x : ℝ, |ε * Real.arctan x| < δ / 2 := fun x => by
      rw [abs_mul, abs_of_pos hε0, hε]
      have := (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan x,
        Real.arctan_lt_pi_div_two x⟩).trans_le (show Real.pi / 2 ≤ 2 by linarith [Real.pi_le_four])
      nlinarith
    have := hb w.re
    have := hb w.im
    show |ε * Real.arctan w.re| + |ε * Real.arctan w.im| < δ
    linarith
  have hψ : ∀ w, Ψ (e.symm (squareSqueeze ε w)) = squareSqueeze ε w := fun w => by
    rw [← he, e.right_inv (hsq w).2]
  refine ⟨fun w => e.symm (squareSqueeze ε w), fun x => g z + ε * Real.arctan x, ?_, ?_,
    range_subset_iff.2 fun w => (hsq w).1, fun w => ?_,
    (Real.arctan_strictMono.const_mul hε0).const_add _, by simp, fun w => ?_⟩
  · refine .of_continuous_injective_isOpenMap
      (e.continuousOn_symm.comp_continuous (isOpenEmbedding_squareSqueeze hε0).continuous
        fun w => (hsq w).2)
      (fun a b h => (isOpenEmbedding_squareSqueeze hε0).injective
        (e.symm.injOn (hsq a).2 (hsq b).2 h)) fun V hV => ?_
    rw [← image_image]
    exact e.symm.isOpen_image_of_subset_source
      ((isOpenEmbedding_squareSqueeze hε0).isOpenMap V hV) (image_subset_iff.2 fun w _ => (hsq w).2)
  · show e.symm (squareSqueeze ε 0) = z
    rw [show squareSqueeze ε 0 = 0 from Complex.ext (by simp [squareSqueeze])
      (by simp [squareSqueeze]), ← hz0, ← he, e.left_inv hzs]
  · show z.im ≤ (e.symm (squareSqueeze ε w)).im ↔ _
    rw [← sub_nonneg, show (e.symm (squareSqueeze ε w)).im - z.im = ε * Real.arctan w.im from
      congrArg Complex.im (hψ w), mul_nonneg_iff_of_pos_left hε0, Real.arctan_nonneg]
  · have h : g (e.symm (squareSqueeze ε w)) - g z = ε * Real.arctan w.re :=
      congrArg Complex.re (hψ w)
    show g _ = _
    linarith

variable {Ω : Set ℂ} {G : ℂ → ℝ}

/-- A regular point of a smooth function inside the domain. -/
theorem isLevelCoordinateAt_of_fderiv_ne_zero {z : ℂ} (hz : z ∈ interior Ω)
    (hG : ContDiffAt ℝ ∞ G z) (h : fderiv ℝ G z ≠ 0) : IsLevelCoordinateAt Ω G z := by
  obtain ⟨v, hv⟩ : ∃ v : ℂ, fderiv ℝ G z v ≠ 0 := by
    by_contra! h'
    exact h (ContinuousLinearMap.ext fun v => by simpa using h' v)
  have hv0 : v ≠ 0 := fun h => hv (by rw [h, map_zero])
  set M : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ v hv0).trans (Homeomorph.addLeft z)
  have hM : HasFDerivAt (fun w => z + v * w) (ContinuousLinearMap.mul ℝ ℂ v) 0 :=
    ((ContinuousLinearMap.mul ℝ ℂ v).hasFDerivAt).const_add z
  have hd : HasFDerivAt G (fderiv ℝ G z) (z + v * 0) := by
    simpa using (hG.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨ψ, φ, hψ, hψ0, hψW, -, hφ, -, hval⟩ :=
    exists_planeCoordinateChart (g := fun w => G (z + v * w)) (z := 0)
      (ContDiffAt.comp (g := G) (f := fun w => z + v * w) (0 : ℂ) (by simpa using hG)
        (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt)
      (by
        have hgM : HasFDerivAt (fun w => G (z + v * w))
            ((fderiv ℝ G z).comp (ContinuousLinearMap.mul ℝ ℂ v)) 0 :=
          HasFDerivAt.comp (g := G) (0 : ℂ) hd hM
        rw [hgM.fderiv]
        simpa using hv)
      (M.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_interior (s := Ω)).mem_nhds (by simpa [M] using hz)))
  exact ⟨M ∘ ψ, φ, M.isOpenEmbedding.comp hψ, by simp [M, hψ0], hφ,
    .inl fun w => interior_subset (hψW (mem_range_self w)), fun w _ => hval w⟩

/-- A point of the frontier in a strip chart of the domain, where the function read in the chart is
smooth and regular along the frontier. -/
theorem isLevelCoordinateAt_of_stripChart {χ : ℂ → ℂ} {g : ℂ → ℝ} {J : Set ℂ} (hJ : IsOpen J)
    (hc : ContinuousOn χ J) (hi : InjOn χ J) (hΩ : ∀ w ∈ J, χ w ∈ Ω ↔ 0 ≤ w.im)
    (hG : ∀ w ∈ J, 0 ≤ w.im → G (χ w) = g w) {θ : ℝ} (hθ : (θ : ℂ) ∈ J)
    (hg : ContDiffAt ℝ ∞ g θ) (h : fderiv ℝ g θ 1 ≠ 0) : IsLevelCoordinateAt Ω G (χ θ) := by
  obtain ⟨ψ, φ, hψ, hψ0, hψJ, hψim, hφ, -, hval⟩ :=
    exists_planeCoordinateChart hg h (hJ.mem_nhds hθ)
  have hm : ∀ w, ψ w ∈ J := fun w => hψJ (mem_range_self w)
  have him : ∀ w, 0 ≤ (ψ w).im ↔ 0 ≤ w.im := fun w => by simpa using hψim w
  refine ⟨χ ∘ ψ, φ, .of_continuous_injective_isOpenMap (hc.comp_continuous hψ.continuous hm)
    (fun a b e => hψ.injective (hi (hm a) (hm b) e)) fun V hV => ?_, by simp [hψ0], hφ,
    .inr fun w => (hΩ _ (hm w)).trans (him w), fun w hw => ?_⟩
  · rw [image_comp]
    exact isOpen_image_of_continuousOn_injOn (hψ.isOpenMap V hV)
      (hc.mono ((image_subset_range _ _).trans hψJ)) (hi.mono ((image_subset_range _ _).trans hψJ))
  · exact (hG _ (hm w) ((hΩ _ (hm w)).1 hw)).trans (hval w)

/-- Where the function is a coordinate at all its zeros, zero is a regular level. -/
theorem isRegularLevel_of_levelCoordinate (hΩ : IsCompact Ω) (hG : ContinuousOn G Ω)
    (h : ∀ z ∈ Ω, G z = 0 → IsLevelCoordinateAt Ω G z) : IsRegularLevel Ω G := by
  have key : ∀ z ∈ Ω, G z = 0 → ∃ (ψ : ℂ → ℂ) (φ : ℝ → ℝ), IsOpenEmbedding ψ ∧ ψ 0 = z ∧
      StrictMono φ ∧ φ 0 = 0 ∧ ((∀ w, ψ w ∈ Ω) ∨ ∀ w, ψ w ∈ Ω ↔ 0 ≤ w.im) ∧
        ∀ w, ψ w ∈ Ω → G (ψ w) = φ w.re := fun z hz hz0 => by
    obtain ⟨ψ, φ, hψ, h0, hφ, hcase, hval⟩ := h z hz hz0
    refine ⟨ψ, φ, hψ, h0, hφ, ?_, hcase, hval⟩
    simpa [h0, hz0] using (hval 0 (h0.symm ▸ hz)).symm
  refine ⟨hΩ, hG, fun z hz hz0 => ?_, fun z hz hz0 => ?_⟩
  · obtain ⟨ψ, φ, hψ, h0, hφ, hφ0, hcase, hval⟩ := key z (interior_subset hz) hz0
    have hi : ∀ w, ψ w ∈ Ω := hcase.resolve_right fun hb => by
      have := (mem_interior_iff_of_chart hψ hb 0).1 (h0.symm ▸ hz)
      simp at this
    refine ⟨ψ, hψ, h0, range_subset_iff.2 hi, fun w => ?_⟩
    rw [hval w (hi w)]
    exact hφ.injective.eq_iff' hφ0
  · obtain ⟨ψ, φ, hψ, h0, hφ, hφ0, hcase, hval⟩ := key z (hΩ.isClosed.frontier_subset hz) hz0
    have hb : ∀ w, ψ w ∈ Ω ↔ 0 ≤ w.im := hcase.resolve_left fun hi =>
      hz.2 (interior_maximal (range_subset_iff.2 hi) hψ.isOpen_range ⟨0, h0⟩)
    refine ⟨ψ, hψ, h0, hb, fun w hw => ?_, fun w hw => ?_, fun s t hst => ?_⟩
    · rw [hval w ((hb w).2 hw)]
      exact hφ.injective.eq_iff' hφ0
    · rw [hval w ((hb w).2 hw)]
      conv_lhs => rw [← hφ0]
      exact hφ.lt_iff_lt
    · show G (ψ s) < G (ψ t)
      rw [hval _ ((hb _).2 (by simp)), hval _ ((hb _).2 (by simp)), Complex.ofReal_re,
        Complex.ofReal_re]
      exact hφ hst

end Canon

end
