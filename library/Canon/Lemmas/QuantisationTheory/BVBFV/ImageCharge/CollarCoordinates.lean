/-
Collar coordinates of a manifold with boundary mapped onto one side of a seam.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PolarLeg
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashPair
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# One side of a seam in collar coordinates

A manifold with boundary whose boundary near a point goes to the seam, with injective differential
and inward derivative of a definite sign of the height, has near the point coordinates given by
the height and a chart of the seam: a smooth map on an open set of the model space takes them to a
chart of the manifold, half-space to half-space and hyperplane to hyperplane.

## Main results

* `QuantisationTheory.BVBFV.exists_collarCoordinates`: the coordinates.
-/

open Set Filter Function Module
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (SeamVector n) S]
  [IsManifold (𝓡 n) ∞ S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W]
  {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ : ℝ}

/-- **Collar coordinates on one side.** -/
theorem exists_collarCoordinates (hC : IsSeamCollar (k := n) seam V B p t δ) {f : W → M}
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) {j : S → W} (hj : ∀ s, f (j s) = seam s)
    {s₀ : S} (hb : (𝓡∂ (n + 1)).IsBoundaryPoint (j s₀))
    (hnear : ∀ᶠ y in 𝓝 (j s₀), (𝓡∂ (n + 1)).IsBoundaryPoint y → y ∈ range j)
    (hfd : Injective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (j s₀)))
    {c : ℝ} (hc : c = 1 ∨ c = -1)
    (hpos : 0 < c * mvfderiv (𝓡∂ (n + 1)) (t ∘ f) (j s₀) (EuclideanSpace.single 0 1)) :
    ∃ (O : Set (PointVector n)) (Φ : PointVector n → PointVector n), IsOpen O ∧
      seamInclusion (extChartAt (𝓡 n) s₀ s₀) ∈ O ∧ ContDiffOn ℝ ∞ Φ O ∧
      Φ (seamInclusion (extChartAt (𝓡 n) s₀ s₀)) = extChartAt (𝓡∂ (n + 1)) (j s₀) (j s₀) ∧
      Injective (fderiv ℝ Φ (seamInclusion (extChartAt (𝓡 n) s₀ s₀))) ∧
      ∀ z ∈ O, 0 ≤ z 0 → Φ z ∈ (extChartAt (𝓡∂ (n + 1)) (j s₀)).target ∧
        horizontal z ∈ (extChartAt (𝓡 n) s₀).target ∧ |z 0| < δ ∧
        0 ≤ Φ z 0 ∧ (Φ z 0 = 0 ↔ z 0 = 0) ∧
        f ((extChartAt (𝓡∂ (n + 1)) (j s₀)).symm (Φ z)) =
          B ((extChartAt (𝓡 n) s₀).symm (horizontal z), c * z 0) ∧
        (z 0 = 0 → (extChartAt (𝓡∂ (n + 1)) (j s₀)).symm (Φ z) =
          j ((extChartAt (𝓡 n) s₀).symm (horizontal z))) := by
  set I := 𝓡∂ (n + 1)
  set e := extChartAt I (j s₀)
  set e₀ := extChartAt (𝓡 n) s₀
  set u₀ := e (j s₀) with hu₀
  set N : PointVector n := EuclideanSpace.single 0 1
  have hrange : range I = {y : PointVector n | 0 ≤ y 0} :=
    range_modelWithCornersEuclideanHalfSpace (n + 1)
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hseam : ∀ s, p (seam s) = s ∧ t (seam s) = 0 := fun s => by
    rw [← hC.param_zero s]
    exact (hC.param_mem (s, 0) ⟨mem_univ _, by simp [hC.pos]⟩).2
  have hu₀0 : u₀ 0 = 0 :=
    (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source _)).1 hb
  -- the collar coordinates of a point of the chart
  set D : Set (PointVector n) := e.target ∩ e.symm ⁻¹'
    (f ⁻¹' (V ∩ p ⁻¹' e₀.source) ∩ {y | I.IsBoundaryPoint y → y ∈ range j})
  set Θ : PointVector n → PointVector n := fun u =>
    polarPoint (c * t (f (e.symm u))) (e₀ (p (f (e.symm u))))
  have hDn : D ∈ 𝓝[range I] u₀ := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin _) ?_
    have h1 : f ⁻¹' (V ∩ p ⁻¹' e₀.source) ∩ {y | I.IsBoundaryPoint y → y ∈ range j} ∈
        𝓝 (j s₀) := by
      refine inter_mem (hf.continuous.continuousAt.preimage_mem_nhds ?_) hnear
      rw [hj]
      refine (hC.contMDiffOn_retraction.continuousOn.isOpen_inter_preimage hC.isOpen
        (isOpen_extChartAt_source s₀)).mem_nhds ⟨hC.range_subset (mem_range_self s₀), ?_⟩
      show p (seam s₀) ∈ e₀.source
      rw [(hseam s₀).1]
      exact mem_extChartAt_source s₀
    have h2 := extChartAt_preimage_mem_nhdsWithin (I := I)
      (show _ ∈ 𝓝[univ] (j s₀) by rw [nhdsWithin_univ]; exact h1)
    rwa [preimage_univ, univ_inter] at h2
  have he : ∀ u ∈ D, ContMDiffWithinAt 𝓘(ℝ, PointVector n) I ∞ e.symm D u := fun u hu =>
    ((contMDiffOn_extChartAt_symm (j s₀)) u hu.1).mono inter_subset_left
  have hΘ : ContDiffOn ℝ ∞ Θ D := by
    have h1 : ContMDiffOn 𝓘(ℝ, PointVector n) 𝓘(ℝ) ∞ (fun u => t (f (e.symm u))) D := fun u hu =>
      (hC.contMDiff_height.comp hf).contMDiffAt.comp_contMDiffWithinAt u (he u hu)
    have h2 : ContMDiffOn 𝓘(ℝ, PointVector n) 𝓘(ℝ, SeamVector n) ∞
        (fun u => e₀ (p (f (e.symm u)))) D := fun u hu =>
      ((contMDiffAt_extChartAt' (by simpa [e₀, extChartAt_source] using hu.2.1.2)).comp _
        ((hC.contMDiffOn_retraction.contMDiffAt (hC.isOpen.mem_nhds hu.2.1.1)).comp _
          hf.contMDiffAt)).comp_contMDiffWithinAt u (he u hu)
    exact (((contDiffOn_const (c := c)).mul (contMDiffOn_iff_contDiffOn.1 h1)).smul
      (contDiffOn_const (c := normalVector))).add
      (seamInclusion.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 h2))
  obtain ⟨U, hU, huU, hUD⟩ := mem_nhdsWithin.1 hDn
  rw [hrange] at hUD
  obtain ⟨g, O₁, hO₁, huO₁, hg, hgeq⟩ :=
    SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
      (EuclideanSpace.proj (0 : Fin (n + 1)) : PointVector n →L[ℝ] ℝ) (e := N) (by simp [N])
      (a := 0) (f := Θ) (x := u₀) (hΘ.mono hUD) (hU.mem_nhds huU)
  set O₂ := O₁ ∩ U
  have hO₂ : IsOpen O₂ := hO₁.inter hU
  have hu₂ : u₀ ∈ O₂ := ⟨huO₁, huU⟩
  have hmem : ∀ u ∈ O₂, 0 ≤ u 0 → u ∈ D ∧ g u = Θ u := fun u hu h0 =>
    ⟨hUD ⟨hu.2, h0⟩, hgeq u hu.1 h0⟩
  set Γ : PointVector n → M := fun z => B (e₀.symm (horizontal z), c * z 0)
  have hΓ : ∀ u ∈ O₂, 0 ≤ u 0 → horizontal (g u) ∈ e₀.target ∧ |g u 0| < δ ∧
      Γ (g u) = f (e.symm u) := fun u hu h0 => by
    obtain ⟨hD, hgu⟩ := hmem u hu h0
    obtain ⟨ht, hB⟩ := hC.param_inverse _ hD.2.1.1
    rw [hgu]
    simp only [Γ, Θ, horizontal_polarPoint, polarPoint_zero, abs_mul]
    refine ⟨e₀.map_source hD.2.1.2, ?_, ?_⟩
    · rcases hc with rfl | rfl <;> simpa using ht
    · rw [← mul_assoc, hcc, one_mul, e₀.left_inv hD.2.1.2, hB]
  set z₀ := seamInclusion (e₀ s₀) with hz₀
  have hg₀ : g u₀ = z₀ := by
    rw [(hmem u₀ hu₂ hu₀0.ge).2]
    simp [Θ, hu₀, e, hj, hseam, polarPoint, hz₀]
  -- the differential
  have hgd : HasFDerivAt g (fderiv ℝ g u₀) u₀ :=
    ((hg.contDiffAt (hO₁.mem_nhds huO₁)).differentiableAt (by simp)).hasFDerivAt
  have hun : UniqueDiffWithinAt ℝ (range I) u₀ :=
    I.uniqueDiffOn u₀ (hrange ▸ hu₀0.ge)
  have hevO : ∀ᶠ u in 𝓝[range I] u₀, u ∈ O₂ ∧ 0 ≤ u 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO₂.mem_nhds hu₂), self_mem_nhdsWithin]
      with u hu hur
    rw [hrange] at hur
    exact ⟨hu, hur⟩
  have hgi : Injective (fderiv ℝ g u₀) := by
    set χ := extChartAt I (f (j s₀))
    have hΓz : Γ z₀ = f (j s₀) := by
      simp [Γ, hz₀, e₀, horizontal_seamInclusion, hC.param_zero, hj]
    have hΓd : DifferentiableAt ℝ (χ ∘ Γ) (g u₀) := by
      rw [hg₀]
      have hin : ContMDiffAt 𝓘(ℝ, PointVector n) ((𝓡 n).prod 𝓘(ℝ)) ∞
          (fun z : PointVector n => (e₀.symm (horizontal z), c * z 0)) z₀ :=
        (((contMDiffOn_extChartAt_symm s₀).contMDiffAt ((isOpen_extChartAt_target s₀).mem_nhds
          (by simp [hz₀, horizontal_seamInclusion, e₀]))).comp z₀
            horizontal.contDiff.contMDiff.contMDiffAt).prodMk
          (((contDiff_const (c := c)).mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff)
            |>.contMDiff.contMDiffAt)
      have hBat : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ)) I ∞ B (e₀.symm (horizontal z₀), c * z₀ 0) :=
        hC.contMDiffOn_param.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
          ⟨mem_univ _, by simp [hz₀, hC.pos]⟩)
      exact (((contMDiffAt_extChartAt' (hΓz ▸ mem_chart_source _ _)).comp z₀
        (hBat.comp z₀ hin)).contDiffAt.differentiableAt (by simp))
    have heq : χ ∘ f ∘ e.symm =ᶠ[𝓝[range I] u₀] (χ ∘ Γ) ∘ g :=
      hevO.mono fun u hu => congrArg χ (hΓ u hu.1 hu.2).2.2.symm
    have hd : mfderiv I I f (j s₀) = (fderiv ℝ (χ ∘ Γ) (g u₀)).comp (fderiv ℝ g u₀) := by
      rw [(hf.mdifferentiableAt (by simp)).mfderiv]
      show fderivWithin ℝ (χ ∘ f ∘ e.symm) (range I) u₀ = _
      rw [heq.fderivWithin_eq_of_mem (hrange ▸ hu₀0.ge)]
      exact (hΓd.hasFDerivAt.comp u₀ hgd).hasFDerivWithinAt.fderivWithin hun
    have h := hd ▸ hfd
    exact Injective.of_comp (f := fderiv ℝ (χ ∘ Γ) (g u₀)) h
  have hgN : 0 < fderiv ℝ g u₀ N 0 := by
    have h1 : HasFDerivAt (fun u => g u 0)
        ((EuclideanSpace.proj (0 : Fin (n + 1))).comp (fderiv ℝ g u₀)) u₀ :=
      (EuclideanSpace.proj (0 : Fin (n + 1)) : PointVector n →L[ℝ] ℝ).hasFDerivAt.comp u₀ hgd
    have h2 : (fun u => g u 0) =ᶠ[𝓝[range I] u₀] fun u => c * t (f (e.symm u)) :=
      hevO.mono fun u hu => by simp [(hmem u hu.1 hu.2).2, Θ]
    have h3 : HasFDerivWithinAt (fun u => t (f (e.symm u)))
        (mvfderiv I (t ∘ f) (j s₀) : PointVector n →L[ℝ] ℝ) (range I) u₀ := by
      have h := ((hC.contMDiff_height.comp hf).mdifferentiableAt (by simp)
        (x := j s₀)).hasMFDerivAt.2
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe] at h
      exact h
    have h4 := hun.eq (h1.hasFDerivWithinAt.congr_of_eventuallyEq h2.symm
      (h2.self_of_nhdsWithin (hrange ▸ hu₀0.ge)).symm) (h3.const_mul c)
    exact hpos.trans_eq (DFunLike.congr_fun h4 N).symm
  -- the inverse
  set A : PointVector n ≃L[ℝ] PointVector n :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ g u₀).toLinearMap hgi).toContinuousLinearEquiv
  have hA : HasFDerivAt g (A : PointVector n →L[ℝ] PointVector n) u₀ :=
    hgd.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  have hgat := hg.contDiffAt (hO₁.mem_nhds huO₁)
  set Ξ := hgat.toOpenPartialHomeomorph g hA (by simp)
  have hΞ : ⇑Ξ = g := hgat.toOpenPartialHomeomorph_coe hA (by simp)
  have huΞ : u₀ ∈ Ξ.source := hgat.mem_toOpenPartialHomeomorph_source hA (by simp)
  have hΞz : z₀ ∈ Ξ.target := hg₀ ▸ hΞ ▸ Ξ.map_source huΞ
  have hsymm₀ : Ξ.symm z₀ = u₀ := by rw [← hg₀, ← hΞ, Ξ.left_inv huΞ]
  have hinv : ContDiffAt ℝ ∞ Ξ.symm z₀ :=
    Ξ.contDiffAt_symm hΞz (by rw [hsymm₀, hΞ]; exact hA) (by rw [hsymm₀, hΞ]; exact hgat)

  -- where it is smooth
  have hgdc : ContinuousOn (fun u => fderiv ℝ g u N 0) O₂ :=
    (EuclideanSpace.proj (0 : Fin (n + 1)) : PointVector n →L[ℝ] ℝ).continuous.comp_continuousOn
      (((hg.continuousOn_fderiv_of_isOpen hO₁ (by simp)).mono inter_subset_left).clm_apply
        continuousOn_const)
  have hequiv : fderiv ℝ g ⁻¹' range ((↑) :
      (PointVector n ≃L[ℝ] PointVector n) → PointVector n →L[ℝ] PointVector n) ∈ 𝓝 u₀ :=
    ((hg.continuousOn_fderiv_of_isOpen hO₁ (by simp)).continuousAt
      (hO₁.mem_nhds huO₁)).preimage_mem_nhds
        (ContinuousLinearEquiv.isOpen.mem_nhds ⟨A, hA.fderiv.symm⟩)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    ((hgdc.isOpen_inter_preimage hO₂ isOpen_Ioi).mem_nhds ⟨hu₂, hgN⟩)
    (inter_mem (Ξ.open_source.mem_nhds huΞ) hequiv))
  set P : PointVector n → PointVector n := fun u => u - u 0 • N
  have hP : Continuous P := continuous_id.sub
    ((EuclideanSpace.proj (0 : Fin (n + 1))).continuous.smul continuous_const)
  set O₃ := Metric.ball u₀ ρ ∩ P ⁻¹' Metric.ball u₀ ρ
  have hO₃ : IsOpen O₃ := Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage hP)
  have hu₃ : u₀ ∈ O₃ := ⟨Metric.mem_ball_self hρ, by simp [P, hu₀0, hρ]⟩
  -- the sign of the height is kept
  have hsign : ∀ u ∈ O₃, (0 ≤ g u 0 ↔ 0 ≤ u 0) ∧ (g u 0 = 0 ↔ u 0 = 0) := fun u hu => by
    have hP0 : P u 0 = 0 := by simp [P, N]
    have hg0 : g (P u) 0 = 0 := by
      obtain ⟨hD, hgu⟩ := hmem (P u) (hball hu.2).1.1 hP0.ge
      rw [hgu]
      obtain ⟨s, hs⟩ := hD.2.2 ((Manifold.isBoundaryPoint_iff_extChartAt_apply_zero
        (e.map_target hD.1)).2 (by rw [e.right_inv hD.1]; exact hP0))
      simp [Θ, ← hs, hj, hseam]
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, P u + s • (u - P u) ∈ Metric.ball u₀ ρ := fun s hs =>
      (convex_ball u₀ ρ).add_smul_sub_mem hu.2 hu.1 hs
    obtain ⟨s, hs, hds⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => g (P u + s • (u - P u)) 0)
      (fun s => fderiv ℝ g (P u + s • (u - P u)) (u - P u) 0) zero_lt_one
      (fun s hs => (((EuclideanSpace.proj (0 : Fin (n + 1)) : PointVector n →L[ℝ] ℝ).continuous
        |>.comp_continuousOn hg.continuousOn).comp
          (by fun_prop) (fun s hs => (hball (hseg s hs)).1.1.1)) s hs)
      (fun s hs => by
        have hl : HasDerivAt (fun s : ℝ => P u + s • (u - P u)) (u - P u) s := by
          simpa using ((hasDerivAt_id s).smul_const (u - P u)).const_add (P u)
        exact ((EuclideanSpace.proj (0 : Fin (n + 1)) : PointVector n →L[ℝ] ℝ).hasFDerivAt
          |>.comp_hasDerivAt s ((((hg.contDiffAt (hO₁.mem_nhds
            (hball (hseg s (Ioo_subset_Icc_self hs))).1.1.1)).differentiableAt
              (by simp)).hasFDerivAt).comp_hasDerivAt s hl)))
    simp only [one_smul, zero_smul, add_zero, hg0, sub_zero, div_one,
      show u - P u = u 0 • N by simp [P], map_smul, PiLp.smul_apply, smul_eq_mul] at hds
    have hk := (hball (hseg s (Ioo_subset_Icc_self hs))).1.2
    simp only [show u - P u = u 0 • N by simp [P]] at hk
    rw [show P u + u 0 • N = u by simp [P]] at hds
    rw [← hds]
    exact ⟨mul_nonneg_iff_of_pos_right hk, mul_eq_zero_iff_right hk.ne'⟩
  set O := Ξ.target ∩ Ξ.symm ⁻¹' O₃
  have hO : IsOpen O := Ξ.isOpen_inter_preimage_symm hO₃
  have hΦ : ContDiffOn ℝ ∞ Ξ.symm O := fun z hz => by
    obtain ⟨A', hA'⟩ := (hball hz.2.1).2.2
    refine (Ξ.contDiffAt_symm hz.1 (f₀' := A') ?_ ?_).contDiffWithinAt
    · rw [hΞ, hA']
      exact ((hg.contDiffAt (hO₁.mem_nhds (hball hz.2.1).1.1.1)).differentiableAt
        (by simp)).hasFDerivAt
    · rw [hΞ]
      exact hg.contDiffAt (hO₁.mem_nhds (hball hz.2.1).1.1.1)
  have hz₀O : z₀ ∈ O := ⟨hΞz, by rw [mem_preimage, hsymm₀]; exact hu₃⟩
  refine ⟨O, Ξ.symm, hO, hz₀O, hΦ, hsymm₀, ?_, fun z hz hz0 => ?_⟩
  · have hgd' : HasFDerivAt g (fderiv ℝ g u₀) (Ξ.symm z₀) := hsymm₀.symm ▸ hgd
    have h := (hgd'.comp z₀ ((hΦ.contDiffAt (hO.mem_nhds hz₀O)).differentiableAt
      (by simp)).hasFDerivAt).unique ((hasFDerivAt_id z₀).congr_of_eventuallyEq
        (eventually_of_mem (hO.mem_nhds hz₀O) fun z hz => by
          rw [comp_apply, ← hΞ, Ξ.right_inv hz.1]; rfl))
    exact fun v w hvw => by
      simpa [hvw] using (DFunLike.congr_fun h v).symm.trans
        ((congrArg (fderiv ℝ g u₀) hvw).trans (DFunLike.congr_fun h w))
  · set u := Ξ.symm z
    have hgu : g u = z := by rw [← hΞ]; exact Ξ.right_inv hz.1
    obtain ⟨hs1, hs2⟩ := hsign u hz.2
    rw [hgu] at hs1 hs2
    have hu0 : 0 ≤ u 0 := hs1.1 hz0
    have hu2 := (hball hz.2.1).1.1
    obtain ⟨hh, hlt, hΓu⟩ := hΓ u hu2 hu0
    rw [hgu] at hh hlt hΓu
    refine ⟨(hmem u hu2 hu0).1.1, hh, hlt, hu0, hs2.symm, hΓu.symm, fun h0 => ?_⟩
    have hD := (hmem u hu2 hu0).1
    obtain ⟨s, hs⟩ := hD.2.2 ((Manifold.isBoundaryPoint_iff_extChartAt_apply_zero
      (e.map_target hD.1)).2 (by rw [e.right_inv hD.1]; exact hs2.1 h0))
    have h5 : seam s = seam (e₀.symm (horizontal z)) := by
      rw [← hj s, hs, ← hΓu, ← hC.param_zero (e₀.symm (horizontal z))]
      simp [Γ, h0]
    rw [← hs, show s = e₀.symm (horizontal z) by rw [← (hseam s).1, h5, (hseam _).1]]

end QuantisationTheory.BVBFV

end
