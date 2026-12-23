/-
Smooth discs in a regular level, with polar coordinates.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.LevelGraph
import Canon.Lemmas.Port.Analysis.InverseFunctionChart
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Discs in a level

A regular level of a height has, round each of its points, a smooth disc with a smooth inverse
defined near the disc in the manifold. Such a disc can be turned so that a given germ of a regular
curve of the level is a radius at unit speed.

## Main definitions

* `Manifold3.SeifertIsotopy.IsLevelDisc`

## Main results

* `Manifold3.SeifertIsotopy.exists_levelDisc`
* `Manifold3.SeifertIsotopy.exists_radial_levelDisc`
* `Manifold3.SeifertIsotopy.exists_mem_Ioo_forall_deriv_ne_zero`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

/-- A smooth function of one variable takes some value of each interval only where its derivative
does not vanish. -/
theorem exists_mem_Ioo_forall_deriv_ne_zero {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Ioo a b, ∀ u ∈ U, f u = r → deriv f u ≠ 0 := by
  have h0 : MeasureTheory.volume (f '' {u ∈ U | deriv f u = 0}) = 0 := by
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume
      (f' := fun u => fderiv ℝ f u) (fun u hu =>
        ((hf.contDiffAt (hU.mem_nhds hu.1)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      fun u hu => ?_
    rw [show fderiv ℝ f u = 0 from ContinuousLinearMap.ext_ring (by simpa using hu.2)]
    simp
  by_contra! hne
  have hsub : Ioo a b ⊆ f '' {u ∈ U | deriv f u = 0} := fun r hr => by
    obtain ⟨u, hu, hur, hd⟩ := hne r hr
    exact ⟨u, ⟨hu, hd⟩, hur⟩
  have := MeasureTheory.measure_mono_null hsub h0
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ} {T R : ℝ} {q : ℂ → M} {Q : M → ℂ} {O : Set M}

/-- A smooth disc of radius `R` in the level `T`, and a smooth inverse of it on an open set of the
manifold which meets the level in the disc only. -/
structure IsLevelDisc (h : M → ℝ) (T : ℝ) (q : ℂ → M) (Q : M → ℂ) (O : Set M) (R : ℝ) : Prop where
  pos : 0 < R
  isOpen : IsOpen O
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ q (ball 0 R)
  smooth_inv : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ Q O
  mem : ∀ z ∈ ball (0 : ℂ) R, h (q z) = T ∧ q z ∈ O
  left_inv : ∀ z ∈ ball (0 : ℂ) R, Q (q z) = z
  right_inv : ∀ y ∈ O, h y = T → Q y ∈ ball (0 : ℂ) R ∧ q (Q y) = y

namespace IsLevelDisc

variable (hq : IsLevelDisc h T q Q O R)
include hq

theorem injOn : InjOn q (ball 0 R) := fun z hz w hw he => by
  rw [← hq.left_inv z hz, he, hq.left_inv w hw]

theorem continuousOn : ContinuousOn q (ball 0 R) :=
  hq.smooth.continuousOn

theorem mem_image_iff {ρ : ℝ} (hρ : ρ ≤ R) {y : M} :
    y ∈ q '' ball 0 ρ ↔ h y = T ∧ y ∈ O ∧ ‖Q y‖ < ρ := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' := ball_subset_ball hρ hz
    exact ⟨(hq.mem z hz').1, (hq.mem z hz').2, by rwa [hq.left_inv z hz', ← mem_ball_zero_iff]⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Q y, mem_ball_zero_iff.2 h3, (hq.right_inv y h2 h1).2⟩

theorem isCompact_image {ρ : ℝ} (hρ : ρ < R) : IsCompact (q '' closedBall 0 ρ) :=
  (isCompact_closedBall 0 ρ).image_of_continuousOn
    (hq.continuousOn.mono (closedBall_subset_ball hρ))

/-- A smaller disc. -/
theorem shrink {R' : ℝ} (hR : 0 < R') (hle : R' ≤ R) :
    IsLevelDisc h T q Q (O ∩ Q ⁻¹' ball 0 R') R' where
  pos := hR
  isOpen := hq.smooth_inv.continuousOn.isOpen_inter_preimage hq.isOpen isOpen_ball
  smooth := hq.smooth.mono (ball_subset_ball hle)
  smooth_inv := hq.smooth_inv.mono inter_subset_left
  mem z hz := ⟨(hq.mem z (ball_subset_ball hle hz)).1, (hq.mem z (ball_subset_ball hle hz)).2, by
    rw [mem_preimage, hq.left_inv z (ball_subset_ball hle hz)]
    exact hz⟩
  left_inv z hz := hq.left_inv z (ball_subset_ball hle hz)
  right_inv y hy hyT := ⟨hy.2, (hq.right_inv y hy.1 hyT).2⟩

/-- A regular curve of the plane gives one of the level. -/
theorem curveVelocity_comp_ne_zero {z : ℝ → ℂ} {u : ℝ} (hz : DifferentiableAt ℝ z u)
    (hz' : deriv z u ≠ 0) (hu : z u ∈ ball 0 R) : curveVelocity (fun r => q (z r)) u ≠ 0 := by
  intro h0
  refine hz' ?_
  have hqd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) q (z u) :=
    ((hq.smooth.contMDiffAt (isOpen_ball.mem_nhds hu)).mdifferentiableAt (by simp))
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun r => q (z r)) u :=
    hqd.comp u hz.mdifferentiableAt
  have hQd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) Q (q (z u)) :=
    ((hq.smooth_inv.contMDiffAt (hq.isOpen.mem_nhds (hq.mem _ hu).2)).mdifferentiableAt (by simp))
  have hev : Q ∘ (fun r => q (z r)) =ᶠ[𝓝 u] z := by
    filter_upwards [hz.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hu)] with r hr
    exact hq.left_inv _ hr
  have h1 := mfderiv_comp u hQd hcd
  have h2 : deriv z u = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (Q ∘ fun r => q (z r)) u 1 := by
    rw [← hev.deriv_eq, mfderiv_eq_fderiv, ← fderiv_apply_one_eq_deriv]
    rfl
  rw [h2, h1]
  show mfderiv (𝓡 3) 𝓘(ℝ, ℂ) Q (q (z u)) (curveVelocity (fun r => q (z r)) u) = _
  rw [h0]
  exact map_zero _

end IsLevelDisc

variable [IsManifold (𝓡 3) ∞ M]

/-- **A regular level has a smooth disc** round each point; its inverse sees the velocities of
curves of the level. -/
theorem exists_levelDisc (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {x : M} (hx : h x = T)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) :
    ∃ (q : ℂ → M) (Q : M → ℂ) (O : Set M) (R : ℝ), IsLevelDisc h T q Q O R ∧ q 0 = x ∧
      ∀ W : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W → W 0 = x → deriv (h ∘ W) 0 = 0 →
        curveVelocity W 0 ≠ 0 → deriv (Q ∘ W) 0 ≠ 0 := by
  obtain ⟨Pl, -, -, -, -, hPl⟩ := exists_levelChart hh ⟨x, hx⟩ hreg
  set φ := extChartAt (𝓡 3) x
  set z₀ := φ x
  set F : EuclideanSpace ℝ (Fin 3) → ℝ := h ∘ φ.symm
  set dF : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x
  have hz₀ : z₀ ∈ φ.target := mem_extChartAt_target x
  have hFs : ContDiffOn ℝ ∞ F φ.target :=
    contMDiffOn_iff_contDiffOn.1 (hh.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
  have hdF : fderiv ℝ F z₀ = dF := by
    have h4 := ((hh.mdifferentiable (by simp)) x).hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      ModelWithCorners.range_eq_univ] at h4
    have h5 : HasFDerivWithinAt F dF univ z₀ := h4
    exact (hasFDerivWithinAt_univ.1 h5).fderiv
  have hFd : HasFDerivAt F dF z₀ :=
    hdF ▸ ((hFs.contDiffAt ((isOpen_extChartAt_target x).mem_nhds hz₀)).differentiableAt
      (by simp)).hasFDerivAt
  set f : EuclideanSpace ℝ (Fin 3) → ℂ × ℝ := fun v => (Pl (v - z₀), F v - T)
  have hfs : ContDiffOn ℝ ∞ f φ.target :=
    ((Pl.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn).prodMk
      (hFs.sub contDiffOn_const)
  have hfd : HasFDerivAt f (Pl.prod dF) z₀ := by
    refine HasFDerivAt.prodMk ?_ (hFd.sub_const T)
    exact Pl.hasFDerivAt.comp z₀ ((hasFDerivAt_id z₀).sub_const z₀)
  have hbij : Bijective (fderiv ℝ f z₀) := by
    rw [hfd.fderiv]
    have hinj : Injective (Pl.prod dF).toLinearMap := (injective_iff_map_eq_zero _).2 fun u hu =>
      hPl u (congrArg Prod.snd hu) (congrArg Prod.fst hu)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj⟩
  obtain ⟨ψ, hψz, hψN, hψ, -, hψs⟩ :=
    Port.exists_smoothChart (isOpen_extChartAt_target x) hfs hz₀ hbij
  have hf₀ : f z₀ = (0, 0) := by simp [f, F, z₀, φ.left_inv (mem_extChartAt_source x), hx]
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.1
    (ψ.open_target.preimage (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))) 0
    (show ((0 : ℂ), (0 : ℝ)) ∈ ψ.target by rw [← hf₀, ← hψ hψz]; exact ψ.map_source hψz)
  have htgt : ∀ z ∈ ball (0 : ℂ) R, (z, (0 : ℝ)) ∈ ψ.target := fun z hz => hRsub hz
  have hval : ∀ z ∈ ball (0 : ℂ) R, f (ψ.symm (z, 0)) = (z, 0) := fun z hz => by
    rw [← hψ (ψ.map_target (htgt z hz)), ψ.right_inv (htgt z hz)]
  set Q : M → ℂ := fun y => Pl (φ y - z₀)
  have hQs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ Q φ.source :=
    (Pl.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt.mono (by rw [extChartAt_source]))
  set O : Set M := (φ.source ∩ φ ⁻¹' ψ.source) ∩ Q ⁻¹' ball 0 R
  have hO₁ : IsOpen (φ.source ∩ φ ⁻¹' ψ.source) :=
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) ψ.open_source
  refine ⟨fun z => φ.symm (ψ.symm (z, 0)), Q, O, R, ⟨hR,
    (hQs.continuousOn.mono inter_subset_left).isOpen_inter_preimage hO₁ isOpen_ball, ?_,
    hQs.mono (fun y hy => hy.1.1), fun z hz => ?_, fun z hz => ?_, fun y hy hyT => ?_⟩, ?_, ?_⟩
  · exact (contMDiffOn_extChartAt_symm x).comp
      ((hψs.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun z hz => hRsub hz).contMDiffOn)
      fun z hz => hψN (ψ.map_target (htgt z hz))
  · have hv := hψN (ψ.map_target (htgt z hz))
    have h1 := hval z hz
    simp only [f, Prod.mk.injEq] at h1
    refine ⟨by have := h1.2; simp only [F, comp_apply] at this; linarith,
      ⟨φ.map_target hv, ?_⟩, ?_⟩
    · rw [mem_preimage, φ.right_inv hv]
      exact ψ.map_target (htgt z hz)
    · show Pl (φ (φ.symm (ψ.symm (z, 0))) - z₀) ∈ ball 0 R
      rw [φ.right_inv hv, h1.1]
      exact hz
  · have h1 := hval z hz
    simp only [f, Prod.mk.injEq] at h1
    show Pl (φ (φ.symm (ψ.symm (z, 0))) - z₀) = z
    rw [φ.right_inv (hψN (ψ.map_target (htgt z hz))), h1.1]
  · refine ⟨hy.2, ?_⟩
    have h1 : ψ (φ y) = (Q y, 0) := by
      rw [hψ hy.1.2]
      simp [f, F, Q, φ.left_inv hy.1.1, hyT]
    show φ.symm (ψ.symm (Q y, 0)) = y
    rw [← h1, ψ.left_inv hy.1.2, φ.left_inv hy.1.1]
  · show φ.symm (ψ.symm (0, 0)) = x
    rw [← hf₀, ← hψ hψz, ψ.left_inv hψz, φ.left_inv (mem_extChartAt_source x)]
  · intro W hW hW0 hhW hvel hQW
    have h2 := ((hW.mdifferentiable (by simp)) 0).hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, ModelWithCorners.range_eq_univ, id_eq, comp_id, hW0] at h2
    set D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) W 0
    have h3 : HasFDerivWithinAt (fun r => φ (W r)) D univ 0 := h2
    have h4 : HasDerivAt (fun r => φ (W r)) (D 1) 0 := (hasFDerivWithinAt_univ.1 h3).hasDerivAt
    have hQd : HasDerivAt (Q ∘ W) (Pl (D 1)) 0 :=
      Pl.hasFDerivAt.comp_hasDerivAt 0 (h4.sub_const z₀)
    have hhd : HasDerivAt (h ∘ W) (dF (D 1)) 0 := by
      refine (hFd.comp_hasDerivAt_of_eq 0 h4 (by rw [hW0])).congr_of_eventuallyEq ?_
      filter_upwards [hW.continuous.continuousAt.preimage_mem_nhds
        (show φ.source ∈ 𝓝 (W 0) by
          rw [hW0]
          exact extChartAt_source_mem_nhds x)] with r hr
      simp [F, φ.left_inv hr]
    rw [hhd.deriv] at hhW
    rw [hQd.deriv] at hQW
    exact hvel (hPl _ hhW hQW)

/-- **A disc in which a given germ of a curve of the level is a radius.** -/
theorem exists_radial_levelDisc (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {W : ℝ → M}
    (hW : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ W) {ε : ℝ} (hε : 0 < ε) (hlev : ∀ u ∈ Icc 0 ε, h (W u) = T)
    (hvel : curveVelocity W 0 ≠ 0) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (W 0) ≠ 0) :
    ∃ (q : ℂ → M) (Q : M → ℂ) (O : Set M) (R η : ℝ), IsLevelDisc h T q Q O R ∧ q 0 = W 0 ∧
      0 < η ∧ η < R ∧ ∀ u ∈ Icc 0 η, q (u : ℂ) = W u := by
  obtain ⟨q, Q, O, R, hq, hq0, hQv⟩ :=
    exists_levelDisc hh (hlev 0 (left_mem_Icc.2 hε.le)) hreg
  have hd0 : deriv (h ∘ W) 0 = 0 := by
    have hd := ((hh.comp hW).contDiff.differentiable (by simp) 0).hasDerivAt
    exact (uniqueDiffOn_Icc hε 0 (left_mem_Icc.2 hε.le)).eq_deriv _ hd.hasDerivWithinAt
      ((hasDerivWithinAt_const 0 (Icc 0 ε) T).congr hlev (hlev 0 (left_mem_Icc.2 hε.le)))
  set v : ℂ := deriv (Q ∘ W) 0
  have hv : v ≠ 0 := hQv W hW rfl hd0 hvel
  have hW0 : W 0 ∈ O := hq0 ▸ (hq.mem 0 (mem_ball_self hq.pos)).2
  have hQW0 : Q (W 0) = 0 := by rw [← hq0, hq.left_inv 0 (mem_ball_self hq.pos)]
  set N₀ : Set ℝ := W ⁻¹' O
  have hN₀ : IsOpen N₀ := hq.isOpen.preimage hW.continuous
  have hβs : ContDiffOn ℝ ∞ (Q ∘ W) N₀ :=
    contMDiffOn_iff_contDiffOn.1 (hq.smooth_inv.comp hW.contMDiffOn fun r hr => hr)
  set Φ : ℂ → ℂ := fun z => (Q ∘ W) z.re + z.im • (Complex.I * v)
  set N : Set ℂ := Complex.re ⁻¹' N₀
  have hΦs : ContDiffOn ℝ ∞ Φ N :=
    (hβs.comp Complex.reCLM.contDiff.contDiffOn fun z hz => hz).add
      (Complex.imCLM.contDiff.smul contDiff_const).contDiffOn
  have hΦd : HasFDerivAt Φ ((ContinuousLinearMap.smulRight Complex.reCLM v) +
      ContinuousLinearMap.smulRight Complex.imCLM (Complex.I * v)) 0 := by
    refine HasFDerivAt.add ?_ ((ContinuousLinearMap.smulRight Complex.imCLM
      (Complex.I * v)).hasFDerivAt)
    have hb : HasDerivAt (Q ∘ W) v (Complex.reCLM 0) := by
      rw [show Complex.reCLM 0 = 0 from map_zero _]
      exact ((hβs.contDiffAt (hN₀.mem_nhds hW0)).differentiableAt (by simp)).hasDerivAt
    exact hb.hasFDerivAt.comp 0 Complex.reCLM.hasFDerivAt
  have hlin : ∀ z : ℂ, ((ContinuousLinearMap.smulRight Complex.reCLM v) +
      ContinuousLinearMap.smulRight Complex.imCLM (Complex.I * v)) z = z * v := fun z => by
    show z.re • v + z.im • (Complex.I * v) = z * v
    rw [Complex.real_smul, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im z]
    ring
  have hbij : Bijective (fderiv ℝ Φ 0) := by
    rw [hΦd.fderiv]
    refine ⟨fun z w he => ?_, fun z => ⟨z / v, by rw [hlin, div_mul_cancel₀ z hv]⟩⟩
    rw [hlin, hlin] at he
    exact mul_right_cancel₀ hv he
  obtain ⟨ψ, hψ0, hψN, hψ, hψs, hψs'⟩ := Port.exists_smoothChart
    (hN₀.preimage Complex.continuous_re) hΦs (show (0 : ℂ) ∈ N by simpa [N, N₀] using hW0) hbij
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hQW0]
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1
    (ψ.continuousOn.isOpen_inter_preimage ψ.open_source (isOpen_ball (x := (0 : ℂ)) (ε := R))) 0
    ⟨hψ0, by rw [mem_preimage, hψ hψ0, hΦ0]; exact mem_ball_self hq.pos⟩
  have himg : IsOpen (ψ '' ball 0 r) :=
    ψ.isOpen_image_of_subset_source isOpen_ball fun z hz => (hrsub hz).1
  refine ⟨q ∘ ψ, ψ.symm ∘ Q, O ∩ Q ⁻¹' (ψ '' ball 0 r), r, min ε (r / 2), ⟨hr,
    hq.smooth_inv.continuousOn.isOpen_inter_preimage hq.isOpen himg,
    hq.smooth.comp ((hψs.mono fun z hz => (hrsub hz).1).contMDiffOn) fun z hz => (hrsub hz).2,
    ?_, fun z hz => ⟨(hq.mem _ (hrsub hz).2).1, (hq.mem _ (hrsub hz).2).2, ?_⟩, fun z hz => ?_,
    fun y hy hyT => ?_⟩, by simp [hψ hψ0, hΦ0, hq0], lt_min hε (half_pos hr),
    (min_le_right _ _).trans_lt (half_lt_self hr), fun u hu => ?_⟩
  · refine hψs'.contMDiffOn.comp (hq.smooth_inv.mono inter_subset_left) fun y hy => ?_
    obtain ⟨z, hz, he⟩ := hy.2
    rw [mem_preimage, ← he]
    exact ψ.map_source (hrsub hz).1
  · rw [mem_preimage, comp_apply, hq.left_inv _ (hrsub hz).2]
    exact mem_image_of_mem ψ hz
  · simp only [comp_apply]
    rw [hq.left_inv _ (hrsub hz).2, ψ.left_inv (hrsub hz).1]
  · obtain ⟨z, hz, he⟩ := hy.2
    simp only [comp_apply]
    rw [← he, ψ.left_inv (hrsub hz).1, he]
    exact ⟨hz, (hq.right_inv y hy.1 hyT).2⟩
  · have hu' : (u : ℂ) ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
      linarith [hu.2, min_le_right ε (r / 2)]
    have hWu : W u ∈ O := by simpa [N, N₀] using hψN (hrsub hu').1
    simp only [comp_apply]
    rw [hψ (hrsub hu').1]
    simp only [Φ, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero, comp_apply]
    exact (hq.right_inv _ hWu (hlev u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩)).2

end Manifold3.SeifertIsotopy
