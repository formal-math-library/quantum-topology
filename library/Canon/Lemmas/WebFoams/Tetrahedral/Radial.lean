/-
Gauge transformations between radial connection forms on a punctured ball are constant.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Local.RadialGauge
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Radial gauges on a punctured ball

A connection form on a ball about the origin is radial if it vanishes on the radial vectors.  A
gauge transformation on the punctured ball between two radial forms is constant.

## Main results

* `WebFoams.Tetrahedral.exists_const_of_radial`: gauge transformations between radial forms.
* `WebFoams.Tetrahedral.exists_eq_mul_const`: two radial gauges of one form differ by a constant.
-/

open Set Metric Filter Topology
open FurtherProofs.PropertyP.Local
open scoped ContDiff Quaternion

noncomputable section

namespace WebFoams.Tetrahedral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {δ : ℝ} {A B C : E → E →L[ℝ] ℍ[ℝ]}
  {u v w : E → ℍ[ℝ]}

private theorem isConnected_punctured (hE : 1 < Module.rank ℝ E) (hδ : 0 < δ) :
    IsConnected (ball (0 : E) δ \ {0}) := by
  set f := OpenPartialHomeomorph.univBall (0 : E) δ
  have h := (isConnected_compl_singleton_of_one_lt_rank hE 0).image f
    (OpenPartialHomeomorph.continuous_univBall 0 δ).continuousOn
  rwa [compl_eq_univ_sdiff, image_sdiff_of_injOn (by simpa [f] using f.injOn) (subset_univ _),
    ← OpenPartialHomeomorph.univBall_source (0 : E) δ, f.image_source_eq_target,
    OpenPartialHomeomorph.univBall_target 0 hδ, image_singleton,
    OpenPartialHomeomorph.univBall_apply_zero] at h

/-- A gauge transformation between radial forms is constant. -/
theorem exists_const_of_radial (hE : 1 < Module.rank ℝ E) (hδ : 0 < δ)
    (hA : ContinuousOn A (ball 0 δ)) (hB : ContinuousOn B (ball 0 δ))
    (hrA : ∀ x ∈ ball (0 : E) δ, A x x = 0) (hrB : ∀ x ∈ ball (0 : E) δ, B x x = 0)
    (hw : DifferentiableOn ℝ w (ball 0 δ \ {0}))
    (h : ∀ x ∈ ball (0 : E) δ \ {0}, ∀ v, fderiv ℝ w x v = w x * B x v - A x v * w x) :
    ∃ q, ∀ x ∈ ball (0 : E) δ \ {0}, w x = q := by
  have hU : IsOpen (ball (0 : E) δ \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hmem {x : E} (hx : x ∈ ball (0 : E) δ \ {0}) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
      t • x ∈ ball (0 : E) δ \ {0} :=
    ⟨Gauge.RadialGauge.smul_mem_ball hx.1 (Ioc_subset_Icc_self ht), smul_ne_zero ht.1.ne' hx.2⟩
  have hray {x : E} (hx : x ∈ ball (0 : E) δ \ {0}) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
      w (t • x) = w x := by
    have h1 {s : ℝ} (hs : s ∈ Icc t 1) : HasDerivAt (fun s : ℝ => w (s • x)) 0 s := by
      have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨ht.1.trans_le hs.1, hs.2⟩
      have hy := hmem hx hs'
      refine ((hw.differentiableAt (hU.mem_nhds hy)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).smul_const x)).congr_deriv ?_
      rw [one_smul]
      refine (smul_eq_zero.1 ((map_smul _ s x).symm.trans ?_)).resolve_left hs'.1.ne'
      exact (h _ hy _).trans (by rw [hrA _ hy.1, hrB _ hy.1, mul_zero, zero_mul, sub_zero])
    have h2 := constant_of_has_deriv_right_zero
      (fun s hs => (h1 hs).continuousAt.continuousWithinAt)
      (fun s hs => (h1 (Ico_subset_Icc_self hs)).hasDerivWithinAt) 1 (right_mem_Icc.2 ht.2)
    rw [← h2, one_smul]
  have hd {x : E} (hx : x ∈ ball (0 : E) δ \ {0}) : fderiv ℝ w x = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
        t • (w x * B (t • x) v - A (t • x) v * w x) = fderiv ℝ w x v := by
      have h2 := (hw.differentiableAt (hU.mem_nhds (hmem hx ht))).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul t)
      have h3 : w ∘ (fun y => t • y) =ᶠ[𝓝 x] w := eventually_of_mem (hU.mem_nhds hx) fun y hy =>
        hray hy ht
      rw [(h2.congr_of_eventuallyEq h3.symm).fderiv]
      simp [h _ (hmem hx ht), hray hx ht]
    have h2 {D : E → E →L[ℝ] ℍ[ℝ]} (hD : ContinuousOn D (ball 0 δ)) :
        Tendsto (fun t : ℝ => D (t • x) v) (𝓝 0) (𝓝 (D 0 v)) := by
      refine ((ContinuousLinearMap.apply ℝ ℍ[ℝ] v).continuous.tendsto _).comp
        ((hD.continuousAt (ball_mem_nhds 0 hδ)).tendsto.comp ?_)
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const x
    have h3 := (tendsto_id (x := 𝓝 (0 : ℝ))).smul (((h2 hB).const_mul (w x)).sub
      ((h2 hA).mul_const (w x)))
    rw [zero_smul] at h3
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
      (h3.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht using (h1 ht).symm
  obtain ⟨⟨z, hz⟩, hc⟩ := isConnected_punctured hE hδ
  exact ⟨w z, fun x hx => hU.is_const_of_fderiv_eq_zero (𝕜 := ℝ) hc hw (fun y hy => hd hy) hx hz⟩

/-- The derivative of a gauge transformation. -/
theorem fderiv_eq_of_gaugeForm_eq {x : E} (hu : u x ≠ 0) {v : E} (h : gaugeForm u A x v = B x v) :
    fderiv ℝ u x v = u x * B x v - A x v * u x := by
  rw [← h, gaugeForm_apply, mul_add, mul_assoc, mul_inv_cancel_left₀ hu, mul_inv_cancel_left₀ hu,
    add_sub_cancel_left]

/-- **Two radial gauges of one form differ by a constant.** -/
theorem exists_eq_mul_const (hE : 1 < Module.rank ℝ E) (hδ : 0 < δ) (hB : ContinuousOn B (ball 0 δ))
    (hC : ContinuousOn C (ball 0 δ)) (hrB : ∀ x ∈ ball (0 : E) δ, B x x = 0)
    (hrC : ∀ x ∈ ball (0 : E) δ, C x x = 0) (hu : DifferentiableOn ℝ u (ball 0 δ \ {0}))
    (hv : DifferentiableOn ℝ v (ball 0 δ \ {0})) (hu0 : ∀ x ∈ ball (0 : E) δ \ {0}, u x ≠ 0)
    (hv0 : ∀ x ∈ ball (0 : E) δ \ {0}, v x ≠ 0)
    (huB : ∀ x ∈ ball (0 : E) δ \ {0}, gaugeForm u A x = B x)
    (hvC : ∀ x ∈ ball (0 : E) δ \ {0}, gaugeForm v A x = C x) :
    ∃ q, ∀ x ∈ ball (0 : E) δ \ {0}, v x = u x * q := by
  have hU : IsOpen (ball (0 : E) δ \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have h1 {x : E} (hx : x ∈ ball (0 : E) δ \ {0}) : HasFDerivAt (fun y => (u y)⁻¹ * v y) _ x :=
    ((hasFDerivAt_inv' (𝕜 := ℝ) (hu0 x hx)).comp x
      (hu.differentiableAt (hU.mem_nhds hx)).hasFDerivAt).mul'
        (hv.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  obtain ⟨q, hq⟩ := exists_const_of_radial hE hδ hB hC hrB hrC
    (fun x hx => (h1 hx).differentiableAt.differentiableWithinAt) fun x hx z => by
      rw [(h1 hx).fderiv]
      have h2 := fderiv_eq_of_gaugeForm_eq (hu0 x hx) (DFunLike.congr_fun (huB x hx) z)
      have h3 := fderiv_eq_of_gaugeForm_eq (hv0 x hx) (DFunLike.congr_fun (hvC x hx) z)
      simp [h2, h3, mul_sub, sub_mul, mul_assoc, hu0 x hx]
  exact ⟨q, fun x hx => by rw [← hq x hx, mul_inv_cancel_left₀ (hu0 x hx)]⟩

end WebFoams.Tetrahedral
