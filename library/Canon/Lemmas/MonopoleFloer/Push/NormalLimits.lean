/-
The direction normal to the boundary depends continuously on the point.
-/
import Canon.Lemmas.MonopoleFloer.Push.NormalTerm

/-!
# Limits of normal directions

If the spinors of points of the blow-up converge uniformly, then the projections to their lines
converge as operators.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.tendsto_normalTerm`: converging points.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_normalTerm`: points on a trajectory.
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction Topology
open Filter MeasureTheory MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields meanNorm meanNorm_le_mul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

private theorem contMDiff_spinor {c : BlownUp D.Slice} (hc : IsConfiguration D.frame c) :
    ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞
      (extendedSection (0, ((0 : D.Slice → Fin 3 → ℝ), c.spinor))) :=
  contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, hc.1.2⟩

/-- Spinors converge as sections if they converge uniformly. -/
theorem tendsto_of_spinor {ι : Type*} {l : Filter ι} {φ : ι → D.Slice → ℍ[ℝ]} {φ₀ : D.Slice → ℍ[ℝ]}
    {v : ι → FrameFields D.isLocalFrameOn SpinorPair}
    {v₀ : FrameFields D.isLocalFrameOn SpinorPair}
    (hv : ∀ i, ⇑(v i) = extendedSection (0, ((0 : D.Slice → Fin 3 → ℝ), φ i)))
    (hv₀ : ⇑v₀ = extendedSection (0, ((0 : D.Slice → Fin 3 → ℝ), φ₀)))
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ y, ‖φ i y - φ₀ y‖ < ε) : Tendsto v l (𝓝 v₀) := by
  set B := meanNorm D.frame fun _ : D.Slice => (1 : ℝ)
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h (ε / (B + 1)) (by positivity)] with i hi
  rw [dist_eq_norm, FrameFields.norm_eq]
  refine (meanNorm_le_mul D.isLocalFrameOn (g := fun _ => (1 : ℝ)) continuous_const
    (C := ε / (B + 1)) (by positivity) fun y => ?_).trans_lt ?_
  · have h2 : (v i - v₀) y = WithLp.toLp 2 (0, φ i y - φ₀ y) := by
      refine (congrFun ((congrArg₂ (· - ·) (hv i) hv₀).trans (map_sub extendedSection _ _).symm)
        y).trans ?_
      have h3 : SeibergWitten.imQ 0 = 0 := rfl
      simp [extendedSection_apply, h3]
    rw [h2, WithLp.norm_toLp_snd, norm_one, mul_one]
    exact (hi y).le
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith

/-- **Normal directions converge** if the spinors converge uniformly. -/
theorem tendsto_normalTerm {ι : Type*} {l : Filter ι} {γ : ι → BlownUp D.Slice}
    {c : BlownUp D.Slice} (hγ : ∀ i, IsConfiguration D.frame (γ i))
    (hc : IsConfiguration D.frame c)
    (h : ∀ ε > 0, ∀ᶠ i in l, ∀ y, ‖(γ i).spinor y - c.spinor y‖ < ε) :
    Tendsto (fun i => D.normalTerm (γ i)) l (𝓝 (D.normalTerm c)) := by
  let v (i : ι) : FrameFields D.isLocalFrameOn SpinorPair :=
    .mk D.isLocalFrameOn _ (contMDiff_spinor (hγ i))
  let v₀ : FrameFields D.isLocalFrameOn SpinorPair := .mk D.isLocalFrameOn _ (contMDiff_spinor hc)
  have h1 : Tendsto v l (𝓝 v₀) := tendsto_of_spinor (fun _ => rfl) rfl h
  let p (x : Completion (SmoothSection D.pairs)) : D.ZeroTerm := (innerSL ℝ x).smulRight x
  have h2 : Continuous p :=
    (((ContinuousLinearMap.smulRightL ℝ (Completion (SmoothSection D.pairs))
      (Completion (SmoothSection D.pairs))).continuous.comp (innerSL ℝ).continuous).clm_apply
        continuous_id : _)
  have h3 := ((h2.comp (Completion.continuous_coe _)).comp D.sectionEquiv.continuous).tendsto v₀
  rw [normalTerm, dif_pos (contMDiff_spinor hc)]
  exact (h3.comp h1).congr fun i => (dif_pos (contMDiff_spinor (hγ i))).symm

/-- Normal directions have norm one. -/
theorem norm_normalTerm {c : BlownUp D.Slice} (hc : IsConfiguration D.frame c) :
    ‖D.normalTerm c‖ = 1 := by
  rw [normalTerm, dif_pos (contMDiff_spinor hc)]
  refine (ContinuousLinearMap.norm_smulRight_apply _ _).trans ?_
  rw [innerSL_apply_norm, Completion.norm_coe, LinearIsometryEquiv.norm_map,
    ← real_inner_self_eq_norm_mul_norm, FrameFields.inner_def, ← hc.2.2]
  refine integral_congr_ae (.of_forall fun y => ?_)
  exact (inner_extendedSection _ _ y).trans (by simp)

/-- **The normal directions along a trajectory** are a bounded path. -/
theorem exists_forall_normalTerm
    {a b : MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation}
    {γ : ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ) :
    ∃ N : ℝ →ᵇ D.ZeroTerm, ∀ t, N t = D.normalTerm (γ t) := by
  refine ⟨.ofNormedAddCommGroup _ (continuous_iff_continuousAt.2 fun t => ?_) 1
    fun t => (norm_normalTerm (hγ.2.1 t)).le, fun _ => rfl⟩
  refine tendsto_normalTerm hγ.2.1 (hγ.2.1 t) fun ε hε => ?_
  have h1 : Continuous fun p : ℝ × D.Slice => ‖(γ p.1).spinor p.2 - (γ t).spinor p.2‖ :=
    (hγ.1.1.2.continuous.sub ((hγ.2.1 t).1.2.continuous.comp continuous_snd)).norm
  exact (isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
    (h1.tendsto (t, y)).eventually_lt_const (by simpa using hε)).mono fun s hs y => hs y trivial

end FurtherProofs.MonopoleKnot.SliceDatum
