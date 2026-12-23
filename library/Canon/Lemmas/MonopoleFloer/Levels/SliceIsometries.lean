/-
Continuous families of isometries of the square integrable sections of a family of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.SpinorLimits

/-!
# Families of isometries of sections

For a family of data on a closed three-manifold, consider isometries from the square integrable
sections of one datum to those of all data.  If they carry smooth sections to continuous families of
smooth sections, then they are strongly continuous, and so are their inverses.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsNear.norm_sliceChange_le`: the norms of sections for
  near metrics.
* `FurtherProofs.MonopoleKnot.DataPath.continuous_isometry`: **the continuity**.
-/

open Filter MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields meanNorm meanNorm_le_mul)
open scoped ContDiff Manifold NNReal Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

namespace InstantonKnot.MetricBundle.IsNear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T T' : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {δ : ℝ≥0}

/-- The norms of sections over near closed manifolds.  The isomorphism is the same for each measure
`δ'` of nearness. -/
theorem norm_sliceChange_le {δ' : ℝ≥0} (h' : F.IsNear F' δ') (h : F.IsNear F' δ)
    (x : Completion (SmoothSection F)) : ‖h'.sliceChange x‖ ≤ (1 + δ) * ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih v =>
    rw [h'.sliceChange_coe (w := .mk F' v (h.isSmooth_iff.2 v.isSmooth)) fun _ => rfl,
      Completion.norm_coe, Completion.norm_coe, ← (SmoothSection.toLp F').norm_map,
      ← (SmoothSection.toLp F).norm_map v]
    refine le_of_eq_of_le (congrArg norm (Lp.ext ?_)) (h.norm_lpEquiv_le _)
    have h1 := (Measure.absolutelyContinuous_of_le_smul h.volume_le).ae_le
      (SmoothSection.coeFn_toLp v)
    exact (SmoothSection.coeFn_toLp _).trans ((h.coeFn_lpEquiv _).trans h1).symm

end InstantonKnot.MetricBundle.IsNear

/-- Bounded families of isomorphisms are strongly continuous if they are so on a dense set, and then
so are their inverses. -/
private theorem continuous_of_dense {W : Type*} [TopologicalSpace W] {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {K : W → Type*} [∀ s, NormedAddCommGroup (K s)]
    [∀ s, NormedSpace ℝ (K s)] (A : ∀ s, K s ≃L[ℝ] H)
    (hA : ∀ t, ∃ C : ℝ, ∀ᶠ s in 𝓝 t, (∀ x, ‖(A s).symm x‖ ≤ C * ‖x‖) ∧ ∀ x, ‖A s x‖ ≤ C * ‖x‖)
    (L : ∀ s, H ≃ₗᵢ[ℝ] K s) {D : Set H} (hD : Dense D)
    (hL : ∀ v ∈ D, Continuous fun s => A s (L s v)) :
    (∀ x, Continuous fun s => A s (L s x)) ∧
      ∀ x, Continuous fun s => (L s).symm ((A s).symm x) := by
  have h1 (x : H) : Continuous fun s => A s (L s x) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨C, hC⟩ := hA t
    refine continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu => ?_
    obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
    obtain ⟨v, hv, hxv⟩ := hD.exists_dist_lt x (show 0 < ε / (|C| + 1) by positivity)
    refine ⟨_, hC, fun s => A s (L s v), (hL v hv).continuousAt, fun s hs => hu ?_⟩
    rw [dist_eq_norm, ← map_sub, ← map_sub]
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hxv
    refine (hs.2 _).trans_lt (lt_of_le_of_lt ?_ hxv)
    rw [LinearIsometryEquiv.norm_map, mul_comm]
    exact mul_le_mul_of_nonneg_left ((le_abs_self C).trans (by linarith)) (norm_nonneg _)
  refine ⟨h1, fun x => continuous_iff_continuousAt.2 fun t => ?_⟩
  obtain ⟨C, hC⟩ := hA t
  set z := (L t).symm ((A t).symm x) with hz
  have h2 : Tendsto (fun s => C * ‖x - A s (L s z)‖) (𝓝 t) (𝓝 0) :=
    (continuous_const.mul (continuous_const.sub (h1 z)).norm).tendsto' t 0 (by simp [hz])
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (hC.mono fun s hs => ?_) h2)
  have h3 : (L s).symm ((A s).symm x) - z = (L s).symm ((A s).symm (x - A s (L s z))) := by simp
  exact (congrArg norm h3).trans_le (((L s).symm.norm_map _).trans_le (hs.1 _))

namespace MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- The norms of sections for near data. -/
private theorem norm_sliceChange_le {s t : V} {δ : ℝ≥0}
    (h : (P.datum s).pairs.IsNear (P.datum t).pairs δ)
    (x : Completion (SmoothSection (P.datum s).pairs)) :
    ‖P.sliceChange s t x‖ ≤ (1 + δ) * ‖x‖ :=
  (P.exists_isNear_pairs s t).choose_spec.norm_sliceChange_le h x

/-- The isomorphisms of the sections are bounded near each point. -/
theorem exists_eventually_norm_sliceChange_le (r t : V) : ∃ C, ∀ᶠ s in 𝓝 t,
    (∀ x, ‖P.sliceChange r s x‖ ≤ C * ‖x‖) ∧ ∀ x, ‖P.sliceChange s r x‖ ≤ C * ‖x‖ := by
  obtain ⟨δ, h0⟩ := P.exists_isNear_pairs r t
  refine ⟨(1 + 1) * (1 + δ), ?_⟩
  filter_upwards [P.eventually_isNear t one_pos] with s h
  have h1 := (P.isNear_cylinder h).of_cylinder
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [← P.sliceChange_sliceChange r t s, mul_assoc]
    exact (P.norm_sliceChange_le h1 _).trans
      (mul_le_mul_of_nonneg_left (P.norm_sliceChange_le h0 x) (by positivity))
  · rw [← P.sliceChange_sliceChange s t r, mul_comm (1 + 1 : ℝ), mul_assoc]
    exact (P.norm_sliceChange_le h0.symm _).trans
      (mul_le_mul_of_nonneg_left (P.norm_sliceChange_le h1.symm x) (by positivity))

variable {P} {W : Type*} [TopologicalSpace W] {γ : W → V} {r : V}

/-- Continuous families of smooth sections are continuous families of square integrable ones. -/
private theorem continuous_sliceChange_coe
    {w : ∀ s, FrameFields (P.datum (γ s)).isLocalFrameOn SpinorPair}
    (hw : Continuous fun p : W × Y => w p.1 p.2) :
    Continuous fun s => P.sliceChange (γ s) r ((P.datum (γ s)).sectionEquiv (w s)) := by
  let w₀ (s : W) : FrameFields (P.datum r).isLocalFrameOn SpinorPair := .mk _ (w s)
    (w s).contMDiff
  have h1 (s : W) : P.sliceChange (γ s) r ((P.datum (γ s)).sectionEquiv (w s)) =
      ((P.datum r).sectionEquiv (w₀ s) : Completion (SmoothSection (P.datum r).pairs)) :=
    P.sliceChange_coe fun y => congrFun (congrFun (P.toSection_datum r (γ s)) _) y
  let F : C(W, C(Y, SpinorPair)) := .curry ⟨_, hw⟩
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  refine (continuous_congr h1).2 (continuous_iff_continuousAt.2 fun t => ?_)
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 (F.continuous.tendsto t)).mul_const
    (meanNorm (P.frame r) fun _ => (1 : ℝ))
  rw [zero_mul] at h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h2
  rw [← Completion.coe_sub, Completion.norm_coe, ← map_sub, LinearIsometryEquiv.norm_map,
    FrameFields.norm_eq]
  refine meanNorm_le_mul (P.isLocalFrameOn r) continuous_const (norm_nonneg _) fun y => ?_
  rw [norm_one, mul_one]
  exact (F s - F t).norm_coe_le_norm y

/-- **Isometries which carry smooth sections** to continuous families of smooth sections are
strongly continuous, and so are their inverses.  Here `γ` moves through the data. -/
theorem continuous_isometry (hγ : Continuous γ)
    {L : ∀ s, Completion (SmoothSection (P.datum r).pairs) ≃ₗᵢ[ℝ]
      Completion (SmoothSection (P.datum (γ s)).pairs)}
    (hL : ∀ v : FrameFields (P.datum r).isLocalFrameOn SpinorPair,
      ∃ w : ∀ s, FrameFields (P.datum (γ s)).isLocalFrameOn SpinorPair,
        (Continuous fun p : W × Y => w p.1 p.2) ∧
          ∀ s, L s ((P.datum r).sectionEquiv v) = (P.datum (γ s)).sectionEquiv (w s)) :
    (∀ x, Continuous fun s => P.sliceChange (γ s) r (L s x)) ∧
      ∀ x, Continuous fun s => (L s).symm (P.sliceChange r (γ s) x) := by
  have h1 := continuous_of_dense (fun s => P.sliceChange (γ s) r) (fun t => ?_) L
    (Completion.denseRange_coe (α := SmoothSection (P.datum r).pairs)) ?_
  · simp only [P.symm_sliceChange] at h1
    exact h1
  · simp only [P.symm_sliceChange]
    obtain ⟨C, hC⟩ := P.exists_eventually_norm_sliceChange_le r (γ t)
    exact ⟨C, hγ.continuousAt.eventually hC⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨v, rfl⟩ := (P.datum r).sectionEquiv.surjective v
    obtain ⟨w, hw, hwL⟩ := hL v
    exact (continuous_congr fun s => congrArg (P.sliceChange (γ s) r) (hwL s)).2
      (continuous_sliceChange_coe hw)

end MonopoleKnot.DataPath

end FurtherProofs
