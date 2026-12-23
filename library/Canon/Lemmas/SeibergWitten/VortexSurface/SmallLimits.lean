/-
Solutions for small changes of a moving one-form are near the exact solution.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WeightedFredholm
import Canon.Lemmas.MonopoleFloer.Levels.FlowLimits
import Canon.Lemmas.MonopoleFloer.Stable.Ends
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.WeightedContinuation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.MovingEnergy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.MovingLimits
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockLimit
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidDrop
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallChange
import Canon.Lemmas.SeibergWitten.VortexSurface.TimeGauge

/-!
# Solutions for small changes of a moving one-form

Let a solution for a moving one-form be the only one in a region with its clock, among the limits of
solutions for small changes of the equations.  Then these solutions are near it, if they lie in the
region and have the same clock.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.eventually_isNearWithin`
-/

open FarTopology.InstantonClosed Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- A path of functions with limits other than zero, which is never zero, is bounded above and
below. -/
private theorem exists_norm_bounds {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {φ : ℝ → Y → ℍ[ℝ]} (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2) (h0 : ∀ t, φ t ≠ 0)
    {a b : Y → ℍ[ℝ]} (ha : Continuous a ∧ a ≠ 0) (hb : Continuous b ∧ b ≠ 0)
    (hφa : TendstoUniformly φ a atBot) (hφb : TendstoUniformly φ b atTop) :
    ∃ c > 0, ∃ K, ∀ t, (∃ y, c ≤ ‖φ t y‖) ∧ ∀ y, ‖φ t y‖ ≤ K := by
  let F : C(ℝ, C(Y, ℍ[ℝ])) := ContinuousMap.curry ⟨fun p : ℝ × Y => φ p.1 p.2, hφ⟩
  have hF (t : ℝ) : F t ≠ 0 := fun h => h0 t (congrArg DFunLike.coe h)
  have h1 : Tendsto F atBot (𝓝 ⟨a, ha.1⟩) := ContinuousMap.tendsto_iff_tendstoUniformly.2 hφa
  have h2 : Tendsto F atTop (𝓝 ⟨b, hb.1⟩) := ContinuousMap.tendsto_iff_tendstoUniformly.2 hφb
  have h3 : (⟨a, ha.1⟩ : C(Y, ℍ[ℝ])) ≠ 0 := fun h => ha.2 (congrArg DFunLike.coe h)
  have h4 : (⟨b, hb.1⟩ : C(Y, ℍ[ℝ])) ≠ 0 := fun h => hb.2 (congrArg DFunLike.coe h)
  obtain ⟨K, hK⟩ := Cylinder.exists_norm_le_of_tendsto F.continuous h2 h1
  obtain ⟨C, hC⟩ := Cylinder.exists_norm_le_of_tendsto (g := fun t => ‖F t‖⁻¹)
    (F.continuous.norm.inv₀ fun t => norm_ne_zero_iff.2 (hF t))
      (h2.norm.inv₀ (norm_ne_zero_iff.2 h4)) (h1.norm.inv₀ (norm_ne_zero_iff.2 h3))
  have hc : 0 < (|C| + 1)⁻¹ := by positivity
  refine ⟨(|C| + 1)⁻¹, hc, K, fun t => ⟨?_, fun y => ((F t).norm_coe_le_norm y).trans (hK t)⟩⟩
  by_contra! H
  refine ((ContinuousMap.norm_lt_iff (F t) hc).2 H).not_ge (inv_le_of_inv_le₀
    (norm_pos_iff.2 (hF t)) ?_)
  have h5 := hC t
  rw [Real.norm_of_nonneg (by positivity)] at h5
  linarith [le_abs_self C]

variable {D : SliceDatum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ} {m : ℕ} {b : Fin m → ℝ → ℝ}
  {η : Fin m → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice}
  (h : D.IsRigidLine w S b η x y z) {Q : TameFamily D.isLocalFrameOn D.field E}
include h

/-- The spinor of the exact solution is bounded above and below. -/
theorem IsRigidLine.exists_spinor_bounds :
    ∃ c > 0, ∃ K, ∀ t, (∃ q, c ≤ ‖(z t).2 q‖) ∧ ∀ q, ‖(z t).2 q‖ ≤ K := by
  have hzs := h.isMovingLine.smooth
  have h1 {l : Filter ℝ} {x' : MonopoleFloer.Field D.Slice} (hx : TendsToField D.frame l z x') :
      TendstoUniformly (fun t => (z t).2) x'.2 l := by
    refine Metric.tendstoUniformly_iff.2 fun r hr => ?_
    filter_upwards [hx.2 [] r hr] with t ht q
    rw [dist_comm, dist_eq_norm]
    exact ht q
  have hx := h.isNondegenerate_left.1
  have hy := h.isNondegenerate_right.1
  refine exists_norm_bounds hzs.2.continuous (fun t₀ h0 => hx.spinor_ne_zero ?_)
    ⟨hx.smooth.2.continuous, hx.spinor_ne_zero⟩ ⟨hy.smooth.2.continuous, hy.spinor_ne_zero⟩
      (h1 h.isMovingLine.tendsto_atBot) (h1 h.tendsto_atTop)
  have h2 (t : ℝ) : (z t).2 = 0 := spinor_eq_zero_of_weighted_flow D.isLocalFrameOn
    D.contMDiff_field D.field_ne_zero (h.isTame 0) (β := 0) continuous_const ordConnected_univ
      isOpen_univ hzs (fun t _ => by
        rw [h.isMovingLine.flow t]
        simp [MonopoleFloer.gradient]) (mem_univ t₀) h0 (mem_univ t)
  funext q
  refine tendsto_nhds_unique ((h1 h.isMovingLine.tendsto_atBot).tendsto_at q) ?_
  simp [h2]

/-- The same gauge transformation of both pairs does not change the difference of the
functionals. -/
theorem IsRigidLine.drop_gaugeField {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
    {x' y' : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x') (hy : IsSmoothField y') :
    h.drop (gaugeField D.isLocalFrameOn D.field g x') (gaugeField D.isLocalFrameOn D.field g y') =
      h.drop x' y' := by
  have h1 (t : ℝ) {x' : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x') :=
    (congrArg₂ (· + ·) (chernSimonsDirac_gaugeField D.isLocalFrameOn D.field D.contMDiff_field
      D.field_ne_zero hg hx) ((D.perturb (h.isTame t)).isTame.exists_gradient.choose_spec.1 g hg x'
        hx)).trans (sub_add_eq_add_sub _ _ _)
  exact (congrArg₂ (· - ·) (h1 (-S) hx) (h1 S hy)).trans (sub_sub_sub_cancel_right _ _ _)

/-- The difference of the functionals is continuous. -/
theorem IsRigidLine.tendsto_drop {ι : Type*} {l : Filter ι}
    {x' y' : ι → MonopoleFloer.Field D.Slice} {x₀ y₀ : MonopoleFloer.Field D.Slice}
    (hs : ∀ i, IsSmoothField (x' i) ∧ IsSmoothField (y' i)) (hx₀ : IsSmoothField x₀)
    (hy₀ : IsSmoothField y₀) (hx : ∀ k, Tendsto (fun i => fieldNorm D.frame k (x' i - x₀)) l (𝓝 0))
    (hy : ∀ k, Tendsto (fun i => fieldNorm D.frame k (y' i - y₀)) l (𝓝 0)) :
    Tendsto (fun i => h.drop (x' i) (y' i)) l (𝓝 (h.drop x₀ y₀)) :=
  ((D.perturb (h.isTame (-S))).tendsto_functional (fun i => (hs i).1) hx₀ hx).sub
    ((D.perturb (h.isTame S)).tendsto_functional (fun i => (hs i).2) hy₀ hy)

section Lines

variable {ε : ℕ → E × E} (hε : Tendsto ε atTop (𝓝 0)) {θ : ℕ → ℝ → D.Slice → Fin 3 → ℝ}
  (hθS : ∀ n t, S ≤ |t| → θ n t = 0) {x' y' : ℕ → MonopoleFloer.Field D.Slice}
  (hxs : ∀ n, IsSmoothField (x' n) ∧ IsSmoothField (y' n))
  (hxy : ∀ r > 0, ∀ᶠ n in atTop, IsNearPair D.isLocalFrameOn D.field 0 r (x' n) x ∧
    IsNearPair D.isLocalFrameOn D.field 0 r (y' n) y)
  {z' : ℕ → ℝ → MonopoleFloer.Field D.Slice}
  (hz : ∀ n, IsPerturbedLine D.isLocalFrameOn D.field (smallChange Q w (θ n) S (ε n)) (x' n) (y' n)
    (z' n) ∧ TendsToField D.frame atTop (z' n) (y' n))
  (hf : Tendsto (fun n => h.drop (x' n) (y' n)) atTop (𝓝 (h.drop x y)))
  {g : ℕ → D.Slice → ℂ} (hg : ∀ n, g n ∈ gaugeGroup D.Slice) {v : ℝ → MonopoleFloer.Field D.Slice}
  (hv : IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ v)
  (hlim : TendsToPath D.frame univ
    (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z' n t)) v)

include hv in
/-- The limit before and after the one-form moves. -/
theorem IsRigidLine.isFlowOn_rest :
    IsFlowOn D.isLocalFrameOn D.field (fun _ _ => (w (-S), 0)) (Iic (-S)) v ∧
      IsFlowOn D.isLocalFrameOn D.field (fun _ _ => (w S, 0)) (Ici S) v := by
  have h1 {s t : ℝ} (hw : w t = w s) := (hv.2 t trivial).trans (congrArg (fun c =>
    -MonopoleFloer.gradient D.isLocalFrameOn D.field (fun _ => (c, 0)) (v t)) hw)
  exact ⟨⟨hv.1, fun t ht => h1 (h.eq_left ht)⟩, ⟨hv.1, fun t ht => h1 (h.eq_right ht)⟩⟩

include hz hg hv hlim in
omit [CompleteSpace E] h in
/-- The pairs converge up to gauge transformations at each time. -/
theorem tendsto_fieldNorm_slice (t : ℝ) (k : ℕ) : Tendsto (fun n => fieldNorm D.frame k
    (gaugeField D.isLocalFrameOn D.field (g n) (z' n t) - v t)) atTop (𝓝 0) := by
  have h1 := TendsToPath.tendsto_fieldNorm_gaugeField D.isLocalFrameOn D.contMDiff_field
    D.field_ne_zero (τ := 0) hg (J := univ) (z := z') (w := v) (by simpa using hlim)
      (fun n => (hz n).1.smooth) hv.1 (mem_univ t) (mem_univ (t + 1)) le_rfl (t := t)
        ⟨le_rfl, by linarith⟩ k
  simpa using h1

include hθS hz in
omit [CompleteSpace E] in
/-- The equations before and after the one-form moves. -/
theorem IsRigidLine.isFlowOn_ends (n : ℕ) :
    IsFlowOn D.isLocalFrameOn D.field
      (fun _ => ((D.perturb (h.isTame (-S))).change Q (ε n).1).perturbation) {t | S + 1 ≤ -1 * t}
        (z' n) ∧
    IsFlowOn D.isLocalFrameOn D.field
      (fun _ => ((D.perturb (h.isTame S)).change Q (ε n).2).perturbation) {t | S + 1 ≤ 1 * t}
        (z' n) := by
  refine ⟨⟨(hz n).1.smooth, fun t ht => ?_⟩, ⟨(hz n).1.smooth, fun t ht => ?_⟩⟩ <;>
    change S + 1 ≤ _ * t at ht
  · rw [(hz n).1.flow t, h.smallChange_eq_left Q (hθS n) (by linarith)]
  · rw [(hz n).1.flow t, h.smallChange_eq_right Q (hθS n) (by linarith)]

include hz hg hv hlim in
omit [CompleteSpace E] h in
/-- The pairs at each time are bounded up to gauge transformations. -/
theorem eventually_exists_fieldNorm_le (t : ℝ) : ∀ᶠ n in atTop, ∃ g ∈ gaugeGroup D.Slice,
    fieldNorm D.frame 0 (gaugeField D.isLocalFrameOn D.field g (z' n t)) ≤
      fieldNorm D.frame 0 (v t) + 1 := by
  have he := D.isLocalFrameOn
  have hn := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  filter_upwards [(tendsto_fieldNorm_slice hz hg hv hlim t 0).eventually_le_const one_pos]
    with n hn'
  refine ⟨g n, hg n, ?_⟩
  have h2 := isSmoothField_gaugeField (he := he) hn (hg n) (isSmoothField_slice (hz n).1.smooth t)
  have h3 := isSmoothField_slice hv.1 t
  have h4 := fieldNorm_add_le he 0 (isSmoothField_sub h2 h3) h3
  rw [sub_add_cancel] at h4
  linarith

include hε hθS hxs hxy hz hg hv hlim

/-- The functionals at times far out are nearly on the right side of those at the ends. -/
theorem IsRigidLine.eventually_functional_le {T : ℝ} (hT : S + 1 ≤ T) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (D.perturb (h.isTame (-S))).functional (z' n (-T)) ≤
        (D.perturb (h.isTame (-S))).functional (x' n) + δ ∧
      (D.perturb (h.isTame S)).functional (y' n) ≤
        (D.perturb (h.isTame S)).functional (z' n T) + δ := by
  have h1 (t : ℝ) := eventually_exists_fieldNorm_le hz hg hv hlim t
  filter_upwards [h.isNondegenerate_left.eventually_mul_functional_le (.inl ⟨rfl, rfl⟩)
    hε.fst_nhds (fun n => (h.isFlowOn_ends hθS hz n).1) (fun n => (hxs n).1)
      (fun n => (hz n).1.tendsto_atBot) (fun r hr => (hxy r hr).mono fun _ h => h.1) hT (h1 _) hδ,
    h.isNondegenerate_right.eventually_mul_functional_le (.inr ⟨rfl, rfl⟩) hε.snd_nhds
      (fun n => (h.isFlowOn_ends hθS hz n).2) (fun n => (hxs n).2) (fun n => (hz n).2)
        (fun r hr => (hxy r hr).mono fun _ h => h.2) hT (h1 _) hδ] with n h2 h3
  simp only [neg_one_mul, one_mul] at h2 h3
  constructor <;> linarith

include hf

/-- **For the limit the functional falls no more** than for the exact solution. -/
private theorem IsRigidLine.drop_le {T : ℝ} (hT : S ≤ T) : h.drop (v (-T)) (v T) ≤ h.drop x y := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  have hvs := isSmoothField_slice hv.1
  have hzs (n : ℕ) := isSmoothField_slice (hz n).1.smooth
  have hgs (n : ℕ) (t : ℝ) := isSmoothField_gaugeField (he := D.isLocalFrameOn) hn (hg n) (hzs n t)
  -- large times first
  have key {T : ℝ} (hT : S + 1 ≤ T) : h.drop (v (-T)) (v T) ≤ h.drop x y := by
    refine le_of_forall_pos_le_add fun δ hδ => le_of_tendsto_of_tendsto
      (h.tendsto_drop (fun n => ⟨hgs n (-T), hgs n T⟩) (hvs _) (hvs _)
        (tendsto_fieldNorm_slice hz hg hv hlim (-T)) (tendsto_fieldNorm_slice hz hg hv hlim T))
          (hf.add_const δ) ?_
    filter_upwards [h.eventually_functional_le hε hθS hxs hxy hz hg hv hlim hT (half_pos hδ)]
      with n hn
    rw [h.drop_gaugeField (hg n) (hzs n _) (hzs n _), drop, drop]
    linarith [hn.1, hn.2]
  rcases le_or_gt (S + 1) T with hT' | hT'
  · exact key hT'
  refine le_trans (sub_le_sub ?_ ?_) (key le_rfl)
  · exact functional_le_of_isFlowOn (D := D.perturb (h.isTame (-S))) (by linarith)
      ((h.isFlowOn_rest hv).1.mono fun t ht => ht.2.trans (by linarith))
  · exact functional_le_of_isFlowOn (D := D.perturb (h.isTame S)) hT'.le
      ((h.isFlowOn_rest hv).2.mono fun t ht => hT.trans ht.1)

omit hv hlim

/-- Solutions that converge to the exact one are near it at all times. -/
private theorem IsRigidLine.eventually_isNearWithin_of_tendsToPath {A : ℝ}
    (hA : ∀ᶠ n in atTop, ∀ a b, a ≤ b →
      ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 (z' n) t) ^ 2 ≤ A)
    (hlim : TendsToPath D.frame univ
      (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z' n t)) z) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, IsNearWithin D.isLocalFrameOn D.field (fun _ _ => r) (z' n) z := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := SeibergWitten.contMDiff_direction he D.field hu hu0
  have hv : IsFlowOn he D.field (fun t _ => (w t, 0)) univ z :=
    ⟨h.isMovingLine.smooth, fun t _ => h.isMovingLine.flow t⟩
  have hvs := isSmoothField_slice hv.1
  have hz' (n : ℕ) := (hz n).1.smooth
  have hzs (n : ℕ) := isSmoothField_slice (hz' n)
  have hgs (n : ℕ) (t : ℝ) := isSmoothField_gaugeField (he := he) hn (hg n) (hzs n t)
  have hx := h.isNondegenerate_left
  have hy := h.isNondegenerate_right
  obtain ⟨c, hc, K, hcK⟩ := h.exists_spinor_bounds
  obtain ⟨s, hs, hs'⟩ := exists_forall_isNearWithin (he := he) hu0 hc (fun t => (hcK t).1)
    (fun t => (hcK t).2) hr
  obtain ⟨C, hC, hC'⟩ := exists_norm_le_fieldNorm (e := D.frame) he
  -- nothing of the functional is lost
  have h1 : Tendsto (fun T => h.drop (z (-T)) (z T)) atTop (𝓝 (h.drop x y)) :=
    h.tendsto_drop (fun T => ⟨hvs _, hvs _⟩) hx.1.smooth hy.1.smooth
      (fun k => ((tendsToField_iff he hvs hx.1.smooth).1 h.isMovingLine.tendsto_atBot k).comp
        tendsto_neg_atTop_atBot) ((tendsToField_iff he hvs hy.1.smooth).1 h.tendsto_atTop)
  have h2 {δ : ℝ} (hδ : 0 < δ) : ∃ T, S + 1 ≤ T ∧ ∀ᶠ n in atTop,
      (D.perturb (h.isTame (-S))).functional (x' n) -
        (D.perturb (h.isTame (-S))).functional (z' n (-T)) ≤ δ ∧
      (D.perturb (h.isTame S)).functional (z' n T) -
        (D.perturb (h.isTame S)).functional (y' n) ≤ δ := by
    obtain ⟨T, hT, hTS⟩ := ((h1.eventually_const_lt
      (sub_lt_self _ (by positivity : 0 < δ / 4))).and (eventually_ge_atTop (S + 1))).exists
    refine ⟨T, hTS, ?_⟩
    filter_upwards [h.eventually_functional_le hε hθS hxs hxy hz hg hv hlim hTS
      (by positivity : 0 < δ / 4), (h.tendsto_drop (fun n => ⟨hgs n (-T), hgs n T⟩) (hvs _) (hvs _)
        (tendsto_fieldNorm_slice hz hg hv hlim (-T))
          (tendsto_fieldNorm_slice hz hg hv hlim T)).eventually_const_lt hT,
      hf.eventually_lt_const (lt_add_of_pos_right _ (by positivity : 0 < δ / 4))] with n h3 h4 h5
    rw [h.drop_gaugeField (hg n) (hzs n _) (hzs n _)] at h4
    simp only [drop] at h4 h5
    constructor <;> linarith [h3.1, h3.2]
  -- the energy of the limit
  have h3 (a b : ℝ) (hab : a ≤ b) : ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ A := by
    have h3 := TendsToPath.tendsto_energy_of_gaugeField he hu hu0 (τ := 0) hg (J := univ) (z := z')
      (w := z) (by simpa using hlim) hz' hv.1 (mem_univ a) (mem_univ (b + 1)) (by linarith)
    refine le_trans ?_ (le_of_tendsto h3 (hA.mono fun n hn => hn _ _ (by linarith)))
    exact intervalIntegral.integral_mono_interval le_rfl hab (by linarith)
      (.of_forall fun _ => sq_nonneg _) ((continuous_fieldNorm_sq he
        (MonopoleFloer.isSmoothFamily_timeDeriv hv.1 1) 0).intervalIntegrable _ _)
  -- the solutions are near the exact one during each interval of length three
  have hs0 : 0 < s / (C + 1) := by positivity
  have h4 (t : ℝ) := (eventually_exists_fieldNorm_le hz hg hv hlim t)
  obtain ⟨T₀, h5⟩ := (IsMorseAt.exists_tendsToField_of_forall_isNearPair hu hu0
    (isTameFamily_change (D := D.perturb (h.isTame (-S))) (Q := Q) hε.fst_nhds) (h.isTame (-S))
    (fun x hx => tendsto_perturbation_change hε.fst_nhds hx)
    (IsMonopole.isMorseAt hu hu0 (h.isTame (-S)) hx.1 hx.2) (.inl ⟨rfl, rfl⟩)
    (fun n => (h.isFlowOn_ends hθS hz n).1) hA (fun r hr => hx.exists_forall_isNearPair
      (.inl ⟨rfl, rfl⟩) hε.fst_nhds (fun n => (h.isFlowOn_ends hθS hz n).1) (fun n => (hxs n).1)
      (fun n => (hz n).1.tendsto_atBot) (fun r hr => (hxy r hr).mono fun _ h => h.1) hA
      (fun δ hδ => by
        obtain ⟨T, hT, h5⟩ := h2 hδ
        refine ⟨T, _, hT, (h4 _).and (h5.mono fun n hn => ?_)⟩
        rw [neg_one_mul, neg_one_mul]
        linarith [hn.1]) 0 hr) hg
    ((h.isFlowOn_rest hv).1.mono fun t (ht : S + 1 ≤ -1 * t) => show t ≤ -S by linarith) h3
    hlim).2 2 _ hs0
  obtain ⟨T₁, h6⟩ := (IsMorseAt.exists_tendsToField_of_forall_isNearPair hu hu0
    (isTameFamily_change (D := D.perturb (h.isTame S)) (Q := Q) hε.snd_nhds) (h.isTame S)
    (fun x hx => tendsto_perturbation_change hε.snd_nhds hx)
    (IsMonopole.isMorseAt hu hu0 (h.isTame S) hy.1 hy.2) (.inr ⟨rfl, rfl⟩)
    (fun n => (h.isFlowOn_ends hθS hz n).2) hA (fun r hr => hy.exists_forall_isNearPair
      (.inr ⟨rfl, rfl⟩) hε.snd_nhds (fun n => (h.isFlowOn_ends hθS hz n).2) (fun n => (hxs n).2)
      (fun n => (hz n).2) (fun r hr => (hxy r hr).mono fun _ h => h.2) hA
      (fun δ hδ => by
        obtain ⟨T, hT, h5⟩ := h2 hδ
        refine ⟨T, _, hT, (h4 _).and (h5.mono fun n hn => ?_)⟩
        rw [one_mul, one_mul]
        exact hn.2) 0 hr) hg
    ((h.isFlowOn_rest hv).2.mono fun t (ht : S + 1 ≤ 1 * t) => show S ≤ t by linarith) h3
    hlim).2 2 _ hs0
  set R := |T₀| + |T₁| with hR
  filter_upwards [h5, h6, hlim.eventually_fieldNorm_le he (fun n => isSmoothFamily_gaugeField he hu
    hu0 (hz' n) (G := fun _ => g n) ((hg n).1.comp contMDiff_snd) fun _ => (hg n).2) hv.1
      (mem_univ (-R - 1)) (mem_univ (R + 2)) (by linarith [abs_nonneg T₀, abs_nonneg T₁]) 2 hs0]
    with n h5 h6 h7
  refine hs' (z' n) fun j => ?_
  obtain ⟨g', hg', h8⟩ : ∃ g' ∈ gaugeGroup D.Slice, ∀ t ∈ Icc ((j : ℝ) - 1) (j + 2),
      fieldNorm D.frame 2 (gaugeField he D.field g' (z' n t) - z t) ≤ s / (C + 1) := by
    rcases le_or_gt T₀ (-1 * j) with hj | hj
    · exact h5 j hj
    rcases le_or_gt T₁ (1 * j) with hj' | hj'
    · exact h6 j hj'
    exact ⟨g n, hg n, fun t ht => h7 t
      ⟨by linarith [ht.1, le_abs_self T₀, abs_nonneg T₁],
        by linarith [ht.2, le_abs_self T₁, abs_nonneg T₀]⟩⟩
  refine ⟨g', hg', fun t ht q => ?_⟩
  have h9 := hC' _ (isSmoothField_sub (isSmoothField_gaugeField (he := he) hn hg' (hzs n t))
    (hvs t)) q
  have h10 := (mul_le_mul_of_nonneg_left (h8 t ht) hC).trans (by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith : C * (s / (C + 1)) ≤ s)
  exact ⟨h9.1.trans h10, h9.2.trans h10⟩

end Lines

omit h [CompleteSpace E] in
/-- For constant perturbations the functional is near that without a perturbation. -/
private theorem exists_eventually_abs_sub_le {c : D.Slice → Fin 3 → ℝ}
    (hc : IsTame D.isLocalFrameOn D.field fun _ => (c, 0))
    (hcs : IsSmoothField ((c, 0) : MonopoleFloer.Field D.Slice)) {x₀ : MonopoleFloer.Field D.Slice}
    (hx₀ : IsSmoothField x₀) {x' : ℕ → MonopoleFloer.Field D.Slice}
    (hxs : ∀ n, IsSmoothField (x' n))
    (hxx : ∀ᶠ n in atTop, IsNearPair D.isLocalFrameOn D.field 0 1 (x' n) x₀) :
    ∃ K, ∀ᶠ n in atTop, |(D.perturb hc).functional (x' n) -
      chernSimonsDirac D.isLocalFrameOn D.field (x' n)| ≤ K := by
  have he := D.isLocalFrameOn
  have hn := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  refine ⟨|(D.perturb hc).functional 0| + fieldNorm D.frame 0 (c, 0) * (fieldNorm D.frame 0 x₀ + 1),
    ?_⟩
  filter_upwards [hxx] with n ⟨g, hg, hx⟩
  have h1 := isSmoothField_gaugeField (he := he) hn hg (hxs n)
  have h2 := (D.perturb hc).functional_sub_functional_zero (fun _ => rfl) h1
  have h3 := (D.perturb hc).isTame.exists_gradient.choose_spec.1 g hg (x' n) (hxs n)
  have h4 := abs_fieldInner_le he hcs h1
  have h5 := fieldNorm_add_le he 0 (isSmoothField_sub h1 hx₀) hx₀
  rw [sub_add_cancel] at h5
  have h6 : (D.perturb hc).functional (x' n) - chernSimonsDirac he D.field (x' n) =
      (D.perturb hc).functional 0 + fieldInner D.frame (c, 0) (gaugeField he D.field g (x' n)) := by
    simp only [functional] at h2 ⊢
    linarith
  rw [h6]
  refine (abs_add_le _ _).trans (add_le_add_right (h4.trans ?_) _)
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)

/-- **Limits of solutions for small changes of a moving one-form.**  Let the exact solution be the
only one in a region with its clocks, among the limits of solutions for small changes of the
equations.  Then these solutions are near it, if they lie in this region or in regions that tend to
it, and have the same clocks. -/
theorem IsRigidLine.eventually_isNearWithin {ε : ℕ → E × E} {θ : ℕ → ℝ → D.Slice → Fin 3 → ℝ}
    {x' y' : ℕ → MonopoleFloer.Field D.Slice} {z' : ℕ → ℝ → MonopoleFloer.Field D.Slice}
    (hz : h.IsNearbySequence Q ε θ x' y' z') {B : (ℝ → MonopoleFloer.Field D.Slice) → ℝ}
    (hB : D.IsPathCondition B) (hzB : h.IsOnlyIn Q B) {β : ℕ → ℝ} (hβ : Tendsto β atTop (𝓝 0))
    (hzc : ∀ n, (∀ i, curvatureMean D.isLocalFrameOn D.field (b i) (η i) (z' n) =
      curvatureMean D.isLocalFrameOn D.field (b i) (η i) z) ∧ B (z' n) ≤ β n) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, IsNearWithin D.isLocalFrameOn D.field (fun _ _ => r) (z' n) z := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hε := hz.tendsto_term
  have hθ := hz.contMDiff_form
  have hθS := hz.form_eq_zero
  have hθ0 := hz.tendsToPath_form
  have hxy := hz.isNearPair
  have hf := hz.tendsto_drop
  have hz' (n : ℕ) := (hz.isPerturbedLine n).smooth
  have hzl (n : ℕ) := And.intro (hz.isPerturbedLine n) (hz.tendsToField n)
  have hp := h.isTameFamily_smallChange Q hε hθ hθS hθ0
  have hxs (n : ℕ) : IsSmoothField (x' n) ∧ IsSmoothField (y' n) :=
    ⟨(hz.isStationary n).1.smooth, (hz.isStationary n).2.smooth⟩
  -- the energy is bounded
  have hw : IsSmoothFamily fun t => ((w t, 0) : MonopoleFloer.Field D.Slice) :=
    ⟨h.contMDiff_form, contMDiff_const⟩
  obtain ⟨K₀, hK₀⟩ := exists_eventually_abs_sub_le (h.isTame (-S)) (isSmoothField_slice hw (-S))
    h.isNondegenerate_left.1.smooth (fun n => (hxs n).1) ((hxy 1 one_pos).mono fun _ h => h.1)
  obtain ⟨K₁, hK₁⟩ := exists_eventually_abs_sub_le (h.isTame S) (isSmoothField_slice hw S)
    h.isNondegenerate_right.1.smooth (fun n => (hxs n).2) ((hxy 1 one_pos).mono fun _ h => h.2)
  obtain ⟨A, hA⟩ := hp.exists_forall_integral_sq_le hu hu0 (S := S + 1) (fun n σ hσ => by
    rcases hσ with rfl | rfl
    · exact ⟨_, ((D.perturb (h.isTame (-S))).change Q (ε n).1).isTame, fun t ht =>
        h.smallChange_eq_left Q (hθS n) (by linarith)⟩
    · exact ⟨_, ((D.perturb (h.isTame S)).change Q (ε n).2).isTame, fun t ht =>
        h.smallChange_eq_right Q (hθS n) (by linarith)⟩) (h.drop x y + 1 + K₀ + K₁)
  have hA' : ∀ᶠ n in atTop, ∀ a b, a ≤ b →
      ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 (z' n) t) ^ 2 ≤ A := by
    filter_upwards [hK₀, hK₁, hf.eventually_le_const (lt_add_one _)] with n h1 h2 h3
    refine hA n (x' n) (y' n) (z' n) ⟨hz' n, fun t _ => (hzl n).1.flow t⟩ (hxs n).1 (hxs n).2
      (hzl n).1.tendsto_atBot (hzl n).2 ?_
    rw [drop] at h3
    linarith [(abs_le.1 h1).2, (abs_le.1 h1).1, (abs_le.1 h2).1, (abs_le.1 h2).2]
  by_contra H
  obtain ⟨φ, hφ, hφr⟩ := extraction_of_frequently_atTop (not_eventually.1 H)
  -- a subsequence converges
  obtain ⟨ψ, hψ, g, hg, v, hv, hlim⟩ := (hp.comp hφ.tendsto_atTop).exists_subseq_isFlowOn_univ
    hu hu0 (q := fun t _ => (w t, 0)) (fun _ _ => hw)
    (fun t x hx => (tendsto_smallChange Q hε hθ hθ0 t hx).comp hφ.tendsto_atTop)
    (z := fun n => z' (φ n)) (fun n => ⟨hz' _, fun t _ => (hzl _).1.flow t⟩)
    (hφ.tendsto_atTop.eventually hA')
  have hφψ := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  -- the limit is the exact solution
  obtain ⟨g₀, hg₀, hv₀⟩ := hzB v hv (fun i => tendsto_nhds_unique (tendsto_curvatureMean hu hu0
    (h.contDiff_weight i).continuous (h.hasCompactSupport_weight i) (h.contMDiff_test i)
      (fun n => hz' _) hg hv.1 hlim) (tendsto_const_nhds.congr fun n => ((hzc _).1 i).symm))
    (le_of_tendsto_of_tendsto' (hB _ v g (fun n => ⟨hz' _, hg n⟩) hv.1 hlim) (hβ.comp hφψ)
      fun n => (hzc _).2)
    (fun T hT => h.drop_le (hε.comp hφψ) (fun n => hθS _) (fun n => hxs _)
      (fun r hr => hφψ.eventually (hxy r hr)) (fun n => hzl _) (hf.comp hφψ) hg hv hlim hT)
    ⟨_, _, _, _, _, hz.comp hφψ, g, hg, hlim⟩
  have h1 : TendsToPath D.frame univ
      (fun n t => gaugeField he D.field (fun q => g n q * g₀ q) (z' (φ (ψ n)) t)) z := by
    have h1 := tendsToPath_gaugeField (he := he) hu hu0 (g := fun _ => g₀) (fun _ => hg₀) hg₀
      (fun _ => isSupClose_refl _ _) (fun n => isSmoothFamily_gaugeField he hu hu0 (hz' _)
        (G := fun _ => g n) ((hg n).1.comp contMDiff_snd) fun _ => (hg n).2) hv.1 hlim
    simpa only [funext hv₀, gaugeField_gaugeField hu0 hg₀ (hg _)] using h1
  obtain ⟨n, hn⟩ := (h.eventually_isNearWithin_of_tendsToPath (hε.comp hφψ) (fun n => hθS _)
    (fun n => hxs _) (fun r hr => hφψ.eventually (hxy r hr)) (fun n => hzl _)
      (hf.comp hφψ) (fun n => mul_mem_gaugeGroup (hg n) hg₀) (hφψ.eventually hA') h1 hr).exists
  exact hφr (ψ n) hn

end FurtherProofs.MonopoleKnot.SliceDatum
