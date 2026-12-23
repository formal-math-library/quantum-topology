/-
Fields with support in a linear tube in the coordinates of the tube.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields

/-!
# Fields with support in a linear tube

A function on the manifold that vanishes outside a linear tube gives a periodic function on the
product of a line and the plane, and its integral is computed there.

## Main definition

* `SeibergWitten.VortexLine.LinearTube.pull`: this function.

## Main results

* `SeibergWitten.VortexLine.LinearTube.contDiff_pull`: it is smooth.
* `SeibergWitten.VortexLine.LinearTube.sq_mul_integral_eq`: the integral.
-/

open Complex Manifold MeasureTheory
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexLine

/-- Integrals over the plane in other lengths. -/
theorem integral_comp_div {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (f : ℂ → W) (ρ : ℝ) : ∫ z, f (z / ρ) = ρ ^ 2 • ∫ z, f z := by
  have h := Measure.integral_comp_inv_smul (μ := (volume : Measure ℂ)) f ρ
  rw [Complex.finrank_real_complex, abs_of_nonneg (by positivity)] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun z => congrArg f ?_)
  rw [Complex.real_smul, ofReal_inv, div_eq_inv_mul]

namespace LinearTube

section Pull

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e) {W : Type*}
  [NormedAddCommGroup W] {f : Y → W} {d : ℝ} {p : ℝ × ℂ}

/-- The function with the values of `f` in the tube, in its coordinates, and zero outside. -/
def pull (f : Y → W) : ℝ × ℂ → W :=
  {p : ℝ × ℂ | ‖p.2‖ < T.radius}.indicator fun p => f (T p)

theorem pull_apply (hp : ‖p.2‖ < T.radius) : T.pull f p = f (T p) :=
  Set.indicator_of_mem (s := {p : ℝ × ℂ | ‖p.2‖ < T.radius}) hp _

theorem pull_of_not_lt (hp : ¬‖p.2‖ < T.radius) : T.pull f p = 0 :=
  Set.indicator_of_notMem (s := {p : ℝ × ℂ | ‖p.2‖ < T.radius}) hp _

theorem apply_mem_image (hp : ‖p.2‖ < T.radius) (hd : d ≤ T.radius) :
    T p ∈ T.image d ↔ ‖p.2‖ < d := by
  refine ⟨fun ⟨p', hp', h⟩ => ?_, fun h => ⟨p, h, rfl⟩⟩
  rw [← ((T.eq_iff p' p (lt_of_lt_of_le hp' hd) hp).1 h).1]
  exact hp'

theorem pull_eq_zero (hd : d ≤ T.radius) (h0 : ∀ y ∉ T.image d, f y = 0) (hp : d ≤ ‖p.2‖) :
    T.pull f p = 0 := by
  by_cases h : ‖p.2‖ < T.radius
  · rw [T.pull_apply h]
    exact h0 _ fun h' => hp.not_gt ((T.apply_mem_image h hd).1 h')
  · exact T.pull_of_not_lt h

/-- Functions of the values that vanish at zero. -/
theorem pull_comp {W' : Type*} [NormedAddCommGroup W'] {φ : W → W'} (h0 : φ 0 = 0) (p : ℝ × ℂ) :
    T.pull (fun y => φ (f y)) p = φ (T.pull f p) := by
  by_cases h : ‖p.2‖ < T.radius
  · rw [T.pull_apply h, T.pull_apply h]
  · rw [T.pull_of_not_lt h, T.pull_of_not_lt h, h0]

/-- The coordinates are periodic. -/
theorem apply_add_int_mul (k : ℤ) (hp : ‖p.2‖ < T.radius) :
    T (p.1 + k * T.period, p.2) = T p :=
  (T.eq_iff (p.1 + k * T.period, p.2) p hp hp).2 ⟨rfl, -k, by push_cast; ring⟩

theorem pull_add_period (f : Y → W) (t : ℝ) (z : ℂ) :
    T.pull f (t + T.period, z) = T.pull f (t, z) := by
  by_cases h : ‖z‖ < T.radius
  · rw [T.pull_apply h, T.pull_apply h]
    simpa using congrArg f (T.apply_add_int_mul (p := (t, z)) 1 h)
  · rw [T.pull_of_not_lt h, T.pull_of_not_lt h]

/-- A smooth function with support in a smaller tube gives a smooth one. -/
theorem contDiff_pull [NormedSpace ℝ W] (hf : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ f) (hd : d < T.radius)
    (h0 : ∀ y ∉ T.image d, f y = 0) : ContDiff ℝ ∞ (T.pull f) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases lt_or_ge ‖p.2‖ T.radius with h | h
  · have hU : IsOpen {p : ℝ × ℂ | ‖p.2‖ < T.radius} :=
      isOpen_lt (by fun_prop) continuous_const
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, W) ∞ (fun p => f (T p)) p :=
      hf.contMDiffAt.comp p (T.contMDiffOn.contMDiffAt (hU.mem_nhds h))
    refine (contMDiffAt_iff_contDiffAt.1 h1).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds h] with p' hp'
    exact T.pull_apply hp'
  · have hU : IsOpen {p : ℝ × ℂ | d < ‖p.2‖} := isOpen_lt continuous_const (by fun_prop)
    refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds (hd.trans_le h)] with p' hp'
    exact T.pull_eq_zero hd.le h0 (le_of_lt hp')

/-- The closed tubes are closed. -/
theorem isClosed_image_le [T2Space Y] (hd : d < T.radius) : IsClosed (T '' {p | ‖p.2‖ ≤ d}) := by
  have h : T '' {p | ‖p.2‖ ≤ d} = T '' (Set.Icc 0 T.period ×ˢ Metric.closedBall 0 d) := by
    refine Set.Subset.antisymm ?_ (Set.image_mono fun p hp => by simpa using hp.2)
    rintro _ ⟨⟨t, z⟩, hz, rfl⟩
    refine ⟨(toIcoMod T.period_pos 0 t, z), ⟨?_, by simpa using hz⟩, ?_⟩
    · have h1 := toIcoMod_mem_Ico T.period_pos 0 t
      exact ⟨h1.1, by simpa using h1.2.le⟩
    · have h1 := T.apply_add_int_mul (p := (t, z)) (-toIcoDiv T.period_pos 0 t) (hd.trans_le' hz)
      rw [← h1, toIcoMod]
      congr 2
      simp [sub_eq_add_neg]
  rw [h]
  refine ((isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
    (T.contMDiffOn.continuousOn.mono fun p hp => ?_)).isClosed
  have h1 : ‖p.2‖ ≤ d := by simpa using hp.2
  exact h1.trans_lt hd

/-- A function that vanishes outside a tube vanishes near the points outside the closed tube. -/
theorem eventuallyEq_zero [T2Space Y] (hd : d < T.radius) (h0 : ∀ y ∉ T.image d, f y = 0) {y : Y}
    (hy : y ∉ T '' {p | ‖p.2‖ ≤ d}) : f =ᶠ[𝓝 y] 0 := by
  filter_upwards [(T.isClosed_image_le hd).isOpen_compl.mem_nhds hy] with y' hy'
  exact h0 y' fun ⟨p, hp, h⟩ => hy' ⟨p, (le_of_lt hp : ‖p.2‖ ≤ d), h⟩

end Pull

section Integral

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (T : LinearTube e)
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {f : Y → ℝ}

/-- The integral of a function that vanishes outside the tube. -/
theorem sq_mul_integral_eq (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (hf : Continuous f) (h0 : ∀ y ∉ T.image T.radius, f y = 0) (ρ : ℝ) :
    ρ ^ 2 * ∫ y, f y ∂frameVolume e = ∫ t in 0..T.period, ∫ z : ℂ, T.pull f (t, z / ρ) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, T.integral_image he hf le_rfl,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [integral_comp_div (fun z => T.pull f (t, z)), smul_eq_mul,
    ← integral_indicator measurableSet_ball]
  congr 2
  funext z
  by_cases h : ‖z‖ < T.radius
  · rw [T.pull_apply h, Set.indicator_of_mem (by simpa using h)]
  · rw [T.pull_eq_zero le_rfl h0 (not_lt.1 h), Set.indicator_of_notMem (by simpa using h)]

end Integral

end LinearTube

end SeibergWitten.VortexLine
