/-
The mean value inequality on the cylinder over a closed three-manifold with a frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.MeanValue
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.SeibergWitten.LargeField.MaximumPrinciple

/-!
# The mean value inequality on a cylinder

A smooth function `h ≥ 0` on `ℝ × Y`, with `Y` closed, whose Laplacian for the metric of a frame is
at least `-B - K h` is bounded by its mean over small pieces of the cylinder.  A function of any
sign is replaced by a smooth function close to its positive part.

## Main definition

* `SeibergWitten.LargeField.smoothPositivePart`: twice a smooth positive part.

## Main results

* `SeibergWitten.LargeField.exists_mean_value`: the inequality.
* `SeibergWitten.LargeField.mul_metricLaplacian_le_smoothPositivePart`: the Laplacian of the smooth
  positive part.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- Twice a smooth positive part of a number. -/
def smoothPositivePart (x : ℝ) : ℝ := √(1 + x ^ 2) + x

theorem sqrt_one_add_sq_pos (x : ℝ) : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)

theorem abs_lt_sqrt_one_add_sq (x : ℝ) : |x| < √(1 + x ^ 2) :=
  Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)

theorem smoothPositivePart_pos (x : ℝ) : 0 < smoothPositivePart x := by
  rw [smoothPositivePart]
  linarith [neg_abs_le x, abs_lt_sqrt_one_add_sq x]

theorem two_mul_le_smoothPositivePart (x : ℝ) : 2 * x ≤ smoothPositivePart x := by
  rw [smoothPositivePart]
  linarith [le_abs_self x, abs_lt_sqrt_one_add_sq x]

theorem smoothPositivePart_le {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y) :
    smoothPositivePart x ≤ 2 * y + 1 := by
  have h1 : √(1 + x ^ 2) ≤ 1 + |x| := Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [sq_abs x, abs_nonneg x]⟩
  rw [smoothPositivePart]
  rcases abs_cases x with h2 | h2 <;> linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

omit [IsManifold (𝓡 3) ∞ Y] in
theorem isSmoothFunctionFamily_sqrt_one_add_sq {g : ℝ → Y → ℝ} (hg : IsSmoothFunctionFamily g) :
    IsSmoothFunctionFamily fun t y => √(1 + g t y ^ 2) := fun p =>
  (Real.contDiffAt_sqrt (by positivity)).contMDiffAt.comp p
    ((contMDiff_const.add ((contDiff_fun_id.pow 2).contMDiff.comp hg)) p)

/-- **The Laplacian of the smooth positive part.** -/
theorem mul_metricLaplacian_le_smoothPositivePart {g : ℝ → Y → ℝ} (hg : IsSmoothFunctionFamily g)
    (t : ℝ) (y : Y) : (1 + g t y / √(1 + g t y ^ 2)) * metricLaplacian he g t y ≤
      metricLaplacian he (fun t y => smoothPositivePart (g t y)) t y := by
  have hS := isSmoothFunctionFamily_sqrt_one_add_sq hg
  have hφ : ContDiff ℝ ∞ fun x : ℝ => x ^ 2 := by fun_prop
  have hφ1 : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := by
    funext x
    simp
  have hφ2 : deriv (fun x : ℝ => 2 * x) = fun _ => 2 := by
    funext x
    simp
  have h0 (x : ℝ) : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have h1 := metricLaplacian_comp he hφ hS t y
  have h2 := metricLaplacian_comp he hφ hg t y
  have h3 (i : Option (Fin 3)) := congrFun (congrFun (pathDeriv_comp (e := e) hφ hS i) t) y
  have h4 (i : Option (Fin 3)) := congrFun (congrFun (pathDeriv_comp (e := e) hφ hg i) t) y
  simp only [hφ1, hφ2, h0] at h1 h2 h3 h4
  have hc : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => (1 : ℝ) := contMDiff_const
  have hg2 : IsSmoothFunctionFamily fun t y => g t y ^ 2 := hφ.contMDiff.comp hg
  rw [metricLaplacian_add he hc hg2, metricLaplacian_const, zero_add, h2] at h1
  have hS0 := sqrt_one_add_sq_pos (g t y)
  have h5 : ∑ i, pathDeriv e i (fun t y => √(1 + g t y ^ 2)) t y ^ 2 ≤
      ∑ i, pathDeriv e i g t y ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h6 := h3 i
    rw [pathDeriv_add hc hg2, pathDeriv_const] at h6
    have h7 : √(1 + g t y ^ 2) * pathDeriv e i (fun t y => √(1 + g t y ^ 2)) t y =
        g t y * pathDeriv e i g t y := by
      have h8 : (0 : ℝ) + pathDeriv e i (fun t y => g t y ^ 2) t y = _ := h6
      linarith [h4 i]
    have h8 := congrArg (· ^ 2) h7
    simp only [mul_pow] at h8
    rw [h0] at h8
    refine le_of_mul_le_mul_left (h8.trans_le ?_) (by positivity : 0 < 1 + g t y ^ 2)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h6 : g t y / √(1 + g t y ^ 2) * metricLaplacian he g t y ≤
      metricLaplacian he (fun t y => √(1 + g t y ^ 2)) t y := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hS0]
    linarith
  have h7 : metricLaplacian he (fun t y => smoothPositivePart (g t y)) t y = _ :=
    metricLaplacian_add he hS hg t y
  rw [h7, one_add_mul]
  linarith

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

omit [T2Space Y] in
include he in
/-- The integral of a function over a short piece of the cylinder, from that of a larger one. -/
theorem integral_le_of_le_mul_add {h f : ℝ → Y → ℝ} (hh : Continuous fun p : ℝ × Y => h p.1 p.2)
    (hf : Continuous fun p : ℝ × Y => f p.1 p.2) {a b A c E : ℝ} (hab : a ≤ b) (hba : b ≤ a + 1)
    (hA : 0 ≤ A) (hc : 0 ≤ c) (hle : ∀ t ∈ Icc a b, ∀ y, h t y ≤ A * f t y + c)
    (hE : ∫ t in a..b, ∫ y, f t y ∂frameVolume e ≤ E) :
    ∫ t in a..b, ∫ y, h t y ∂frameVolume e ≤ A * E + c * (frameVolume e).real univ := by
  have ch := continuous_integral_frameVolume he hh
  have cf := continuous_integral_frameVolume he hf
  have := isLocallyFiniteMeasure_frameVolume he
  have h1 (t : ℝ) (ht : t ∈ Icc a b) : ∫ y, h t y ∂frameVolume e ≤
      A * (∫ y, f t y ∂frameVolume e) + c * (frameVolume e).real univ := by
    have hft : Continuous (f t) := hf.comp (continuous_const.prodMk continuous_id)
    have hht : Continuous (h t) := hh.comp (continuous_const.prodMk continuous_id)
    have hA := (integrable_frameVolume he hft).const_mul A
    refine (integral_mono (integrable_frameVolume he hht) (hA.add (integrable_const c))
      (hle t ht)).trans_eq ?_
    change ∫ y, (A * f t y + c) ∂frameVolume e = _
    rw [integral_add hA (integrable_const c), integral_const_mul, integral_const, smul_eq_mul,
      mul_comm c]
  have cA : Continuous fun t => A * (∫ y, f t y ∂frameVolume e) := continuous_const.mul cf
  refine (intervalIntegral.integral_mono_on hab (ch.intervalIntegrable _ _)
    (IntervalIntegrable.add (cA.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _))
    h1).trans ?_
  rw [intervalIntegral.integral_add (cA.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hE hA) ?_
  exact mul_le_of_le_one_left (mul_nonneg hc measureReal_nonneg) (by linarith)

omit [T2Space Y] in
include he in
/-- The integrals over the pieces of the cylinder of a function bounded below. -/
theorem integral_le_add_of_subset {f : ℝ → Y → ℝ} (hf : Continuous fun p : ℝ × Y => f p.1 p.2)
    {a b c d l : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) (hl : 0 ≤ l)
    (h : ∀ t y, -l ≤ f t y) : ∫ t in a..b, ∫ y, f t y ∂frameVolume e ≤
      (∫ t in c..d, ∫ y, f t y ∂frameVolume e) + l * (frameVolume e).real univ * (d - c) := by
  have cf := continuous_integral_frameVolume he hf
  have := isLocallyFiniteMeasure_frameVolume he
  set m := l * (frameVolume e).real univ
  have hm : 0 ≤ m := mul_nonneg hl measureReal_nonneg
  have h1 (t : ℝ) : 0 ≤ (∫ y, f t y ∂frameVolume e) + m := by
    have hft : Continuous (f t) := hf.comp (continuous_const.prodMk continuous_id)
    have h2 := integral_mono (integrable_const (-l)) (integrable_frameVolume he hft) (h t)
    rw [integral_const, smul_eq_mul] at h2
    linarith
  have h2 := intervalIntegral.integral_mono_interval hca hab hbd (.of_forall h1)
    ((cf.add continuous_const).intervalIntegrable (μ := volume) _ _)
  have h3 (a b : ℝ) : ∫ t in a..b, ((∫ y, f t y ∂frameVolume e) + m) =
      (∫ t in a..b, ∫ y, f t y ∂frameVolume e) + (b - a) * m := by
    rw [intervalIntegral.integral_add (cf.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]
  rw [h3, h3] at h2
  linarith [mul_nonneg (sub_nonneg.2 hab) hm]

/-- **The mean value inequality.** -/
theorem exists_mean_value : ∃ C ρ₀ : ℝ, 0 < C ∧ 0 < ρ₀ ∧ ∀ h : ℝ → Y → ℝ,
    IsSmoothFunctionFamily h → (∀ t y, 0 ≤ h t y) →
    ∀ t₀ B K ρ : ℝ, 0 ≤ B → 0 ≤ K → 0 < ρ → ρ ≤ ρ₀ →
    (∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), ∀ y, -B - K * h t y ≤ metricLaplacian he h t y) →
    ∀ y, h t₀ y ≤ C * (((ρ ^ 4)⁻¹ + K ^ 2) *
      (∫ t in (t₀ - ρ)..(t₀ + ρ), ∫ y, h t y ∂frameVolume e) + ρ ^ 2 * B) := by
  let o : Manifold.Orientation (𝓡 3) Y :=
    { toFun := fun y => ((he.toBasisAt (mem_univ y)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation
      locally_const := Orientation.eventually_map_frame_orientation finrank_euclideanSpace_fin
        (fun y => he.toBasisAt (mem_univ y)) fun i => by
          simp only [IsLocalFrameOn.toBasisAt_coe]
          exact (contMDiffOn_univ.1 (he.contMDiffOn i)).continuous }
  let f : InstantonFloer.Closed.OrientedFrame o := ⟨e, he, fun _ => rfl⟩
  obtain ⟨C, ρ₀, hC, hρ₀, H⟩ := FarTopology.InstantonClosed.exists_mean_value f
  refine ⟨C, ρ₀, hC, hρ₀, fun h hh h0 t₀ B K ρ hB hK hρ hρρ hL y => ?_⟩
  have key := H h (fun _ _ => 0) (fun _ _ _ => 0) hh contMDiff_const (fun _ => contMDiff_const) h0
    t₀ 0 B K ρ le_rfl hB hK hρ hρρ (fun t ht y => ?_) y
  · rwa [mul_zero, add_zero] at key
  · have h1 : FarTopology.InstantonClosed.frameDiv f (fun _ _ => 0) y = 0 := by
      simp [FarTopology.InstantonClosed.frameDiv, frameDeriv_fun_const]
    have h2 : metricLaplacian he h t y = deriv (deriv fun s => h s y) t +
        FarTopology.InstantonClosed.frameLaplacian f (h t) y := by
      rw [metricLaplacian, pathLaplacian, Fintype.sum_option, add_assoc, ← Finset.sum_add_distrib]
      rfl
    refine ⟨abs_zero.le, fun _ => abs_zero.le, ?_⟩
    rw [← h2, deriv_const, h1]
    linarith [hL t ht y]

end SeibergWitten.LargeField
