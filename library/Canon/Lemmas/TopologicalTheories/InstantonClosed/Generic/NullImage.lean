/-
A Lipschitz map with a degenerate direction of its increments has a null image.
-/
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Null images without derivatives

A variant of the lemma of Sard in equal dimensions which needs no differentiability: if `f` is
Lipschitz on `s` and at every point `x` of `s` a non-zero linear form kills the increments
`f y - f x` to first order, then `f '' s` is null.  Almost every point of `s` is a density point
at which a Lipschitz extension is differentiable; there the form kills the derivative.

## Main results

* `FarTopology.InstantonClosed.addHaar_image_eq_zero_of_lipschitzWith`: null sets go to null sets.
* `FarTopology.InstantonClosed.comp_fderiv_eq_zero_of_density`: the form kills the derivative.
* `FarTopology.InstantonClosed.addHaar_image_eq_zero_of_covector`: the null image.
-/

open Set Filter MeasureTheory Metric Module Topology Asymptotics
open scoped NNReal ENNReal Pointwise

namespace FarTopology.InstantonClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A Lipschitz map of a space to itself sends null sets to null sets. -/
theorem addHaar_image_eq_zero_of_lipschitzWith {f : E → E} {C : ℝ≥0} (hf : LipschitzWith C f)
    {s : Set E} (hs : μ s = 0) : μ (f '' s) = 0 := by
  have hH : (μH[finrank ℝ E] : Measure E) s = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure μH[finrank ℝ E] μ hs
  refine Measure.absolutelyContinuous_isAddHaarMeasure μ μH[finrank ℝ E] ?_
  refine le_antisymm ((hf.hausdorffMeasure_image_le (Nat.cast_nonneg _) s).trans_eq ?_) zero_le
  rw [hH, mul_zero]

/-- At a density point of `s` a linear form which kills the increments of `f` to first order
within `s` kills the derivative. -/
theorem comp_fderiv_eq_zero_of_density {f : E → E} {f' : E →L[ℝ] E} {s : Set E} {x : E}
    (hf : HasFDerivWithinAt f f' s x)
    (hx : Tendsto (fun r => μ (s ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1))
    {c : E →L[ℝ] ℝ} (hc : (fun y => c (f y - f x)) =o[𝓝[s] x] fun y => y - x) :
    c.comp f' = 0 := by
  have ho : (fun y => c (f' (y - x))) =o[𝓝[s] x] fun y => y - x :=
    (hc.sub ((c.isBigO_comp _ _).trans_isLittleO hf.isLittleO)).congr_left fun y => by
      simp [map_sub]
  refine ContinuousLinearMap.ext fun z => ?_
  refine norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) (norm_nonneg _))
  set K := ‖c.comp f'‖
  set δ := η / (‖z‖ + K + 2)
  have hδ : 0 < δ := by positivity
  set ε := min δ 1
  have hε : 0 < ε := lt_min hδ one_pos
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (ho.bound hδ)
  have L₁ := Measure.eventually_nonempty_inter_smul_of_density_one μ s x hx
    (closedBall z ε) measurableSet_closedBall (measure_closedBall_pos μ z hε).ne'
  have L₂ : ∀ᶠ r : ℝ in 𝓝[>] 0, r * (‖z‖ + 1) < ρ := nhdsWithin_le_nhds
    ((continuous_id.mul continuous_const).continuousAt.eventually_lt continuousAt_const
      (by simpa using hρ))
  obtain ⟨r, ⟨y, hys, hy⟩, hr, hrpos⟩ := (L₁.and (L₂.and self_mem_nhdsWithin)).exists
  simp only [singleton_add, image_add_left, mem_preimage, mem_smul_set] at hy
  obtain ⟨w, hw, hyw⟩ := hy
  have hyx : y - x = r • w := by rw [hyw]; abel
  rw [mem_closedBall, dist_eq_norm] at hw
  have hwn : ‖w‖ ≤ ‖z‖ + 1 :=
    calc ‖w‖ = ‖z + (w - z)‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (hw.trans (min_le_right _ _)))
  have hb : ‖c (f' (y - x))‖ ≤ δ * ‖y - x‖ := hball ⟨by
    rw [mem_ball, dist_eq_norm, hyx, norm_smul, Real.norm_of_nonneg hrpos.le]
    exact (mul_le_mul_of_nonneg_left hwn hrpos.le).trans_lt hr, hys⟩
  rw [hyx, map_smul, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg hrpos.le,
    mul_left_comm] at hb
  have hcw : ‖(c.comp f') w‖ ≤ δ * (‖z‖ + 1) :=
    (le_of_mul_le_mul_left hb hrpos).trans (mul_le_mul_of_nonneg_left hwn hδ.le)
  calc ‖(c.comp f') z‖ = ‖(c.comp f') w - (c.comp f') (w - z)‖ := by
        rw [map_sub, sub_sub_cancel]
    _ ≤ δ * (‖z‖ + 1) + K * δ := (norm_sub_le _ _).trans (add_le_add hcw
        (((c.comp f').le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hw.trans (min_le_left _ _)) (norm_nonneg _))))
    _ = δ * (‖z‖ + K + 1) := by ring
    _ ≤ δ * (‖z‖ + K + 2) := by gcongr; norm_num
    _ = 0 + η := by rw [zero_add, div_mul_cancel₀ _ (by positivity)]

/-- **The null image.**  If `f` is Lipschitz on `s` and at each point of `s` a non-zero linear
form kills the increments of `f` within `s` to first order, then the image of `s` is null. -/
theorem addHaar_image_eq_zero_of_covector {f : E → E} {s : Set E} {C : ℝ≥0}
    (hf : LipschitzOnWith C f s)
    (h : ∀ x ∈ s, ∃ c : E →L[ℝ] ℝ, c ≠ 0 ∧
      (fun y => c (f y - f x)) =o[𝓝[s] x] fun y => y - x) :
    μ (f '' s) = 0 := by
  obtain ⟨g, hg, hgf⟩ := hf.extend_finite_dimension
  rw [hgf.image_eq]
  set D : Set E := {x ∈ s | DifferentiableAt ℝ g x ∧
    Tendsto (fun r => μ (s ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1)}
  have hnull : μ (s \ D) = 0 := by
    have h1 : ∀ᵐ x ∂μ, DifferentiableAt ℝ g x := hg.ae_differentiableAt
    have h2 := Besicovitch.ae_tendsto_measure_inter_div μ s
    refine measure_mono_null (fun x hx => ?_) (measure_union_null (ae_iff.1 h1)
      (le_antisymm ((Measure.le_restrict_apply s
        {x | ¬Tendsto (fun r => μ (s ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1)}).trans_eq
        (ae_iff.1 h2)) zero_le))
    by_cases hd : DifferentiableAt ℝ g x
    · exact Or.inr ⟨fun ht => hx.2 ⟨hx.1, hd, ht⟩, hx.1⟩
    · exact Or.inl hd
  have hD : μ (g '' D) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun x hx => hx.2.1.hasFDerivAt.hasFDerivWithinAt) fun x hx => ?_
    obtain ⟨c, hc0, hc⟩ := h x hx.1
    have hzero := comp_fderiv_eq_zero_of_density μ hx.2.1.hasFDerivAt.hasFDerivWithinAt hx.2.2
      (c := c) (hc.congr' (eventually_of_mem self_mem_nhdsWithin fun y hy => by
        simp only [hgf hy, hgf hx.1]) EventuallyEq.rfl)
    by_contra hdet
    refine hc0 (ContinuousLinearMap.ext fun v => ?_)
    set e := (fderiv ℝ g x).toContinuousLinearEquivOfDetNeZero hdet
    have hv : fderiv ℝ g x (e.symm v) = v := e.apply_symm_apply v
    have h0 := congrArg (fun L : E →L[ℝ] ℝ => L (e.symm v)) hzero
    simpa [hv] using h0
  refine measure_mono_null ?_ (measure_union_null hD
    (addHaar_image_eq_zero_of_lipschitzWith μ hg hnull))
  rw [← image_union]
  exact image_mono fun x hx => (em (x ∈ D)).imp id fun hn => ⟨hx, hn⟩

end FarTopology.InstantonClosed
