/-
The entropy of a density built from a cutoff function.
-/
import Canon.Lemmas.Riemannian.Coordinate.Frame
import Canon.Lemmas.Riemannian.Coordinate.PartialDeriv
import Canon.Lemmas.Riemannian.Global.BallVolume
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The entropy of a cutoff

* `Riemannian.Global.exists_entropy_le_of_cutoff`: if a cutoff of the ball of radius `s`, equal to
  one on half the ball, has gradient at most `K / s`, the scalar curvature on the ball is at most
  `A / s²` and half the ball carries at least the fraction `1 / L` of the volume, then some
  density has entropy at the scale `s²` at most `log (V(s) / sⁿ)` plus a constant.
-/

open scoped Manifold ContDiff Topology
open Bundle MeasureTheory Filter Set

namespace Riemannian

/-- The inner product of differentials that are multiples of the same differential. -/
theorem Coord.gradInner_of_pd_eq {n : ℕ}
    {g : Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ} {f h : Coord.Space n → ℝ}
    {y : Coord.Space n} {a : ℝ} (hfh : ∀ i, Coord.pd i f y = a * Coord.pd i h y) :
    Coord.gradInner g f f y = a ^ 2 * Coord.gradInner g h h y := by
  simp only [Coord.gradInner, Finset.mul_sum, hfh]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The inner product of the differential of a function with itself is not negative. -/
theorem gradInner_self_nonneg (f : M → ℝ) (x : M) : 0 ≤ gradInner g f f x :=
  Coord.gradInner_self_nonneg (isMetricOn_chartMetric g (chart_mem_atlas _ x))
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)) _

/-- The inner product of the differential of a multiple of a square plus a constant. -/
theorem gradInner_mul_sq_add {ψ : M → ℝ} (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ) (a d : ℝ) (x : M) :
    gradInner g (fun z => a * (ψ z ^ 2 + d)) (fun z => a * (ψ z ^ 2 + d)) x =
      (2 * a * ψ x) ^ 2 * gradInner g ψ ψ x := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hd : DifferentiableAt ℝ (ψ ∘ e.symm) (chartPt x) :=
    (contDiffAt_comp_symm le_rfl (chart_mem_atlas _ x) (mem_chart_source _ x)
      (hψ x)).differentiableAt (by simp)
  refine Coord.gradInner_of_pd_eq fun i => ?_
  show Coord.pd i (fun z => a * ((ψ ∘ e.symm) z ^ 2 + d)) (chartPt x) = _
  rw [Coord.pd_comp (φ := fun t => a * (t ^ 2 + d)) hd
    (((differentiableAt_id.pow 2).add_const d).const_mul a) i]
  congr 1
  rw [deriv_const_mul _ ((differentiableAt_fun_id.fun_pow 2).add_const d), deriv_add_const',
    deriv_pow_field]
  simp only [Function.comp_apply, chartPt, e,
    (chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv (mem_chart_source _ x), Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one]
  ring

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- **The entropy of a cutoff.** With `V` the volume of the balls about `x`, a cutoff `ψ` of the
ball of radius `s` with `|dψ| ≤ K / s`, a bound `A / s²` for the scalar curvature on that ball and
`V s ≤ L V (s / 2)` give a density of entropy at most
`log (V s / sⁿ) + L (4 K² + A + 3) + log 2 - n / 2 log (4π) - n` at the scale `s²`. -/
theorem exists_entropy_le_of_cutoff (x : M) {K A L s : ℝ} (hs : 0 < s) (hA : 0 ≤ A) (hL : 0 ≤ L)
    {ψ : M → ℝ} (hψ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ψ) (h0 : ∀ y, 0 ≤ ψ y) (h1 : ∀ y, ψ y ≤ 1)
    (hone : ∀ y ∈ Riemannian.ball g x (s / 2), ψ y = 1)
    (hzero : ∀ y ∉ Riemannian.ball g x s, ψ y = 0)
    (hgrad : ∀ y, gradInner g ψ ψ y ≤ (K / s) ^ 2)
    (hscal : ∀ y ∈ Riemannian.ball g x s, |scal g y| ≤ A / s ^ 2)
    (hvol : (Riemannian.volumeMeasure g).real (Riemannian.ball g x s) ≤
      L * (Riemannian.volumeMeasure g).real (Riemannian.ball g x (s / 2))) :
    ∃ φ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ ∧ (∀ y, 0 < φ y) ∧
      ∫ y, φ y ∂(Riemannian.volumeMeasure g) = 1 ∧
      entropy g (s ^ 2) φ ≤
        Real.log ((Riemannian.volumeMeasure g).real (Riemannian.ball g x s) / s ^ n) +
          (L * (4 * K ^ 2 + A + 3) + Real.log 2 - (n : ℝ) / 2 * Real.log (4 * Real.pi) - n) := by
  set μ := Riemannian.volumeMeasure g
  have : IsFiniteMeasure μ := isFiniteMeasure_volumeMeasure g
  have hint : ∀ {F : M → ℝ}, Continuous F → Integrable F μ := fun hF =>
    integrableOn_univ.1 (hF.continuousOn.integrableOn_compact isCompact_univ)
  set B := Riemannian.ball g x s
  set B₂ := Riemannian.ball g x (s / 2)
  have hB : MeasurableSet B := measurableSet_ball g x s
  have hB₂ : MeasurableSet B₂ := measurableSet_ball g x _
  have hVpos : ∀ {r : ℝ}, 0 < r → 0 < μ.real (Riemannian.ball g x r) := fun hr =>
    ENNReal.toReal_pos (volumeMeasure_pos_of_isOpen g (isOpen_ball g x _)
      ⟨x, mem_ball_self g x hr⟩).ne' (measure_ne_top μ _)
  have hV : 0 < μ.real B := hVpos hs
  have hV₂ : 0 < μ.real B₂ := hVpos (half_pos hs)
  obtain ⟨d, hd, hd1, hd2, hd3⟩ : ∃ d : ℝ, 0 < d ∧ d * μ.real univ ≤ μ.real B ∧
      |d * Real.log d| * μ.real univ ≤ μ.real B ∧
      d * (s ^ 2 * ∫ y, |scal g y| ∂μ) ≤ μ.real B := by
    have e1 : Tendsto (fun d : ℝ => d * μ.real univ) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id'.fun_mul continuous_const).tendsto (0 : ℝ)
    have e2 : Tendsto (fun d : ℝ => |d * Real.log d| * μ.real univ) (𝓝 0) (𝓝 0) := by
      simpa using (Real.continuous_mul_log.abs.fun_mul continuous_const).tendsto (0 : ℝ)
    have e3 : Tendsto (fun d : ℝ => d * (s ^ 2 * ∫ y, |scal g y| ∂μ)) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id'.fun_mul continuous_const).tendsto (0 : ℝ)
    obtain ⟨d, ⟨hd1, hd2, hd3⟩, hd⟩ := ((eventually_nhdsWithin_of_eventually_nhds
      ((e1.eventually_le_const hV).and ((e2.eventually_le_const hV).and
        (e3.eventually_le_const hV)))).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨d, hd, hd1, hd2, hd3⟩
  set η : M → ℝ := fun y => ψ y ^ 2 + d
  have hη : ∀ y, 0 < η y := fun y => add_pos_of_nonneg_of_pos (sq_nonneg _) hd
  have hηs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ η :=
    ((contDiff_id.pow 2).add (contDiff_const (c := d))).contMDiff.comp hψ
  set Z := ∫ y, η y ∂μ
  have hZle : μ.real B₂ ≤ Z := by
    rw [← integral_indicator_one hB₂]
    refine integral_mono ((integrable_const 1).indicator hB₂) (hint hηs.continuous) fun y => ?_
    by_cases hy : y ∈ B₂
    · simp only [indicator_of_mem hy, Pi.one_apply, η, hone y hy]
      linarith
    · simpa [indicator_of_notMem hy] using (hη y).le
  have hZ : 0 < Z := hV₂.trans_le hZle
  have hZge : Z ≤ 2 * μ.real B := by
    have h : Z ≤ ∫ y, (B.indicator (fun _ => (1 : ℝ)) y + d) ∂μ := by
      refine integral_mono (hint hηs.continuous)
        (((integrable_const 1).indicator hB).add (integrable_const d)) fun y => ?_
      by_cases hy : y ∈ B
      · simp only [indicator_of_mem hy, η, add_le_add_iff_right]
        exact pow_le_one₀ (h0 y) (h1 y)
      · simp [indicator_of_notMem hy, η, hzero y hy]
    refine h.trans ?_
    rw [integral_add ((integrable_const 1).indicator hB) (integrable_const d),
      integral_indicator_const _ hB, integral_const, smul_eq_mul, smul_eq_mul, mul_one]
    linarith
  set φ : M → ℝ := fun y => Z⁻¹ * η y
  refine ⟨φ, ((contDiff_const (c := Z⁻¹)).mul contDiff_id).contMDiff.comp hηs, fun y => mul_pos (inv_pos.2 hZ) (hη y), ?_, ?_⟩
  · simp only [φ, integral_const_mul]
    exact inv_mul_cancel₀ hZ.ne'
  set c₀ := (n : ℝ) / 2 * Real.log (4 * Real.pi * s ^ 2) + n
  set N : M → ℝ := fun y =>
    s ^ 2 * (4 * ψ y ^ 2 * gradInner g ψ ψ y / η y + scal g y * η y) + Real.negMulLog (η y)
  have hNc : Continuous N := (continuous_const.mul
    ((((continuous_const.mul (hψ.continuous.pow 2)).mul
      (contMDiff_gradInner g hψ hψ).continuous).div hηs.continuous fun y => (hη y).ne').add
      ((contMDiff_scal g).continuous.mul hηs.continuous))).add
    (Real.continuous_negMulLog.comp hηs.continuous)
  have hden : ∀ y, entropyDensity g (s ^ 2) φ y =
      Z⁻¹ * N y + Z⁻¹ * (Real.log Z - c₀) * η y := fun y => by
    have hg : gradInner g φ φ y = (2 * Z⁻¹ * ψ y) ^ 2 * gradInner g ψ ψ y :=
      gradInner_mul_sq_add g hψ Z⁻¹ d y
    simp only [entropyDensity, hg, φ, N, c₀, Real.negMulLog,
      Real.log_mul (inv_ne_zero hZ.ne') (hη y).ne', Real.log_inv]
    have := (hη y).ne'
    field_simp
    ring
  have hN : ∀ y, N y ≤ B.indicator (fun _ => 4 * K ^ 2 + A + 1) y +
      (d * (s ^ 2 * |scal g y|) + |d * Real.log d|) := fun y => by
    have habs := le_abs_self (scal g y)
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      have hP : s ^ 2 * (4 * ψ y ^ 2 * gradInner g ψ ψ y / η y) ≤ 4 * K ^ 2 := by
        have hq : ψ y ^ 2 * gradInner g ψ ψ y / η y ≤ (K / s) ^ 2 :=
          (div_le_of_le_mul₀ (hη y).le (gradInner_self_nonneg g ψ y) (by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd.le)
              (gradInner_self_nonneg g ψ y))).trans (hgrad y)
        rw [div_pow, le_div_iff₀ (pow_pos hs 2)] at hq
        linarith [show s ^ 2 * (4 * ψ y ^ 2 * gradInner g ψ ψ y / η y) =
          4 * (ψ y ^ 2 * gradInner g ψ ψ y / η y * s ^ 2) by ring]
      have hR : s ^ 2 * (scal g y * η y) ≤ A + d * (s ^ 2 * |scal g y|) := by
        have hA' : s ^ 2 * |scal g y| ≤ A := by
          have h := hscal y hy
          rw [le_div_iff₀ (pow_pos hs 2)] at h
          linarith
        calc s ^ 2 * (scal g y * η y) ≤ s ^ 2 * (|scal g y| * η y) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right habs (hη y).le) (sq_nonneg s)
          _ = ψ y ^ 2 * (s ^ 2 * |scal g y|) + d * (s ^ 2 * |scal g y|) := by
              simp only [η]
              ring
          _ ≤ A + d * (s ^ 2 * |scal g y|) := by
              linarith [mul_le_of_le_one_left (mul_nonneg (sq_nonneg s) (abs_nonneg (scal g y)))
                (pow_le_one₀ (h0 y) (h1 y) (n := 2))]
      have hlog : Real.negMulLog (η y) ≤ 1 := by
        have h := Real.negMulLog_le_one_sub_self (hη y).le
        linarith [hη y]
      simp only [N, mul_add]
      linarith [abs_nonneg (d * Real.log d)]
    · rw [indicator_of_notMem hy]
      simp only [N, η, hzero y hy, Real.negMulLog]
      norm_num
      have h2 : s ^ 2 * (scal g y * d) ≤ d * (s ^ 2 * |scal g y|) := by
        have := mul_le_mul_of_nonneg_left habs (mul_nonneg hd.le (sq_nonneg s))
        linarith
      linarith [neg_le_abs (d * Real.log d), abs_mul d (Real.log d)]
  have hi₁ : Integrable (B.indicator fun _ => 4 * K ^ 2 + A + 1) μ :=
    (integrable_const _).indicator hB
  have hi₂ : Integrable (fun y => d * (s ^ 2 * |scal g y|)) μ :=
    ((hint (contMDiff_scal g).continuous.abs).const_mul _).const_mul _
  have hNint : ∫ y, N y ∂μ ≤ (4 * K ^ 2 + A + 3) * μ.real B := by
    refine (integral_mono (hint hNc) (hi₁.add (hi₂.add (integrable_const _))) hN).trans ?_
    rw [integral_add' hi₁ (hi₂.add (integrable_const _)), integral_add' hi₂ (integrable_const _),
      integral_indicator_const _ hB, integral_const, integral_const_mul, integral_const_mul,
      smul_eq_mul, smul_eq_mul]
    linarith
  have hW : entropy g (s ^ 2) φ = Z⁻¹ * (∫ y, N y ∂μ) + (Real.log Z - c₀) := by
    simp only [entropy, hden]
    rw [integral_add ((hint hNc).const_mul _) ((hint hηs.continuous).const_mul _),
      integral_const_mul, integral_const_mul, mul_comm Z⁻¹ (Real.log Z - c₀), mul_assoc,
      inv_mul_cancel₀ hZ.ne', mul_one]
  have hfirst : Z⁻¹ * (∫ y, N y ∂μ) ≤ L * (4 * K ^ 2 + A + 3) := by
    rw [inv_mul_le_iff₀ hZ]
    refine hNint.trans ?_
    calc (4 * K ^ 2 + A + 3) * μ.real B ≤ (4 * K ^ 2 + A + 3) * (L * μ.real B₂) := by gcongr
      _ ≤ (4 * K ^ 2 + A + 3) * (L * Z) := by gcongr
      _ = Z * (L * (4 * K ^ 2 + A + 3)) := by ring
  have hlogZ : Real.log Z ≤ Real.log 2 + Real.log (μ.real B) := by
    rw [← Real.log_mul two_ne_zero hV.ne']
    exact Real.log_le_log hZ hZge
  have hc₀ : c₀ = (n : ℝ) / 2 * Real.log (4 * Real.pi) + n * Real.log s + n := by
    simp only [c₀]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [hW, hc₀, Real.log_div hV.ne' (pow_pos hs n).ne', Real.log_pow]
  linarith

end Global

end Riemannian
