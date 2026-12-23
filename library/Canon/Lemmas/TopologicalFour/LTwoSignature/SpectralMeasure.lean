/-
The scalar spectral measure of a self-adjoint operator at finitely many vectors.
-/
import Canon.Lemmas.MeasureTheory.CompactMoments
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Scalar spectral measures

For a bounded self-adjoint operator `T` on a Hilbert space and finitely many vectors `e i`, the
functional `f ↦ ∑ ⟪e i, f(T) e i⟫` on the continuous functions on the spectrum is positive, so it
is the integral against a finite measure on the line that vanishes outside a bounded interval and
whose moments are the sums `∑ ⟪e i, T ^ n (e i)⟫`.  For a continuous `g ≥ 0` the mass of the set
where `g` is positive is `∑ ‖P (e i)‖ ^ 2`, for `P` the projection off the kernel of `g(T)`.
-/

open MeasureTheory Set Filter CompactlySupported
open scoped Topology

noncomputable section

namespace TopologicalFour.LTwo

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The value at a vector of a self-adjoint operator is real. -/
theorem inner_apply_self_eq_re {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) (v : H) :
    inner ℂ v (S v) = ((inner ℂ v (S v)).re : ℂ) :=
  Complex.conj_eq_iff_re.1 (by
    rw [inner_conj_symm]
    exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hS) v v)) |>.symm

variable {ι : Type*} [Fintype ι] {T : H →L[ℂ] H}

/-- The functional `f ↦ ∑ re ⟪e i, f(T) e i⟫` on the continuous functions on the spectrum of a
self-adjoint operator `T`, for vectors `e i`. -/
def spectralFunctional (hT : IsSelfAdjoint T) (e : ι → H) :
    C_c(spectrum ℝ T, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f => ∑ i, (inner ℂ (e i) (cfcHom hT (f : C(spectrum ℝ T, ℝ)) (e i))).re
      map_add' := fun f g => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Complex.add_re, ← inner_add_right, ← add_apply, ← map_add]
        rfl
      map_smul' := fun c f => by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (((c • f : C_c(spectrum ℝ T, ℝ))) : C(spectrum ℝ T, ℝ)) =
            c • (f : C(spectrum ℝ T, ℝ)) from rfl, map_smul, smul_apply,
          ← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul] }
    fun f hf => Finset.sum_nonneg fun i _ => by
      let g : C(spectrum ℝ T, ℝ) := ⟨fun x => Real.sqrt (f x), by fun_prop⟩
      have hg : (f : C(spectrum ℝ T, ℝ)) = star g * g := by
        ext x
        simp [g, Real.mul_self_sqrt (hf x)]
      rw [hg, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint,
        mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      exact le_of_le_of_eq (sq_nonneg ‖cfcHom hT g (e i)‖) (by norm_cast)

/-- A self-adjoint operator and finitely many vectors have a finite measure on the line, vanishing
outside a bounded interval, against which every continuous function integrates to the sum of the
values of its calculus at the vectors. -/
theorem exists_spectralMeasure (hT : IsSelfAdjoint T) (e : ι → H) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∃ R : ℝ, μ (Icc (-R) R)ᶜ = 0) ∧
      ∀ g : ℝ → ℝ, Continuous g →
        ((∫ x, g x ∂μ : ℝ) : ℂ) = ∑ i, inner ℂ (e i) (cfc g T (e i)) := by
  have : CompactSpace (spectrum ℝ T) :=
    isCompact_iff_compactSpace.1 (ContinuousFunctionalCalculus.isCompact_spectrum T)
  set ν := RealRMK.rieszMeasure (spectralFunctional hT e)
  have : IsFiniteMeasure ν := ⟨IsCompact.measure_lt_top isCompact_univ⟩
  obtain ⟨R, hR⟩ := (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) T).isBounded
    |>.subset_closedBall 0
  refine ⟨ν.map Subtype.val, inferInstance, ⟨R, ?_⟩, fun g hg => ?_⟩
  · rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc.compl]
    refine measure_mono_null (fun x hx => hx ?_) measure_empty
    simpa [Real.closedBall_eq_Icc] using hR x.2
  · let p : C(spectrum ℝ T, ℝ) := ⟨fun x => g x, by fun_prop⟩
    let f : C_c(spectrum ℝ T, ℝ) := ⟨p, HasCompactSupport.of_compactSpace _⟩
    rw [integral_map measurable_subtype_coe.aemeasurable hg.aestronglyMeasurable]
    rw [show (fun x : spectrum ℝ T => g x) = f from rfl,
      RealRMK.integral_rieszMeasure (spectralFunctional hT e) f]
    show ((∑ i, (inner ℂ (e i) (cfcHom hT p (e i))).re : ℝ) : ℂ) = _
    have hp : cfc g T = cfcHom hT p := cfc_apply g T
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← hp]; exact (inner_apply_self_eq_re (cfc_predicate g T) (e i)).symm

/-- A self-adjoint operator and finitely many vectors have a finite measure on the line, vanishing
outside a bounded interval, whose moments are the values of the powers at the vectors. -/
theorem exists_moments_eq (hT : IsSelfAdjoint T) (e : ι → H) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∃ R : ℝ, μ (Icc (-R) R)ᶜ = 0) ∧
      ∀ n : ℕ, ((∫ x, x ^ n ∂μ : ℝ) : ℂ) = ∑ i, inner ℂ (e i) ((T ^ n) (e i)) := by
  obtain ⟨μ, hμ, hR, hint⟩ := exists_spectralMeasure hT e
  refine ⟨μ, hμ, hR, fun n => ?_⟩
  rw [hint _ (continuous_pow n), cfc_pow_id (R := ℝ) T n]

/-- A measure with compact support and the moments of a self-adjoint operator at finitely many
vectors gives the integrals of the continuous functional calculus. -/
theorem integral_eq_sum_inner_cfc (hT : IsSelfAdjoint T) (e : ι → H) {μ : Measure ℝ}
    [IsFiniteMeasure μ] {R : ℝ} (hR : μ (Icc (-R) R)ᶜ = 0)
    (h : ∀ n : ℕ, ((∫ x, x ^ n ∂μ : ℝ) : ℂ) = ∑ i, inner ℂ (e i) ((T ^ n) (e i)))
    {g : ℝ → ℝ} (hg : Continuous g) :
    ((∫ x, g x ∂μ : ℝ) : ℂ) = ∑ i, inner ℂ (e i) (cfc g T (e i)) := by
  obtain ⟨ν, hν, ⟨S, hS⟩, hint⟩ := exists_spectralMeasure hT e
  have hμν : μ = ν := Measure.ext_of_moments hR hS fun n => Complex.ofReal_injective <| by
    rw [h, hint _ (continuous_pow n), cfc_pow_id (R := ℝ) T n]
  exact hμν ▸ hint g hg

/-- For a continuous `g ≥ 0` the functions `min 1 (n g)` of a self-adjoint `T` converge at every
vector to the projection off the kernel of `g(T)`. -/
theorem tendsto_cfc_min_one (hT : IsSelfAdjoint T) {g : ℝ → ℝ} (hg : Continuous g)
    (hg₀ : ∀ x, 0 ≤ g x) (v : H) :
    Tendsto (fun n : ℕ => cfc (fun x => min 1 ((n : ℝ) * g x)) T v) atTop
      (𝓝 ((LinearMap.ker (cfc g T).toLinearMap)ᗮ.starProjection v)) := by
  set K := LinearMap.ker (cfc g T).toLinearMap with hKdef
  have : CompleteSpace K := (ContinuousLinearMap.isClosed_ker (cfc g T)).completeSpace_coe
  set F : ℕ → H →L[ℂ] H := fun n => cfc (fun x => min 1 ((n : ℝ) * g x)) T
  have hker : ∀ w ∈ K, ∀ n, F n w = 0 := by
    intro w hw n
    have hfac : (fun x => min 1 ((n : ℝ) * g x)) =
        fun x => (n : ℝ) / max 1 ((n : ℝ) * g x) * g x := by
      funext x
      rcases le_total ((n : ℝ) * g x) 1 with h | h
      · rw [min_eq_right h, max_eq_left h, div_one]
      · rw [min_eq_left h, max_eq_right h, div_mul_eq_mul_div, div_self]
        linarith
    have hc : Continuous fun x => (n : ℝ) / max 1 ((n : ℝ) * g x) :=
      continuous_const.div (by fun_prop) fun x => (lt_max_of_lt_left one_pos).ne'
    show cfc (fun x => min 1 ((n : ℝ) * g x)) T w = 0
    rw [hfac, cfc_mul _ g T hc.continuousOn hg.continuousOn, mul_apply_eq_comp,
      show cfc g T w = 0 from hw, map_zero]
  have hone : ∀ n, ‖F n‖ ≤ 1 := fun n => norm_cfc_le zero_le_one fun x _ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one
      (mul_nonneg n.cast_nonneg (hg₀ x)))]
    exact min_le_left _ _
  have hrange : ∀ w ∈ Kᗮ, Tendsto (fun n => F n w) atTop (𝓝 w) := by
    rw [hKdef, show LinearMap.ker (cfc g T).toLinearMap = (cfc g T).ker from rfl,
      ContinuousLinearMap.orthogonal_ker,
      show ContinuousLinearMap.adjoint (cfc g T) = cfc g T from (cfc_predicate g T :)]
    intro w hw
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨y, hy, hwy⟩ := Metric.mem_closure_iff.1 hw (ε / 4) (by linarith)
    obtain ⟨u, rfl⟩ := hy
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * ‖u‖ / ε + 1)
    refine ⟨N, fun n hn => ?_⟩
    have hn' : 4 * ‖u‖ / ε + 1 < n := hN.trans_le (by exact_mod_cast hn)
    have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn'
    have hdiff : ‖F n (cfc g T u) - cfc g T u‖ ≤ ε / 4 := by
      have : F n (cfc g T u) - cfc g T u =
          cfc (fun x => (min 1 ((n : ℝ) * g x) - 1) * g x) T u := by
        rw [cfc_mul _ g T (by fun_prop) hg.continuousOn, cfc_sub _ _ T, cfc_const_one ℝ T]
        rfl
      rw [this]
      refine (ContinuousLinearMap.le_opNorm _ u).trans ?_
      refine (mul_le_mul_of_nonneg_right (norm_cfc_le (c := 1 / (n : ℝ)) (by positivity)
        fun x _ => ?_) (norm_nonneg u)).trans ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg₀ x)]
        rcases le_total ((n : ℝ) * g x) 1 with h | h
        · rw [min_eq_right h, abs_sub_comm, abs_of_nonneg (by linarith), le_div_iff₀ hnpos]
          nlinarith [mul_nonneg hnpos.le (hg₀ x)]
        · rw [min_eq_left h, sub_self, abs_zero, zero_mul]
          positivity
      · rw [one_div, inv_mul_le_iff₀ hnpos]
        have := mul_lt_mul_of_pos_right hn' hε
        rw [add_mul, div_mul_cancel₀ _ hε.ne'] at this
        linarith
    have h1 : ‖F n (w - cfc g T u)‖ ≤ ‖w - cfc g T u‖ :=
      ((F n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hone n))
    rw [dist_eq_norm] at hwy ⊢
    calc ‖F n w - w‖
        = ‖(F n (w - cfc g T u)) + (F n (cfc g T u) - cfc g T u) - (w - cfc g T u)‖ := by
          rw [map_sub]; congr 1; abel
      _ ≤ ‖F n (w - cfc g T u)‖ + ‖F n (cfc g T u) - cfc g T u‖ + ‖w - cfc g T u‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ < ε := by
        simp only [ContinuousLinearMap.coe_coe] at hwy
        linarith
  refine (hrange _ (Kᗮ.starProjection_apply_mem v)).congr fun n => ?_
  conv_rhs => rw [← Submodule.starProjection_add_starProjection_orthogonal (K := K) v]
  rw [map_add, hker _ (K.starProjection_apply_mem v) n, zero_add]

/-- For a continuous `g ≥ 0`, a measure with compact support and the moments of a self-adjoint
operator gives the set where `g` is positive the sum of the squared norms of the projections of
the vectors off the kernel of `g(T)`. -/
theorem real_pos_eq_sum_norm_sq (hT : IsSelfAdjoint T) (e : ι → H) {μ : Measure ℝ}
    [IsFiniteMeasure μ] {R : ℝ} (hR : μ (Icc (-R) R)ᶜ = 0)
    (h : ∀ n : ℕ, ((∫ x, x ^ n ∂μ : ℝ) : ℂ) = ∑ i, inner ℂ (e i) ((T ^ n) (e i)))
    {g : ℝ → ℝ} (hg : Continuous g) (hg₀ : ∀ x, 0 ≤ g x) :
    μ.real {x | 0 < g x} =
      ∑ i, ‖(LinearMap.ker (cfc g T).toLinearMap)ᗮ.starProjection (e i)‖ ^ 2 := by
  set K := (LinearMap.ker (cfc g T).toLinearMap)ᗮ
  have hS : MeasurableSet {x | 0 < g x} := measurableSet_lt measurable_const hg.measurable
  have hlim : Tendsto (fun n : ℕ => ∫ x, min 1 ((n : ℝ) * g x) ∂μ) atTop
      (𝓝 (μ.real {x | 0 < g x})) := by
    rw [← integral_indicator_one hS]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (by fun_prop : Continuous _).aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one
        (mul_nonneg n.cast_nonneg (hg₀ x)))]
      exact min_le_left _ _
    · rcases (hg₀ x).eq_or_lt with hx | hx
      · simp [← hx]
      · rw [Set.indicator_of_mem (show x ∈ {x | 0 < g x} from hx)]
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / g x)
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [min_eq_left, Pi.one_apply]
        exact ((div_lt_iff₀ hx).1 (hN.trans_le (by exact_mod_cast hn))).le
  refine tendsto_nhds_unique hlim ?_
  have hre : ∀ n : ℕ, (∫ x, min 1 ((n : ℝ) * g x) ∂μ) =
      ∑ i, (inner ℂ (e i) (cfc (fun x => min 1 ((n : ℝ) * g x)) T (e i))).re := fun n => by
    rw [← Complex.re_sum, ← integral_eq_sum_inner_cfc hT e hR h (by fun_prop), Complex.ofReal_re]
  simp only [hre]
  refine tendsto_finsetSum _ fun i _ => ?_
  have hv : (inner ℂ (e i) (K.starProjection (e i))).re = ‖K.starProjection (e i)‖ ^ 2 := by
    rw [K.starProjection_apply, Submodule.coe_norm (K.orthogonalProjectionOnto (e i)) |>.symm,
      ← K.re_inner_starProjection_eq_normSq]
    exact inner_re_symm (𝕜 := ℂ) _ _
  rw [← hv]
  exact (Complex.continuous_re.tendsto _).comp
    (tendsto_const_nhds.inner (tendsto_cfc_min_one hT hg hg₀ (e i)))

end TopologicalFour.LTwo

end
