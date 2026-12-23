/-
The contour terms of the deformed Drinfeld tensor product as finite sums.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.ModeIntegral

/-!
# Integrals of a rational function against a rational series

The integrals of a rational function `N / G` against a rational series with other poles, around
the poles of the series, sum up to the value of a polynomial on the coefficients of the series: of
`N` times an inverse of `G` modulo the denominator of the series.

## Main results

* `StatementNotions.MeromorphicTensor.eventually_sum_circleIntegral_eq`
* `StatementNotions.MeromorphicTensor.eval_smul_value`
-/

noncomputable section

open Filter Topology Finset Polynomial
open scoped Real
open QuantumGroup.GTL

namespace StatementNotions.MeromorphicTensor

/-- **The integrals of a rational function against a rational series** around its poles. -/
theorem eventually_sum_circleIntegral_eq {M : Type*} [AddCommGroup M] [Module ℂ M] {c : ℕ → M}
    {P : Finset ℂ} {K : ℕ} (hc : IsAdapted c P K) (L : M →ₗ[ℂ] ℂ)
    {a : ℂ} (ha : a ≠ 0) {F : ℂ → ℂ} {G N u b : ℂ[X]} (hG : ∀ p ∈ P, G.eval p ≠ 0)
    (hF : ∀ z, G.eval z ≠ 0 → G.eval z * F (a * z) = N.eval z)
    (hu : u * G + b * polesPoly P K = 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑ p ∈ P, (2 * π * Complex.I)⁻¹ *
      (∮ z in C(a * p, ε), F z * L (RationalSeries.value c (z / a))) =
        a * L (evalSeq c (u * N)) := by
  have hev : ∀ (f : ℂ[X]) z, AnalyticAt ℂ (fun z => f.eval z) z := fun f z =>
    AnalyticOnNhd.eval_polynomial f z (Set.mem_univ z)
  have hFa : ∀ p ∈ P, AnalyticAt ℂ (fun z => F (a * z)) p := fun p hp => by
    refine ((hev N p).div (hev G p) (hG p hp)).congr ?_
    filter_upwards [(hev G p).continuousAt.eventually_ne (hG p hp)] with z hz
    rw [Pi.div_apply, div_eq_iff hz, ← hF z hz, mul_comm]
  have hFa' : ∀ p ∈ P, AnalyticAt ℂ F (a * p) := fun p hp => by
    have h : AnalyticAt ℂ (fun w => F (a * (w / a))) (a * p) :=
      (show AnalyticAt ℂ (fun z => F (a * z)) (a * p / a) by
        rw [mul_div_cancel_left₀ _ ha]; exact hFa p hp).comp (f := fun w => w / a) (by fun_prop)
    exact h.congr (.of_forall fun w => by simp only [mul_div_cancel₀ _ ha])
  have hjet : ∀ p ∈ P, ∀ n < K, jet (fun z => F (a * z)) p n = (taylor p (u * N)).coeff n := by
    intro p hp n hn
    obtain ⟨d, hd⟩ : (X - Polynomial.C p) ^ K ∣ polesPoly P K :=
      dvd_prod_of_mem (fun x => (X - Polynomial.C x) ^ K) hp
    have h1 := jet_eval_smul (u * N) (1 : ℂ) p n
    rw [smul_eq_mul, mul_one] at h1
    rw [← h1, ← sub_eq_zero, ← jet_sub (hFa p hp) (by simpa using hev (u * N) p)]
    refine (jet_congr ?_ n).trans (jet_pow_smul_eq_zero
      (((hFa p hp).mul (hev b p)).mul (hev d p)) hn)
    filter_upwards [(hev G p).continuousAt.eventually_ne (hG p hp)] with z hz
    have h2 := congrArg (eval z) hu
    rw [hd] at h2
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_one] at h2
    simp only [eval_mul, smul_eq_mul, mul_one, Pi.mul_apply]
    rw [← hF z hz]
    linear_combination (-F (a * z)) * h2
  have hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ P, ∀ q ∈ P, ∀ z ∈ Metric.sphere (a * p) ε, z ≠ a * q := by
    refine (P.eventually_all).2 fun p _ => (P.eventually_all).2 fun q _ => ?_
    rcases eq_or_ne q p with rfl | hq
    · filter_upwards [self_mem_nhdsWithin] with ε hε z hz
      exact Metric.ne_of_mem_sphere hz (ne_of_gt hε)
    · filter_upwards [Ioo_mem_nhdsGT (dist_pos.2 fun h => hq (mul_left_cancel₀ ha h))]
        with ε hε z hz e
      rw [Metric.mem_sphere, e] at hz
      exact hε.2.ne hz.symm
  filter_upwards [(P.eventually_all).2 fun p hp => (hc.map L).eventually_circleIntegral_value
    (ContinuousLinearMap.mul ℂ ℂ) ha hp (hFa' p hp), hne, self_mem_nhdsWithin] with ε hε hne hpos
  rw [map_evalSeq, (hc.map L).evalSeq_eq_sum, mul_sum]
  refine sum_congr rfl fun p hp => Eq.trans ?_ ((hε p hp).trans ?_)
  · refine congrArg _ (circleIntegral.integral_congr (le_of_lt hpos) fun z hz => ?_)
    have hz' : z / a ∉ P := fun hm => hne p hp _ hm z hz (by field_simp)
    simp only [ContinuousLinearMap.mul_apply', hc.value_eq hz', (hc.map L).value_eq hz',
      map_evalSeq]
  · rw [smul_eq_mul]
    refine congrArg _ (sum_congr rfl fun n hn => ?_)
    rw [hjet p hp n (mem_range.1 hn)]
    rfl

/-- The value of a rational series in terms of any of its denominators. -/
theorem eval_smul_value {M : Type*} [AddCommGroup M] [Module ℂ M] {c : ℕ → M} {g : ℂ[X]}
    (hg : LinearRecurrence.IsGeneratingPoly g c) {z : ℂ} (hz : g.eval z ≠ 0) :
    g.eval z • RationalSeries.value c z = RationalSeries.numerator c g z := by
  obtain ⟨P, K, hP, hpoles⟩ := exists_isAdapted ⟨g, fun h => hz (by rw [h, eval_zero]), hg⟩
  have hzP : z ∉ P := fun h => hz ((hpoles ▸ mem_coe.2 h : z ∈ RationalSeries.poles c) g hg)
  set R : ℂ[X] := g.sum fun k a => a • ∑ r ∈ range k, z ^ (k - 1 - r) • X ^ r with hR
  have hnum : RationalSeries.numerator c g z = evalSeq c R := by
    simp [RationalSeries.numerator, hR, Polynomial.sum, map_sum]
  have hgeom : R * (C z - X) = C (g.eval z) - g := by
    have h : ∀ k (a : ℂ), (a • ∑ r ∈ range k, z ^ (k - 1 - r) • (X : ℂ[X]) ^ r) * (C z - X) =
        C (a * z ^ k) - monomial k a := fun k a => by
      have := geom_sum₂_mul (X : ℂ[X]) (C z) k
      simp only [smul_eq_C_mul, map_mul, map_pow, ← C_mul_X_pow_eq_monomial,
        mul_comm (C z ^ _) (X ^ _)]
      linear_combination -C a * this
    conv_rhs => rw [g.as_sum_support, eval_finsetSum]
    simp only [hR, Polynomial.sum, sum_mul, h, sum_sub_distrib, map_sum, eval_monomial]
  rw [hP.value_eq hzP, hnum, ← hP.evalSeq_resolvent_mul hzP R, mul_assoc, mul_comm _ R, hgeom,
    mul_sub, map_sub, isGeneratingPoly_iff.1 hg, sub_zero, mul_comm, ← smul_eq_C_mul, map_smul]

end StatementNotions.MeromorphicTensor
