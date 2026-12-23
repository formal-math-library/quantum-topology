/-
One-forms of bounded curvature on a ball and their integrals along segments.
-/
import Canon.Lemmas.Analysis.AveragedPoincare
import Canon.Lemmas.EmbeddedContact.ThickCurve.VortexSection
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# One-forms of bounded curvature

The integrals of a one-form along the segments from a point are a primitive of the form, up to its
curvature and the distance from the point. They depend on both ends in a Lipschitz way. If for a
sequence of one-forms these integrals converge to the differences of a function, then the forms are
nearly the derivatives of functions near it: a partition of unity in small balls combines the
integrals from the centres.

## Main results

* `SeibergWitten.VortexPosition.abs_fderiv_conePrimitive_sub_le`,
  `SeibergWitten.VortexPosition.abs_conePrimitive_sub_le`: the integrals along segments.
* `SeibergWitten.VortexPosition.eventually_exists_abs_add_fderiv_le`: functions with nearly the
  given derivatives.
-/

open EmbeddedContact Filter Metric Set
open AveragedPoincare (conePrimitive)
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexPosition

section Primitive

variable {a : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {K : ℝ} {p q : ℂ × ℂ}

/-- The cone primitive of a one-form is a primitive up to the curvature. -/
theorem abs_fderiv_conePrimitive_sub_le (ha : ContDiffOn ℝ ∞ a (ball 0 2))
    (hK : ∀ p ∈ ball (0 : ℂ × ℂ) 2, ∀ x y, |connectionCurvature a p x y| ≤ K * ‖x‖ * ‖y‖)
    (hp : p ∈ ball (0 : ℂ × ℂ) 2) (hq : q ∈ ball (0 : ℂ × ℂ) 2) (x : ℂ × ℂ) :
    |fderiv ℝ (conePrimitive a p) q x - a q x| ≤ K * ‖x‖ * ‖q - p‖ := by
  rw [AveragedPoincare.fderiv_conePrimitive_sub isOpen_ball (convex_ball 0 2) ha hp hq]
  have h1 (s : ℝ) (hs : s ∈ uIoc (0 : ℝ) 1) :
      ‖s • AveragedPoincare.curl a (p + s • (q - p)) x (q - p)‖ ≤ K * ‖x‖ * ‖q - p‖ := by
    rw [uIoc_of_le zero_le_one] at hs
    have h2 := hK _ (AveragedPoincare.segment_mem (convex_ball 0 2) hp hq
      (Ioc_subset_Icc_self hs)) x (q - p)
    rw [norm_smul, Real.norm_of_nonneg hs.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans h2
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const h1

/-- The cone primitive changes its sign if the ends are exchanged. -/
private theorem conePrimitive_comm (a : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (p q : ℂ × ℂ) :
    conePrimitive a p q = -conePrimitive a q p := by
  have h1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun s : ℝ => a (q + s • (p - q)) (p - q)) 1
  rw [sub_self, sub_zero] at h1
  rw [conePrimitive, conePrimitive, ← h1, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [← map_neg, neg_sub, show q + (1 - s) • (p - q) = p + s • (q - p) by module]

/-- The cone primitive of a bounded one-form with bounded curvature is Lipschitz in both ends. -/
theorem abs_conePrimitive_sub_le (ha : ContDiffOn ℝ ∞ a (ball 0 2))
    (hK : ∀ p ∈ ball (0 : ℂ × ℂ) 2, ∀ x, |a p x| ≤ K * ‖x‖ ∧
      ∀ y, |connectionCurvature a p x y| ≤ K * ‖x‖ * ‖y‖)
    {p' q' : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) 2) (hq : q ∈ ball (0 : ℂ × ℂ) 2)
    (hp' : p' ∈ ball (0 : ℂ × ℂ) 2) (hq' : q' ∈ ball (0 : ℂ × ℂ) 2) :
    |conePrimitive a p q - conePrimitive a p' q'| ≤ 5 * K * ‖p - p'‖ + 5 * K * ‖q - q'‖ := by
  have hK0 : 0 ≤ K := by
    have h1 := (hK 0 (mem_ball_self two_pos) (1, 1)).1
    have h2 : ‖((1 : ℂ), (1 : ℂ))‖ = 1 := by simp
    rw [h2, mul_one] at h1
    exact (abs_nonneg _).trans h1
  have key {c x y : ℂ × ℂ} (hc : c ∈ ball (0 : ℂ × ℂ) 2) (hx : x ∈ ball (0 : ℂ × ℂ) 2)
      (hy : y ∈ ball (0 : ℂ × ℂ) 2) :
      |conePrimitive a c x - conePrimitive a c y| ≤ 5 * K * ‖x - y‖ := by
    have hd := AveragedPoincare.contDiffOn_conePrimitive isOpen_ball (convex_ball 0 2) ha hc
    refine (convex_ball (0 : ℂ × ℂ) 2).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hd.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
      (fun z hz => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_) hy hx
    have h1 := abs_fderiv_conePrimitive_sub_le ha (fun p hp x y => (hK p hp x).2 y) hc hz v
    have h2 := (hK z hz v).1
    have h3 : ‖z - c‖ ≤ 4 := by
      have := norm_sub_le z c
      linarith [mem_ball_zero_iff.1 hz, mem_ball_zero_iff.1 hc]
    have h4 : K * ‖v‖ * ‖z - c‖ ≤ K * ‖v‖ * 4 := by gcongr
    rw [← sub_add_cancel (fderiv ℝ (conePrimitive a c) z v) (a z v)]
    exact (norm_add_le _ _).trans (by rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith)
  have h1 := key hp' hq hq'
  have h2 := key hq hp hp'
  rw [conePrimitive_comm a q p, conePrimitive_comm a q p', neg_sub_neg, abs_sub_comm] at h2
  exact (abs_sub_le _ (conePrimitive a p' q) _).trans (add_le_add h2 h1)

end Primitive

/-- **Finite partitions of unity** of the unit ball in small balls. -/
private theorem exists_partition {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (t : Finset (ℂ × ℂ)) (χ : t → ℂ × ℂ → ℝ) (M : ℝ), 0 ≤ M ∧
      (∀ c : t, c.1 ∈ ball 0 1 ∧ ContDiff ℝ ∞ (χ c) ∧
        ∀ q, 0 ≤ χ c q ∧ (χ c q ≠ 0 → ‖q - c‖ ≤ ρ)) ∧
      (∀ q x, ∑ c, |fderiv ℝ (χ c) q x| ≤ M * ‖x‖) ∧
      ∀ q ∈ ball (0 : ℂ × ℂ) 1, ∑ c, χ c q = 1 := by
  obtain ⟨t, hts, htf, ht⟩ := finite_approx_of_totallyBounded
    ((isCompact_closedBall (0 : ℂ × ℂ) 1).totallyBounded.subset ball_subset_closedBall)
    (ρ / 2) (by positivity)
  lift t to Finset (ℂ × ℂ) using htf
  have hcov : closedBall (0 : ℂ × ℂ) 1 ⊆ ⋃ c : t, ball (c : ℂ × ℂ) ρ := by
    intro q hq
    rw [← closure_ball 0 one_ne_zero] at hq
    obtain ⟨p, hp, hpq⟩ := Metric.mem_closure_iff.1 hq (ρ / 2) (by positivity)
    obtain ⟨c, hc, hpc⟩ := mem_iUnion₂.1 (ht hp)
    exact mem_iUnion.2 ⟨⟨c, hc⟩, (dist_triangle _ p _).trans_lt (by
      rw [mem_ball] at hpc
      linarith)⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ × ℂ)
    isClosed_closedBall (fun c : t => ball (c : ℂ × ℂ) ρ) (fun _ => isOpen_ball) hcov
  have hs (c : t) : ContDiff ℝ ∞ (f c) := (f c).contMDiff.contDiff
  have hb (c : t) : ∃ C, ∀ q, ‖fderiv ℝ (f c) q‖ ≤ C :=
    ((hs c).continuous_fderiv (by simp)).bounded_above_of_compact_support
      (HasCompactSupport.fderiv ℝ ((isCompact_closedBall (c : ℂ × ℂ) ρ).of_isClosed_subset
        (isClosed_tsupport _) ((hf c).trans ball_subset_closedBall)))
  choose C hC using hb
  have hC0 (c : t) : 0 ≤ C c := (norm_nonneg _).trans (hC c 0)
  refine ⟨t, fun c => f c, ∑ c, C c, Finset.sum_nonneg fun c _ => hC0 c,
    fun c => ⟨hts c.2, hs c, fun q => ⟨f.nonneg c q, fun h => ?_⟩⟩, fun q x => ?_, fun q hq => ?_⟩
  · exact (mem_ball_iff_norm.1 (hf c (subset_tsupport _ h))).le
  · rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun c _ => (fderiv ℝ (f c) q).le_of_opNorm_le (hC c q) x
  · exact (finsum_eq_sum_of_fintype _).symm.trans (f.sum_eq_one (ball_subset_closedBall hq))

/-- **Functions with nearly the given derivatives**, if the one-forms have bounded curvature and
their integrals along segments converge to the differences of a function. -/
theorem eventually_exists_abs_add_fderiv_le {a : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {K : ℝ}
    {θ : ℂ × ℂ → ℝ} (ha : ∀ n, ContDiffOn ℝ ∞ (a n) (ball 0 2))
    (hK : ∀ n, ∀ p ∈ ball (0 : ℂ × ℂ) 2, ∀ x y,
      |connectionCurvature (a n) p x y| ≤ K * ‖x‖ * ‖y‖)
    (hlim : TendstoUniformlyOn (fun n (x : (ℂ × ℂ) × ℂ × ℂ) => conePrimitive (a n) x.1 x.2)
      (fun x => θ x.1 - θ x.2) atTop (ball 0 1 ×ˢ ball 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ u : ℂ × ℂ → ℝ, ContDiffOn ℝ ∞ u (ball 0 1) ∧ ∀ q ∈ ball (0 : ℂ × ℂ) 1,
      |u q - θ q| ≤ ε ∧ ∀ x, |a n q x + fderiv ℝ u q x| ≤ ε * ‖x‖ := by
  have hK0 : 0 ≤ K := by
    have h1 := (abs_nonneg _).trans (hK 0 0 (mem_ball_self two_pos) (1, 1) (1, 1))
    have h2 : ‖((1 : ℂ), (1 : ℂ))‖ = 1 := by simp
    rwa [h2, mul_one, mul_one] at h1
  obtain ⟨t, χ, M, hM, hχ, hχd, hχ1⟩ := exists_partition (ρ := ε / (2 * (K + 1))) (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hlim (min ε (ε / (2 * (M + 1)))) (by positivity)]
    with n hn
  have hB {q : ℂ × ℂ} (hq : q ∈ ball (0 : ℂ × ℂ) 1) : q ∈ ball (0 : ℂ × ℂ) 2 :=
    ball_subset_ball one_le_two hq
  let u (q : ℂ × ℂ) : ℝ := ∑ c, χ c q * (θ c - conePrimitive (a n) c q)
  have hL (c : t) : ContDiffOn ℝ ∞ (conePrimitive (a n) c) (ball 0 2) :=
    AveragedPoincare.contDiffOn_conePrimitive isOpen_ball (convex_ball 0 2) (ha n) (hB (hχ c).1)
  have hn' (c : t) (q : ℂ × ℂ) (hq : q ∈ ball (0 : ℂ × ℂ) 1) :
      |θ c - θ q - conePrimitive (a n) c q| ≤ min ε (ε / (2 * (M + 1))) :=
    (hn (c, q) ⟨(hχ c).1, hq⟩).le
  refine ⟨u, ContDiffOn.sum fun c _ => (hχ c).2.1.contDiffOn.mul
    (contDiffOn_const.sub ((hL c).mono fun q => hB)), fun q hq => ⟨?_, fun x => ?_⟩⟩
  · have h1 : u q - θ q = ∑ c, χ c q * (θ c - θ q - conePrimitive (a n) c q) := by
      simp only [u, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hχ1 q hq, one_mul]
      ring
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← one_mul ε, ← hχ1 q hq, Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [abs_mul, abs_of_nonneg ((hχ c).2.2 q).1]
    exact mul_le_mul_of_nonneg_left ((hn' c q hq).trans (min_le_left _ _)) ((hχ c).2.2 q).1
  · have hu : HasFDerivAt u (∑ c, (χ c q • -fderiv ℝ (conePrimitive (a n) c) q +
        (θ c - conePrimitive (a n) c q) • fderiv ℝ (χ c) q)) q :=
      HasFDerivAt.fun_sum fun c _ => ((hχ c).2.1.differentiable (by simp) q).hasFDerivAt.mul
        ((((hL c).contDiffAt (isOpen_ball.mem_nhds (hB hq))).differentiableAt
          (by simp)).hasFDerivAt.const_sub _)
    have h0 : ∑ c, fderiv ℝ (χ c) q x = 0 := by
      have h1 : HasFDerivAt (fun q => ∑ c, χ c q) (∑ c, fderiv ℝ (χ c) q) q :=
        HasFDerivAt.fun_sum fun c _ => ((hχ c).2.1.differentiable (by simp) q).hasFDerivAt
      have h2 : (fun q => ∑ c, χ c q) =ᶠ[𝓝 q] fun _ => 1 := by
        filter_upwards [isOpen_ball.mem_nhds hq] with y hy using hχ1 y hy
      have h3 := congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ => L x)
        (h1.unique ((hasFDerivAt_const (1 : ℝ) q).congr_of_eventuallyEq h2))
      simpa using h3
    have h1 : a n q x + fderiv ℝ u q x =
        ∑ c, χ c q * (a n q x - fderiv ℝ (conePrimitive (a n) c) q x) +
          ∑ c : t, (θ c - θ q - conePrimitive (a n) c q) * fderiv ℝ (χ c) q x := by
      rw [hu.fderiv]
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hχ1 q hq, one_mul,
        ← Finset.mul_sum, h0, mul_zero, sub_zero]
      simp only [sum_apply, add_apply, smul_apply, neg_apply, smul_eq_mul, mul_neg, sub_mul,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
      ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    have h2 : |∑ c, χ c q * (a n q x - fderiv ℝ (conePrimitive (a n) c) q x)| ≤ ε / 2 * ‖x‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← one_mul (ε / 2 * ‖x‖), ← hχ1 q hq, Finset.sum_mul]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [abs_mul, abs_of_nonneg ((hχ c).2.2 q).1]
      rcases eq_or_ne (χ c q) 0 with hc | hc
      · simp [hc]
      refine mul_le_mul_of_nonneg_left ?_ ((hχ c).2.2 q).1
      rw [abs_sub_comm]
      refine (abs_fderiv_conePrimitive_sub_le (ha n) (hK n) (hB (hχ c).1) (hB hq) x).trans ?_
      have h4 := ((hχ c).2.2 q).2 hc
      have h5 : K * (ε / (2 * (K + 1))) ≤ ε / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
      calc K * ‖x‖ * ‖q - c‖ ≤ K * ‖x‖ * (ε / (2 * (K + 1))) := by gcongr
        _ = K * (ε / (2 * (K + 1))) * ‖x‖ := by ring
        _ ≤ ε / 2 * ‖x‖ := by gcongr
    have h3 : |∑ c : t, (θ c - θ q - conePrimitive (a n) c q) * fderiv ℝ (χ c) q x| ≤
        ε / 2 * ‖x‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h5 : ε / (2 * (M + 1)) * M ≤ ε / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
      calc ∑ c : t, |(θ c - θ q - conePrimitive (a n) c q) * fderiv ℝ (χ c) q x| ≤
          ∑ c : t, ε / (2 * (M + 1)) * |fderiv ℝ (χ c) q x| := Finset.sum_le_sum fun c _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right ((hn' c q hq).trans (min_le_right _ _)) (abs_nonneg _)
        _ ≤ ε / (2 * (M + 1)) * (M * ‖x‖) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hχd q x) (by positivity)
        _ ≤ ε / 2 * ‖x‖ := by
            rw [← mul_assoc]
            gcongr
    linarith

end SeibergWitten.VortexPosition
