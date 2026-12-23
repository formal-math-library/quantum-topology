/-
Comparisons of distances under a lower bound of the sectional curvature.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.Scales
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.Toponogov
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Almost concavity of squared distances

Let the sectional curvature be at least `-k` on a ball.  Along a minimal segment in it the squared
distance from a point is then as concave as in the plane up to `k` times the fourth power of the
size (`Riemannian.isAlmostConcave_of_sectional_ge`).  Its excess over the value for a triangle of
no width grows at least linearly, whatever the size (`Riemannian.mul_excess_le`), so two rays from
one point stay apart in proportion to the distance from it (`Riemannian.mul_dist_rays_le`).
-/

open Set Filter Bundle Metric
open scoped Topology ContDiff Manifold ENNReal

namespace ConicalScale

/-- A function with a local minimum has nonnegative second derivative there. -/
theorem _root_.IsLocalMin.second_deriv_nonneg {f f' : ℝ → ℝ} {f₂ m : ℝ} (h : IsLocalMin f m)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : HasDerivAt f' f₂ m) : 0 ≤ f₂ := by
  have hderiv : deriv f = f' := funext fun t => (hf t).deriv
  by_contra hlt
  have hmax := isLocalMax_of_deriv_deriv_neg (f := f) (x₀ := m)
    (by rw [hderiv, hf'.deriv]; exact not_le.1 hlt) h.deriv_eq_zero (hf m).continuousAt
  have hconst : f =ᶠ[𝓝 m] fun _ => f m := by
    filter_upwards [h, hmax] with t h1 h2 using le_antisymm h2 h1
  have h1 : deriv f =ᶠ[𝓝 m] fun _ => (0 : ℝ) :=
    hconst.deriv.trans (Eventually.of_forall fun t => deriv_const t (f m))
  have h2 : deriv (deriv f) m = 0 := by rw [h1.deriv_eq, deriv_const]
  rw [hderiv, hf'.deriv] at h2
  exact hlt h2.ge

/-- The derivatives of `t e^{λ t}`. -/
theorem hasDerivAt_mul_exp (lam t : ℝ) :
    HasDerivAt (fun t => t * Real.exp (lam * t)) (Real.exp (lam * t) * (1 + lam * t)) t ∧
      HasDerivAt (fun t => Real.exp (lam * t) * (1 + lam * t))
        (lam * Real.exp (lam * t) * (2 + lam * t)) t := by
  constructor
  · exact ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_mul lam).exp).congr_deriv (by simp; ring)
  · exact (((hasDerivAt_id t).const_mul lam).exp.mul
      (((hasDerivAt_id t).const_mul lam).const_add 1)).congr_deriv (by simp; ring)

/-- A quadratic support less the comparison function that stays above its value at `m` forces the
first and second order conditions of a minimum there. -/
theorem support_conditions {φ : ℝ → ℝ} {a C lam m S A : ℝ}
    (hsup : ∀ᶠ t in 𝓝 m, φ t ≤ φ m + 2 * S * (t - m) + A * (t - m) ^ 2)
    (hmin : ∀ᶠ t in 𝓝 m, φ m - (a - m) ^ 2 - C * (m * Real.exp (lam * m)) ≤
      φ t - (a - t) ^ 2 - C * (t * Real.exp (lam * t))) :
    2 * S + 2 * (a - m) - C * (Real.exp (lam * m) * (1 + lam * m)) = 0 ∧
      0 ≤ 2 * A - 2 - C * (lam * Real.exp (lam * m) * (2 + lam * m)) := by
  set U : ℝ → ℝ := fun t => φ m + 2 * S * (t - m) + A * (t - m) ^ 2 - (a - t) ^ 2 -
    C * (t * Real.exp (lam * t))
  have hUmin : IsLocalMin U m := by
    filter_upwards [hsup, hmin] with t h1 h2
    simp only [U, sub_self, mul_zero, add_zero, zero_pow two_ne_zero]
    linarith
  set U' : ℝ → ℝ := fun t => 2 * S + 2 * A * (t - m) + 2 * (a - t) -
    C * (Real.exp (lam * t) * (1 + lam * t))
  have hU : ∀ t, HasDerivAt U (U' t) t := fun t =>
    ((((((hasDerivAt_id t).sub_const m).const_mul (2 * S)).const_add (φ m)).add
      ((((hasDerivAt_id t).sub_const m).pow 2).const_mul A)).sub
        (((hasDerivAt_id t).const_sub a).pow 2)).sub ((hasDerivAt_mul_exp lam t).1.const_mul C)
      |>.congr_deriv (by simp [U']; ring)
  have hU' : HasDerivAt U' (2 * A - 2 - C * (lam * Real.exp (lam * m) * (2 + lam * m))) m :=
    ((((((hasDerivAt_id m).sub_const m).const_mul (2 * A)).const_add (2 * S)).add
      (((hasDerivAt_id m).const_sub a).const_mul 2)).sub
        ((hasDerivAt_mul_exp lam m).2.const_mul C)).congr_deriv (by simp; ring)
  refine ⟨?_, hUmin.second_deriv_nonneg hU hU'⟩
  have := hUmin.hasDerivAt_eq_zero (hU m)
  simpa [U'] using this

/-- **Linear growth from support functions.** If `φ` has at each point supports with linear
coefficient `2 S` and quadratic `1 + k (φ - S²)`, its excess over `(a - s)²` is at least
`s e^{-λ r}/r` times that at `r`, for `λ = 2 k R + √(2 k)`. -/
theorem mul_excess_le_of_upperSupport {φ : ℝ → ℝ} {k a r R : ℝ} (hk : 0 < k) (hr : 0 < r)
    (haR : a ≤ R) (hrR : r ≤ R) (hφ : ContinuousOn φ (Icc 0 r)) (h0 : a ^ 2 ≤ φ 0)
    (hr0 : (a - r) ^ 2 ≤ φ r)
    (hsup : ∀ m ∈ Ioo 0 r, ∀ ε > 0, ∃ S : ℝ, ∀ᶠ t in 𝓝 m,
      φ t ≤ φ m + 2 * S * (t - m) + (1 + k * (φ m - S ^ 2) + ε) * (t - m) ^ 2)
    {s : ℝ} (hs : s ∈ Icc 0 r) :
    s / r * Real.exp (-((2 * k * R + √(2 * k)) * r)) * (φ r - (a - r) ^ 2) ≤
      φ s - (a - s) ^ 2 := by
  set lam := 2 * k * R + √(2 * k) with hlam
  have hR : 0 < R := hr.trans_le hrR
  have hlam0 : 0 < lam := by positivity
  set D := φ r - (a - r) ^ 2 with hD
  have hD0 : 0 ≤ D := sub_nonneg.2 hr0
  set C := D / r * Real.exp (-(lam * r)) with hC
  have hC0 : 0 ≤ C := mul_nonneg (div_nonneg hD0 hr.le) (Real.exp_pos _).le
  set w : ℝ → ℝ := fun t => φ t - (a - t) ^ 2 - C * (t * Real.exp (lam * t)) with hw
  suffices hmain : 0 ≤ w s by
    have h1 : s / r * Real.exp (-(lam * r)) * D ≤ C * (s * Real.exp (lam * s)) := by
      have h2 : C * (s * 1) ≤ C * (s * Real.exp (lam * s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.one_le_exp (mul_nonneg hlam0.le hs.1)) hs.1) hC0
      refine le_of_eq_of_le ?_ h2
      rw [hC]
      ring
    simp only [hw] at hmain
    linarith
  by_contra hneg
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨s, hs⟩
    (show ContinuousOn w (Icc 0 r) from (hφ.sub (by fun_prop)).sub (by fun_prop))
  have hwm : w m < 0 := (hmin hs).trans_lt (not_le.1 hneg)
  have hm' : m ∈ Ioo 0 r := by
    refine ⟨lt_of_le_of_ne hm.1 ?_, lt_of_le_of_ne hm.2 ?_⟩
    · rintro rfl
      simp only [hw, sub_zero, zero_mul, mul_zero] at hwm
      linarith
    · rintro rfl
      have he : C * (m * Real.exp (lam * m)) = D := by
        rw [hC, show D / m * Real.exp (-(lam * m)) * (m * Real.exp (lam * m)) =
          D / m * m * (Real.exp (-(lam * m)) * Real.exp (lam * m)) by ring, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, div_mul_cancel₀ _ hr.ne', mul_one]
      simp only [hw, he, hD] at hwm
      linarith
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, k * w m + ε < 0 :=
    ⟨-(k * w m) / 2, by linarith [mul_neg_of_pos_of_neg hk hwm],
      by linarith [mul_neg_of_pos_of_neg hk hwm]⟩
  obtain ⟨S, hS⟩ := hsup m hm' ε hε
  obtain ⟨hfirst, hsecond⟩ := support_conditions hS
    (show ∀ᶠ t in 𝓝 m, w m ≤ w t by
      filter_upwards [Icc_mem_nhds hm'.1 hm'.2] with t ht using hmin ht)
  set P := C * Real.exp (lam * m) with hP
  have hP0 : 0 ≤ P := mul_nonneg hC0 (Real.exp_pos _).le
  set Z := P * (1 + lam * m) with hZ
  have hZ0 : 0 ≤ Z := mul_nonneg hP0 (by linarith [mul_nonneg hlam0.le hm.1])
  have hS' : S = Z / 2 - (a - m) := by
    rw [hZ, hP]
    linarith
  have hfm : φ m - S ^ 2 = w m + P * m + (a - m) * Z - Z ^ 2 / 4 := by
    simp only [hw, hS', hP]
    ring
  have h7 : k * (φ m - S ^ 2) ≤ k * w m + k * (P * m + R * Z) := by
    rw [hfm, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hk.le
    have : (a - m) * Z ≤ R * Z := mul_le_mul_of_nonneg_right (by linarith [hm.1]) hZ0
    linarith [sq_nonneg Z]
  have h9 : P * (2 * k * (m + R * (1 + lam * m))) ≤ P * (lam * (2 + lam * m)) := by
    refine mul_le_mul_of_nonneg_left ?_ hP0
    have e1 : 2 * k * R ≤ lam := by linarith [Real.sqrt_nonneg (2 * k)]
    have e2 : 2 * k ≤ lam * (lam - 2 * k * R) := by
      rw [show lam - 2 * k * R = √(2 * k) by rw [hlam]; ring, hlam, add_mul,
        Real.mul_self_sqrt (by linarith)]
      exact le_add_of_nonneg_left (by positivity)
    linarith [mul_le_mul_of_nonneg_left e2 hm.1]
  have h10 : C * (lam * Real.exp (lam * m) * (2 + lam * m)) = P * (lam * (2 + lam * m)) := by
    rw [hP]; ring
  rw [h10] at hsecond
  rw [hZ] at h7
  linarith

/-- A point `z` with `d(x, z) + d(z, w) = d(x, w)` is on a minimal segment from `x` to `w`. -/
theorem exists_isometric_through {X : Type*} [MetricSpace X]
    (hseg : ∀ x y : X, ∃ η, LocalModels.IsSeg η x y) {x z w : X}
    (hz : dist x z + dist z w = dist x w) :
    ∃ σ : ℝ → X, σ 0 = x ∧ σ (dist x z) = z ∧ σ (dist x w) = w ∧
      ∀ s ∈ Icc 0 (dist x w), ∀ s' ∈ Icc 0 (dist x w), dist (σ s) (σ s') = |s - s'| := by
  obtain ⟨α, hα⟩ := hseg x z
  obtain ⟨β, hβ⟩ := hseg z w
  classical
  set L := dist x w with hL
  set s₀ := dist x z with hs₀
  have hs₀L : s₀ ≤ L := by linarith [dist_nonneg (x := z) (y := w)]
  set σ : ℝ → X := fun s => if s ≤ s₀ then α (s / s₀) else β ((s - s₀) / dist z w) with hσdef
  have hleft : ∀ s, 0 ≤ s → s ≤ s₀ → dist x (σ s) = s ∧ dist (σ s) z = s₀ - s := fun s h1 h2 => by
    rcases (dist_nonneg (x := x) (y := z)).eq_or_lt with h | h
    · obtain rfl : s = 0 := by linarith
      simp only [hσdef, h2, if_true, zero_div, hα.1, dist_self, true_and]
      linarith
    · change 0 < s₀ at h
      have hs : s / s₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg h1 h.le, (div_le_one h).2 h2⟩
      simp only [hσdef, h2, if_true, hα.dist_left hs, hα.dist_right hs, ← hs₀,
        div_mul_cancel₀ s h.ne', sub_mul, one_mul, true_and]
  have hright : ∀ s, s₀ < s → s ≤ L → dist z (σ s) = s - s₀ ∧ dist (σ s) w = L - s :=
      fun s h1 h2 => by
    have h : 0 < dist z w := by linarith
    have hs : (s - s₀) / dist z w ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) h.le, (div_le_one h).2 (by linarith)⟩
    simp only [hσdef, not_le.2 h1, if_false, hβ.dist_left hs, hβ.dist_right hs,
      div_mul_cancel₀ _ h.ne', sub_mul, one_mul, true_and]
    linarith
  have hσ : ∀ s ∈ Icc 0 L, ∀ s' ∈ Icc 0 L, dist (σ s) (σ s') = |s - s'| := by
    have key : ∀ s ∈ Icc 0 L, ∀ s' ∈ Icc 0 L, s ≤ s' → dist (σ s) (σ s') = s' - s := by
      intro s hs s' hs' hle
      rcases le_or_gt s' s₀ with h1 | h1
      · have h2 : s ≤ s₀ := hle.trans h1
        rcases (dist_nonneg (x := x) (y := z)).eq_or_lt with h | h
        · obtain rfl : s = s' := by linarith [hs.1]
          simp
        · have hm : ∀ r, 0 ≤ r → r ≤ s₀ → r / s₀ ∈ Icc (0 : ℝ) 1 := fun r hr hr' =>
            ⟨div_nonneg hr h.le, (div_le_one h).2 hr'⟩
          simp only [hσdef, h1, h2, if_true]
          rw [hα.2.2 _ (hm s hs.1 h2) _ (hm s' hs'.1 h1), ← hs₀, ← sub_div, abs_div, abs_of_pos h,
            div_mul_cancel₀ _ h.ne', abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
      · rcases le_or_gt s s₀ with h2 | h2
        · obtain ⟨a1, a2⟩ := hleft s hs.1 h2
          obtain ⟨b1, b2⟩ := hright s' h1 hs'.2
          have u1 := dist_triangle (σ s) z (σ s')
          have u2 := dist_triangle4 x (σ s) (σ s') w
          linarith
        · have h : 0 < dist z w := by linarith [hs.2]
          have hm : ∀ r, s₀ ≤ r → r ≤ L → (r - s₀) / dist z w ∈ Icc (0 : ℝ) 1 := fun r hr hr' =>
            ⟨div_nonneg (by linarith) h.le, (div_le_one h).2 (by linarith)⟩
          simp only [hσdef, not_le.2 h1, not_le.2 h2, if_false]
          rw [hβ.2.2 _ (hm s h2.le hs.2) _ (hm s' h1.le hs'.2), ← sub_div, abs_div, abs_of_pos h,
            div_mul_cancel₀ _ h.ne', sub_sub_sub_cancel_right, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.2 hle)]
    intro s hs s' hs'
    rcases le_total s s' with h | h
    · rw [key s hs s' hs' h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    · rw [dist_comm, key s' hs' s hs h, abs_of_nonneg (sub_nonneg.2 h)]
  have hσ0 : σ 0 = x := by
    rw [← dist_le_zero, dist_comm, (hleft 0 le_rfl dist_nonneg).1]
  have hσz : σ s₀ = z := by
    rw [← dist_le_zero, (hleft s₀ dist_nonneg le_rfl).2, sub_self]
  have hσL : σ L = w := by
    rw [← dist_le_zero]
    rcases hs₀L.eq_or_lt with h | h
    · rw [← h, hσz]
      linarith
    · rw [(hright L h le_rfl).2, sub_self]
  exact ⟨σ, hσ0, hσz, hσL, hσ⟩

end ConicalScale

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open _root_.LocalModels (IsSeg)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
  (hd : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ x y : M, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y))
  {O : Set M} (hO : IsOpen O) {k : ℝ}
  (hK : ∀ e ∈ atlas E M, ∀ y ∈ e.target, e.symm y ∈ O → ∀ u v : E,
    LinearIndependent ℝ ![u, v] → -k ≤ sectionalCurvature (chartMetric g.inner e) y u v)

include hd hO hK in
/-- **Upper support of the squared distance along a minimal segment.** The first order coefficient
is `2 S` with `S² ≤ d²`, the second `1 + k (d² - S²)`. -/
theorem exists_upperSupport_sq_dist_segment (hk : 0 ≤ k) {σ : ℝ → M} {L : ℝ}
    (hσ : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (σ s) (σ t) = |s - t|) {p : M} {t : ℝ}
    (ht : t ∈ Ioo 0 L) (hp : ∀ η, IsSeg η p (σ t) → MapsTo η (Icc 0 1) O) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℝ, S ^ 2 ≤ dist p (σ t) ^ 2 ∧ ∀ᶠ s in 𝓝 t, dist p (σ s) ^ 2 ≤
      dist p (σ t) ^ 2 + 2 * S * (s - t) +
        (1 + k * (dist p (σ t) ^ 2 - S ^ 2) + ε) * (s - t) ^ 2 := by
  have hL : 0 < L := ht.1.trans ht.2
  have hmul : ∀ u ∈ Icc (0 : ℝ) 1, u * L ∈ Icc 0 L := fun u hu =>
    ⟨mul_nonneg hu.1 hL.le, mul_le_of_le_one_left hL.le hu.2⟩
  set γ : ℝ → M := fun u => σ (u * L) with hγdef
  have hxy : dist (σ 0) (σ L) = L := by
    rw [hσ 0 ⟨le_rfl, hL.le⟩ L ⟨hL.le, le_rfl⟩, zero_sub, abs_neg, abs_of_pos hL]
  have hγ : IsSeg γ (σ 0) (σ L) := ⟨by simp [hγdef], by simp [hγdef], fun u hu v hv => by
    rw [hxy, hσ _ (hmul u hu) _ (hmul v hv), ← sub_mul, abs_mul, abs_of_pos hL]⟩
  set u := t / L with hu
  have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ht.1 hL, (div_lt_one hL).2 ht.2⟩
  have hut : γ u = σ t := by simp only [hγdef, hu, div_mul_cancel₀ t hL.ne']
  obtain ⟨η, hη⟩ := exists_isSeg g hd p (γ u)
  obtain ⟨c, hc, hcg⟩ := exists_geodesic_of_isSeg g hd hη
  obtain ⟨c', hc', hcg'⟩ := exists_geodesic_of_isSeg g hd hγ
  obtain ⟨⟨e, hea, J, htJ, hm, hJ⟩, hspeed⟩ := hcg' u (Ioo_subset_Icc_self hu01)
  have hct : c 1 = c' u := by
    rw [hc (right_mem_Icc.2 zero_le_one), hη.2.1, hc' (Ioo_subset_Icc_self hu01)]
  have h0 : c 0 = p := (hc (left_mem_Icc.2 zero_le_one)).trans hη.1
  have hcu : c' u = γ u := hc' (Ioo_subset_Icc_self hu01)
  have hcO : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ O := fun s hs => by
    rw [hc hs]
    exact hp η (hut ▸ hη) hs
  obtain ⟨hS, hsup⟩ := eventually_sq_dist_le_normal g hd hO hk hK hcO
    (fun s hs => (hcg s hs).1) hea htJ hm hJ hct (by
      have := (hcg 1 (right_mem_Icc.2 zero_le_one)).2 e hea (hct.symm ▸ hm htJ)
      rw [hct] at this
      rw [this, h0, hcu]) (mul_pos hε (pow_pos hL 2))
  rw [h0, hspeed e hea (hm htJ), hcu, hut, hxy] at hS hsup
  set S := chartMetric g.inner e (e (σ t)) (deriv (e ∘ c') u) (deriv (e ∘ c) 1)
  refine ⟨S / L, by rw [div_pow, div_le_iff₀ (pow_pos hL 2)]; exact hS, ?_⟩
  have hdiv : Tendsto (fun s => s / L) (𝓝 t) (𝓝 u) :=
    (continuous_id.div_const L).tendsto t
  filter_upwards [hdiv.eventually hsup, hdiv.eventually (Icc_mem_nhds hu01.1 hu01.2)] with s hs hsI
  have hcs : c' (s / L) = σ s := by
    rw [hc' hsI]
    simp only [hγdef, div_mul_cancel₀ s hL.ne']
  rw [hcs] at hs
  refine hs.trans_eq ?_
  rw [hu]
  field_simp

include hd hO hK in
/-- **Squared distances are almost concave.** If the segments that join the points of `S ∪ {y}`
within `t` of `y` to the points between two of them lie where the sectional curvature is at least
`-k`, squared distances are as concave along segments there as in the plane up to `16 k t⁴`. -/
theorem isAlmostConcave_of_sectional_ge (hk : 0 ≤ k) {y : M} {S : Set M} {t ρ δ : ℝ}
    (hseg : ∀ q ∈ insert y S, ∀ x ∈ insert y S, ∀ w ∈ S, dist y q ≤ t → dist y x ≤ t →
      dist y w ≤ t → ∀ b, dist x b + dist b w = dist x w → ∀ η, IsSeg η q b →
        MapsTo η (Icc 0 1) O) (hδ : 16 * k * t ^ 4 ≤ δ * ρ ^ 2) :
    ConicalScale.IsAlmostConcave y S t ρ δ := by
  intro q hqS x hxS w hwS z _ hz hq hx hw
  set L := dist x w with hL
  have ht0 : 0 ≤ t := dist_nonneg.trans hq
  have hLt : L ≤ 2 * t := by
    have := dist_triangle_left x w y
    linarith
  have hδ0 : 0 ≤ δ * ρ ^ 2 := le_trans (by positivity) hδ
  rcases (dist_nonneg (x := x) (y := w)).eq_or_lt with h0 | h0
  · rw [← hL] at h0
    have hxz : dist x z = 0 := le_antisymm (by linarith [dist_nonneg (x := z) (y := w)]) dist_nonneg
    have hzw : dist z w = 0 := by linarith
    simp [← h0, hxz, hzw]
  change 0 < L at h0
  -- a segment through `z`
  obtain ⟨σ, hσ0, hσz, hσL, hσ⟩ :=
    ConicalScale.exists_isometric_through (exists_isSeg g hd) hz
  rw [← hL] at hσL
  set s₀ := dist x z with hs₀
  have hs₀L : s₀ ≤ L := by linarith [dist_nonneg (x := z) (y := w)]
  -- the comparison
  set φ : ℝ → ℝ := fun u => dist q (σ (u * L)) ^ 2
  have hmul : ∀ u ∈ Icc (0 : ℝ) 1, u * L ∈ Icc 0 L := fun u hu =>
    ⟨mul_nonneg hu.1 dist_nonneg, mul_le_of_le_one_left dist_nonneg hu.2⟩
  have hqσ : ∀ s ∈ Icc 0 L, dist q (σ s) ≤ 4 * t := fun s hs => by
    have h1 := dist_triangle q x (σ s)
    have h2 : dist x (σ s) = s := by
      rw [← hσ0, hσ 0 ⟨le_rfl, dist_nonneg⟩ s hs, zero_sub, abs_neg, abs_of_nonneg hs.1]
    have h3 := dist_triangle_left q x y
    linarith [hs.2]
  have hcont : ContinuousOn φ (Icc 0 1) := by
    have hc : ContinuousOn σ (Icc 0 L) :=
      (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs s' hs' => by
        rw [hσ s hs s' hs', Real.dist_eq, NNReal.coe_one, one_mul]).continuousOn
    exact (continuous_dist.comp_continuousOn (continuousOn_const.prodMk
      (hc.comp (continuous_id.mul continuous_const).continuousOn hmul))).pow 2
  have hsup : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ ε > 0, ∃ a : ℝ, ∀ᶠ r in 𝓝 u, φ r ≤
      φ u + a * (r - u) + ((1 + 16 * k * t ^ 2) * L ^ 2 + ε) * (r - u) ^ 2 := by
    intro u hu ε hε
    have huL : u * L ∈ Ioo 0 L := ⟨mul_pos hu.1 h0, mul_lt_of_lt_one_left h0 hu.2⟩
    have hsub : ∀ η, IsSeg η q (σ (u * L)) → MapsTo η (Icc 0 1) O := by
      refine hseg q hqS x hxS w hwS hq hx hw _ ?_
      rw [← hσ0, ← hσL, hσ 0 ⟨le_rfl, dist_nonneg⟩ _ (Ioo_subset_Icc_self huL),
        hσ _ (Ioo_subset_Icc_self huL) L ⟨dist_nonneg, le_rfl⟩,
        hσ 0 ⟨le_rfl, dist_nonneg⟩ L ⟨dist_nonneg, le_rfl⟩, zero_sub, abs_neg,
        abs_of_pos huL.1, abs_of_nonpos (by linarith [huL.2] : u * L - L ≤ 0), zero_sub, abs_neg,
        abs_of_pos h0]
      ring
    obtain ⟨S, -, hS⟩ := exists_upperSupport_sq_dist_segment g hd hO hK hk hσ huL hsub
      (div_pos hε (pow_pos h0 2))
    refine ⟨2 * S * L, ?_⟩
    have hlim : Tendsto (fun r => r * L) (𝓝 u) (𝓝 (u * L)) :=
      (continuous_id.mul continuous_const).tendsto u
    filter_upwards [hlim.eventually hS] with r hr
    refine hr.trans ?_
    have hd4 : dist q (σ (u * L)) ^ 2 ≤ 16 * t ^ 2 := by
      have := pow_le_pow_left₀ dist_nonneg (hqσ _ (Ioo_subset_Icc_self huL)) 2
      linarith
    have h1 : k * (dist q (σ (u * L)) ^ 2 - S ^ 2) ≤ 16 * k * t ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hd4 hk, mul_nonneg hk (sq_nonneg S)]
    have h2 : ε / L ^ 2 * (r * L - u * L) ^ 2 = ε * (r - u) ^ 2 := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (r * L - u * L))
    show _ ≤ dist q (σ (u * L)) ^ 2 + _ + _
    linarith
  have hu : s₀ / L ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg dist_nonneg h0.le, (div_le_one h0).2 hs₀L⟩
  have hmain := LocalModels.le_of_upperSupport hcont hsup hu
  simp only [φ, zero_mul, one_mul, div_mul_cancel₀ s₀ h0.ne', hσ0, hσz, hσL] at hmain
  have h4 := mul_le_mul_of_nonneg_left hmain h0.le
  have e1 : L * ((1 - s₀ / L) * dist q x ^ 2 + s₀ / L * dist q w ^ 2 -
      (1 + 16 * k * t ^ 2) * L ^ 2 * (s₀ / L * (1 - s₀ / L))) =
      (L - s₀) * dist q x ^ 2 + s₀ * dist q w ^ 2 -
      (1 + 16 * k * t ^ 2) * (s₀ * (L - s₀) * L) := by field_simp
  rw [e1] at h4
  have h5 : 16 * k * t ^ 2 * (s₀ * (L - s₀)) ≤ δ * ρ ^ 2 := by
    have : s₀ * (L - s₀) ≤ t ^ 2 := by nlinarith [sq_nonneg (2 * s₀ - L)]
    refine le_trans ?_ hδ
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 16 * k * t ^ 2)]
  have h6 := mul_le_mul_of_nonneg_left h5 h0.le
  rw [show dist z w = L - s₀ by linarith]
  linarith

include hd hO hK in
/-- **The excess of a triangle grows at least linearly.** Along a minimal segment `σ` on `[0,r]`
the excess of `d(p, σ s)²` over `(a - s)²`, `a = d(p, σ 0)`, is at least `s e^{-λ r}/r` times its
value at `r`, for `λ = 2 k R + √(2 k)`, `a, r ≤ R`. -/
theorem mul_excess_le (hk : 0 < k) {σ : ℝ → M} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hσ : ∀ s ∈ Icc 0 r, ∀ t ∈ Icc 0 r, dist (σ s) (σ t) = |s - t|) {p : M}
    (hpR : dist p (σ 0) ≤ R) (hseg : ∀ m ∈ Icc 0 r, ∀ η, IsSeg η p (σ m) → MapsTo η (Icc 0 1) O)
    {s : ℝ} (hs : s ∈ Icc 0 r) :
    s / r * Real.exp (-((2 * k * R + √(2 * k)) * r)) *
        (dist p (σ r) ^ 2 - (dist p (σ 0) - r) ^ 2) ≤
      dist p (σ s) ^ 2 - (dist p (σ 0) - s) ^ 2 := by
  set a := dist p (σ 0) with ha
  have hd0 : ∀ t ∈ Icc 0 r, |a - t| ≤ dist p (σ t) ∧ dist p (σ t) ≤ a + t := fun t ht => by
    have h1 : dist (σ 0) (σ t) = t := by
      rw [hσ 0 ⟨le_rfl, hr.le⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
    have h2 := dist_triangle p (σ 0) (σ t)
    have h3 := dist_triangle p (σ t) (σ 0)
    have h4 := dist_triangle_left (σ 0) (σ t) p
    rw [dist_comm (σ t) (σ 0)] at h3
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  have hge : ∀ t ∈ Icc 0 r, (a - t) ^ 2 ≤ dist p (σ t) ^ 2 := fun t ht =>
    sq_le_sq.2 ((hd0 t ht).1.trans (le_abs_self _))
  have hc : ContinuousOn σ (Icc 0 r) :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun u hu u' hu' => by
      rw [hσ u hu u' hu', Real.dist_eq, NNReal.coe_one, one_mul]).continuousOn
  exact ConicalScale.mul_excess_le_of_upperSupport hk hr hpR hrR
    ((continuous_dist.comp_continuousOn (continuousOn_const.prodMk hc)).pow 2) (le_of_eq rfl)
    (hge r ⟨hr.le, le_rfl⟩) (fun m hm ε hε => by
      obtain ⟨S, -, hS⟩ := exists_upperSupport_sq_dist_segment g hd hO hK hk.le hσ hm
        (hseg m (Ioo_subset_Icc_self hm)) hε
      exact ⟨S, hS⟩) hs

include hd hO hK in
/-- **Rays from a point stay apart.** Minimal segments `σ`, `τ` from one point have distance at
time `s` at least `s e^{-λ T}/T` times the distance at time `T`, for `λ = 2 k T + √(2 k)`. -/
theorem mul_dist_rays_le (hk : 0 < k) {σ τ : ℝ → M} {T : ℝ} (hT : 0 < T) (h0 : σ 0 = τ 0)
    (hσ : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist (σ s) (σ t) = |s - t|)
    (hτ : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist (τ s) (τ t) = |s - t|)
    (hσO : ∀ m ∈ Icc 0 T, ∀ η, IsSeg η (τ T) (σ m) → MapsTo η (Icc 0 1) O) {s : ℝ}
    (hs : s ∈ Icc 0 T) (hτO : ∀ m ∈ Icc 0 T, ∀ η, IsSeg η (σ s) (τ m) → MapsTo η (Icc 0 1) O) :
    s / T * Real.exp (-((2 * k * T + √(2 * k)) * T)) * dist (σ T) (τ T) ≤ dist (σ s) (τ s) := by
  set c := s / T * Real.exp (-((2 * k * T + √(2 * k)) * T)) with hc
  have hc0 : 0 ≤ c := mul_nonneg (div_nonneg hs.1 hT.le) (Real.exp_pos _).le
  have hTI : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have h0I : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hTd : dist (τ T) (σ 0) = T := by
    rw [h0, hτ T hTI 0 h0I, sub_zero, abs_of_pos hT]
  have hsd : dist (σ s) (τ 0) = s := by
    rw [← h0, hσ s hs 0 h0I, sub_zero, abs_of_nonneg hs.1]
  have h1 := mul_excess_le g hd hO hK hk hT le_rfl hσ (p := τ T) hTd.le hσO hs
  have h2 := mul_excess_le g hd hO hK hk hT le_rfl hτ (p := σ s) (by rw [hsd]; exact hs.2) hτO hs
  rw [hTd, sub_self, zero_pow two_ne_zero, sub_zero, dist_comm (τ T) (σ T),
    dist_comm (τ T) (σ s)] at h1
  rw [hsd, sub_self, zero_pow two_ne_zero, sub_zero] at h2
  have h3 : (c * dist (σ T) (τ T)) ^ 2 ≤ dist (σ s) (τ s) ^ 2 := by
    refine le_trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h1 hc0)) ((le_of_eq ?_).trans h2)
    · ring
    · rw [sq (s - T), sq (T - s)]
      ring
  exact (sq_le_sq₀ (mul_nonneg hc0 dist_nonneg) dist_nonneg).1 h3

end Riemannian
