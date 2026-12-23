/-
The squared distance along geodesics under a lower bound of the sectional curvature.
-/
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.BrokenVariation

/-!
# Support functions of squared distances

`Riemannian.eventually_sq_dist_le`: if the distance `L` from `p` to a point of a geodesic `γ` is
realised by a geodesic on `[0,1]` where the sectional curvatures are at least `-k`, the squared
distance from `p` has there, along `γ`, the first variation and a second derivative at most
`2 (1 + k L²) |γ'|²` as upper support.  `Riemannian.exists_upperSupport_sq_dist` is the case
`k = 0`, and `Riemannian.eventually_sq_dist_le_normal` keeps that only the part of `γ'` normal
to the segment sees the curvature.
-/

open Set Filter Bundle
open scoped Topology ContDiff Manifold ENNReal

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- **The squared distance along a geodesic**, to second order: if a geodesic `c` on `[0,1]` in an
open set with sectional curvature at least `-k ≤ 0` realises the distance from `c 0` to `γ t`, then
near `t` the squared distance from `c 0` to `γ s` is at most
`L² + 2 (s - t) ⟨γ', c'⟩ + (s - t)² (|γ'|² + k (L² |γ'|² - ⟨γ', c'⟩²) + ε)`: only the part of `γ'`
normal to `c` sees the curvature, and `⟨γ', c'⟩² ≤ L² |γ'|²`. -/
theorem eventually_sq_dist_le_normal
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y))
    {O : Set M} (hO : IsOpen O) {k : ℝ} (hk : 0 ≤ k)
    (hK : ∀ e ∈ atlas E M, ∀ y ∈ e.target, e.symm y ∈ O → ∀ u v : E,
      LinearIndependent ℝ ![u, v] → -k ≤ sectionalCurvature (chartMetric g.inner e) y u v)
    {c : ℝ → M} (hcO : ∀ u ∈ Icc (0 : ℝ) 1, c u ∈ O)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ e ∈ atlas E M, ∃ J : Set ℝ, t ∈ J ∧
      MapsTo c J e.source ∧ IsGeodesicOn (chartMetric g.inner e) e.target (e ∘ c) J)
    {γ : ℝ → M} {t : ℝ} {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {J : Set ℝ}
    (htJ : t ∈ J) (hγe : MapsTo γ J e.source)
    (hγ : IsGeodesicOn (chartMetric g.inner e) e.target (e ∘ γ) J) (hend : c 1 = γ t)
    (hlen : chartMetric g.inner e (e (γ t)) (deriv (e ∘ c) 1) (deriv (e ∘ c) 1) =
      dist (c 0) (γ t) ^ 2) {ε : ℝ} (hε : 0 < ε) :
    chartMetric g.inner e (e (γ t)) (deriv (e ∘ γ) t) (deriv (e ∘ c) 1) ^ 2 ≤ dist (c 0) (γ t) ^ 2 *
        chartMetric g.inner e (e (γ t)) (deriv (e ∘ γ) t) (deriv (e ∘ γ) t) ∧
    ∀ᶠ s in 𝓝 t, dist (c 0) (γ s) ^ 2 ≤ dist (c 0) (γ t) ^ 2 +
      2 * (s - t) * chartMetric g.inner e (e (γ t)) (deriv (e ∘ γ) t) (deriv (e ∘ c) 1) +
      (s - t) ^ 2 * (chartMetric g.inner e (e (γ t)) (deriv (e ∘ γ) t) (deriv (e ∘ γ) t) + k *
        (dist (c 0) (γ t) ^ 2 *
          chartMetric g.inner e (e (γ t)) (deriv (e ∘ γ) t) (deriv (e ∘ γ) t) -
            chartMetric g.inner e (e (γ t)) (deriv (e ∘ γ) t) (deriv (e ∘ c) 1) ^ 2) + ε) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨r, hr, hrJ⟩ := Metric.mem_nhds_iff.1 (hγ.isOpen.mem_nhds htJ)
  have hmem : ∀ s ∈ Icc (-(r / 2)) (r / 2), s + t ∈ J := fun s hs => hrJ (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_right]
    exact (abs_le.2 hs).trans_lt (half_lt_self hr))
  have hsh := hγ.comp_add_const t
  have hG := isMetricOn_chartMetric g he
  have hder : ∀ s, deriv (fun u => (e ∘ γ) (u + t)) s = deriv (e ∘ γ) (s + t) := fun s =>
    deriv_comp_add_const _ t s
  have hcont : ContinuousOn (fun s => -christoffel (chartMetric g.inner e) ((e ∘ γ) (s + t))
      (deriv (e ∘ γ) (s + t)) (deriv (e ∘ γ) (s + t))) (Icc (-(r / 2)) (r / 2)) := by
    have h1 := ((hG.contDiffOn_christoffelCLM.continuousOn.comp (hγ.contDiffOn hG).1.continuousOn
      fun u hu => hγ.mem u hu).clm_apply (hγ.contDiffOn hG).2.continuousOn).clm_apply
        (hγ.contDiffOn hG).2.continuousOn |>.neg
    exact h1.comp (continuousOn_id.add continuousOn_const) hmem
  have hbound := eventually_riemannianEDist_le_of_sectional_ge_normal g hO hk hK hcO hc
    (t := 1) ⟨zero_le_one, le_rfl⟩ he (by rw [hend]; exact hγe htJ) (half_pos hr)
    (α := fun s => (e ∘ γ) (s + t)) (α₁ := fun s => deriv (e ∘ γ) (s + t))
    (α₂ := fun s => -christoffel (chartMetric g.inner e) ((e ∘ γ) (s + t))
      (deriv (e ∘ γ) (s + t)) (deriv (e ∘ γ) (s + t))) (w := deriv (e ∘ γ) t)
    (fun s hs => by simpa only [hder] using hsh.hasDerivAt s (hmem s hs))
    (fun s hs => (hγ.hasDerivAt_deriv _ (hmem s hs)).comp_add_const s t) hcont
    (by simp [hend]) (by simp) (by simp) (fun h => absurd h one_ne_zero) hε
  set y := e (γ t)
  set G := chartMetric g.inner e
  set T := deriv (e ∘ c) 1
  set w := deriv (e ∘ γ) t
  have hy : y ∈ e.target := e.map_source (hγe htJ)
  have hnn : ∀ v : E, 0 ≤ G y v v := fun v => by
    rcases eq_or_ne v 0 with rfl | h
    · simp
    · exact (hG.pos y hy v h).le
  have hcs : G y w T ^ 2 ≤ dist (c 0) (γ t) ^ 2 * G y w w := by
    rcases eq_or_ne w 0 with h | h
    · simp [h]
    · have h1 := hnn (G y w w • T - G y w T • w)
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hG.symm y T w, hlen] at h1
      exact sub_nonneg.1 ((mul_nonneg_iff_of_pos_left (hG.pos y hy w h)).1 (by linarith))
  refine ⟨hcs, ?_⟩
  have hev : ∀ᶠ s in 𝓝 t, s ∈ J := hγ.isOpen.mem_nhds htJ
  have hsub : Tendsto (fun s => s - t) (𝓝 t) (𝓝 0) := by
    simpa using (continuous_sub_right t).tendsto t
  filter_upwards [hsub.eventually hbound, hev] with s hs hsJ
  simp only [Function.comp_apply, sub_add_cancel, e.left_inv (hγe hsJ), hd, hend, one_mul,
    ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _), show e (γ t) = y from rfl, hlen] at hs
  -- the quadratic is non-negative
  have h0 := hnn (T + (s - t) • w)
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hG.symm y T w, hlen] at h0
  have h1 := mul_nonneg hε.le (sq_nonneg (s - t))
  have h2 := mul_nonneg (mul_nonneg hk (sub_nonneg.2 hcs)) (sq_nonneg (s - t))
  refine (pow_le_pow_left₀ dist_nonneg hs 2).trans (le_of_eq_of_le (Real.sq_sqrt ?_) ?_) <;>
    linarith

/-- **The squared distance along a geodesic**, to second order: if a geodesic `c` on `[0,1]` in an
open set with sectional curvature at least `-k ≤ 0` realises the distance from `c 0` to `γ t`, then
near `t` the squared distance from `c 0` to `γ s` is at most
`L² + 2 (s - t) ⟨γ', c'⟩ + (s - t)² ((1 + k L²) |γ'|² + ε)`. -/
theorem eventually_sq_dist_le
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y))
    {O : Set M} (hO : IsOpen O) {k : ℝ} (hk : 0 ≤ k)
    (hK : ∀ e ∈ atlas E M, ∀ y ∈ e.target, e.symm y ∈ O → ∀ u v : E,
      LinearIndependent ℝ ![u, v] → -k ≤ sectionalCurvature (chartMetric g.inner e) y u v)
    {c : ℝ → M} (hcO : ∀ u ∈ Icc (0 : ℝ) 1, c u ∈ O)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ e ∈ atlas E M, ∃ J : Set ℝ, t ∈ J ∧
      MapsTo c J e.source ∧ IsGeodesicOn (chartMetric g.inner e) e.target (e ∘ c) J)
    {γ : ℝ → M} {t : ℝ} {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {J : Set ℝ}
    (htJ : t ∈ J) (hγe : MapsTo γ J e.source)
    (hγ : IsGeodesicOn (chartMetric g.inner e) e.target (e ∘ γ) J) (hend : c 1 = γ t)
    (hlen : chartMetric g.inner e (e (γ t)) (deriv (e ∘ c) 1) (deriv (e ∘ c) 1) =
      dist (c 0) (γ t) ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, dist (c 0) (γ s) ^ 2 ≤ dist (c 0) (γ t) ^ 2 +
      2 * (s - t) * chartMetric g.inner e (e (γ t)) (deriv (e ∘ γ) t) (deriv (e ∘ c) 1) +
      (s - t) ^ 2 * ((1 + k * dist (c 0) (γ t) ^ 2) *
        chartMetric g.inner e (e (γ t)) (deriv (e ∘ γ) t) (deriv (e ∘ γ) t) + ε) := by
  filter_upwards [(eventually_sq_dist_le_normal g hd hO hk hK hcO hc he htJ hγe hγ hend hlen hε).2]
    with s hs
  linarith [mul_nonneg (sq_nonneg (s - t)) (mul_nonneg hk (sq_nonneg
    (chartMetric g.inner e (e (γ t)) (deriv (e ∘ γ) t) (deriv (e ∘ c) 1))))]

/-- **Upper support of the squared distance along a geodesic** under non-negative sectional
curvature, for a distance that is the Riemannian one. -/
theorem exists_upperSupport_sq_dist
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y))
    (hK : ∀ e ∈ atlas E M, ∀ y ∈ e.target, ∀ u v : E, LinearIndependent ℝ ![u, v] →
      0 ≤ sectionalCurvature (chartMetric g.inner e) y u v)
    {c : ℝ → M} (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ e ∈ atlas E M, ∃ J : Set ℝ, t ∈ J ∧
      MapsTo c J e.source ∧ IsGeodesicOn (chartMetric g.inner e) e.target (e ∘ c) J)
    {γ : ℝ → M} {t : ℝ} {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {J : Set ℝ}
    (htJ : t ∈ J) (hγe : MapsTo γ J e.source)
    (hγ : IsGeodesicOn (chartMetric g.inner e) e.target (e ∘ γ) J) (hend : c 1 = γ t)
    (hlen : chartMetric g.inner e (e (γ t)) (deriv (e ∘ c) 1) (deriv (e ∘ c) 1) =
      dist (c 0) (γ t) ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, ∀ᶠ s in 𝓝 t, dist (c 0) (γ s) ^ 2 ≤ dist (c 0) (γ t) ^ 2 + a * (s - t) +
      (chartMetric g.inner e (e (γ t)) (deriv (e ∘ γ) t) (deriv (e ∘ γ) t) + ε) * (s - t) ^ 2 := by
  refine ⟨2 * chartMetric g.inner e (e (γ t)) (deriv (e ∘ γ) t) (deriv (e ∘ c) 1), ?_⟩
  filter_upwards [eventually_sq_dist_le g hd isOpen_univ le_rfl
    (fun e he y hy _ u v huv => by simpa using hK e he y hy u v huv) (fun u _ => mem_univ (c u))
    hc he htJ hγe hγ hend hlen hε] with s hs
  linarith

end Riemannian
