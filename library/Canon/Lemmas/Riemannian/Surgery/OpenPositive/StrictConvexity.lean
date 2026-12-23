/-
Strict convexity of the exhaustion when the sectional curvature is positive.
-/
import Canon.Lemmas.Riemannian.Geodesic.PieceVariation
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.Toponogov
import Canon.Lemmas.Riemannian.Surgery.OpenPositive.ConvexExhaustion

/-!
# A convex exhaustion has one minimum when the curvature is positive

Let `σ` be a ray along which `farFunction o` grows at unit speed and `w` a tangent vector at its
start.  A curve with velocity `w` comes closer to the far points of `σ` to second order than in the
plane, as the curvature near the start is positive
(`Riemannian.eventually_dist_variationPoint_le`).  So the function is constant on no segment and
has exactly one minimum (`Riemannian.exists_farFunction_strict_minimum`).
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open _root_.LocalModels (IsSeg IsNonnegCurved farFunction)

section Aux

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Curves with the same value, velocity and acceleration at `0` agree to second order. -/
theorem eventually_norm_sub_le_sq {a b a₁ b₁ : ℝ → F} {a₂ : F}
    (da : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt a (a₁ s) s)
    (db : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt b (b₁ s) s) (h0 : a 0 = b 0) (h1 : a₁ 0 = b₁ 0)
    (da₁ : HasDerivAt a₁ a₂ 0) (db₁ : HasDerivAt b₁ a₂ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ‖a s - b s‖ ≤ ε * s ^ 2 := by
  have hlo : ∀ᶠ s in 𝓝 (0 : ℝ), ‖a₁ s - b₁ s‖ ≤ ε * ‖s‖ := by
    have := (da₁.sub db₁).isLittleO.bound hε
    simpa [h1] using this
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hlo.and (da.and db))
  filter_upwards [ball_mem_nhds (0 : ℝ) hr] with s hs
  have hsub : closedBall (0 : ℝ) |s| ⊆ ball 0 r :=
    closedBall_subset_ball (by simpa [Real.dist_eq] using hs)
  have := (convex_closedBall (0 : ℝ) |s|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => a t - b t) (f' := fun t => a₁ t - b₁ t) (C := ε * |s|)
    (fun t ht => (((hball t (hsub ht)).2.1).sub (hball t (hsub ht)).2.2).hasDerivWithinAt)
    (fun t ht => (hball t (hsub ht)).1.trans (mul_le_mul_of_nonneg_left
      (by simpa using ht) hε.le))
    (mem_closedBall_self (abs_nonneg s)) (show s ∈ closedBall (0 : ℝ) |s| by simp)
  simp only [h0, sub_self, sub_zero, Real.norm_eq_abs] at this
  calc ‖a s - b s‖ ≤ ε * |s| * |s| := this
    _ = ε * s ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- A linear term bounded by quadratic ones vanishes, and the quadratic ones are not negative. -/
theorem eq_zero_and_nonneg_of_mul_le_sq {a b : ℝ}
    (h : ∀ ε > 0, ∀ᶠ s in 𝓝 (0 : ℝ), a * s ≤ (b + ε) * s ^ 2) : a = 0 ∧ 0 ≤ b := by
  have key : ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), a ≤ (b + ε) * s ∧ -a ≤ (b + ε) * s := fun ε hε => by
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), a * -s ≤ (b + ε) * (-s) ^ 2 :=
      ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually (h ε hε))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h ε hε), mem_nhdsWithin_of_mem_nhds h2,
      self_mem_nhdsWithin] with s e1 e2 hs
    have hs0 : 0 < s := hs
    constructor
    · exact le_of_mul_le_mul_right (by linarith) hs0
    · exact le_of_mul_le_mul_right (by linarith) hs0
  have ha : a = 0 := by
    have ht : Tendsto (fun s : ℝ => (b + 1) * s) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const_mul (b + 1)).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
    have h1 := le_of_tendsto_of_tendsto tendsto_const_nhds ht ((key 1 one_pos).mono fun s hs => hs.1)
    have h2 := le_of_tendsto_of_tendsto tendsto_const_nhds ht ((key 1 one_pos).mono fun s hs => hs.2)
    linarith
  refine ⟨ha, le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨s, ⟨hs, -⟩, hpos⟩ := ((key ε hε).and self_mem_nhdsWithin).exists
  rw [ha] at hs
  exact nonneg_of_mul_nonneg_left hs hpos

end Aux

section Coordinates

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The curvature term of two continuous fields along a continuous curve is continuous. -/
theorem IsMetricOn.continuousOn_apply_curvature {G : F → F →L[ℝ] F →L[ℝ] ℝ} {U : Set F}
    (hG : IsMetricOn G U) {c p v : ℝ → F} {S : Set ℝ} (hc : ContinuousOn c S) (hcU : MapsTo c S U)
    (hp : ContinuousOn p S) (hv : ContinuousOn v S) :
    ContinuousOn (fun s => G (c s) (curvature G (c s) (p s) (v s) (p s)) (v s)) S := by
  have hgc := hG.contDiffOn.continuousOn.comp hc hcU
  have hΓ := hG.contDiffOn_christoffelCLM.continuousOn.comp hc hcU
  have hDΓ := (hG.contDiffOn_christoffelCLM.continuousOn_fderiv_of_isOpen hG.isOpen
    (by simp)).comp hc hcU
  refine (hgc.clm_apply (ContinuousOn.congr ((((hDΓ.clm_apply hp).clm_apply hv).clm_apply hp).sub
    (((hDΓ.clm_apply hv).clm_apply hp).clm_apply hp) |>.add
    ((hΓ.clm_apply hp).clm_apply ((hΓ.clm_apply hv).clm_apply hp)) |>.sub
    ((hΓ.clm_apply hv).clm_apply ((hΓ.clm_apply hp).clm_apply hp))) fun s hs => ?_)).clm_apply hv
  exact hG.curvature_eq (hcU hs) _ _ _

end Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
  (hd : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ x y : M, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y))

include hd

/-- A curve that preserves distances on a half line is a unit geodesic defined a little beyond. -/
theorem exists_geodesic_halfLine {σ : ℝ → M}
    (hσ : ∀ s ≥ 0, ∀ t ≥ 0, dist (σ s) (σ t) = |s - t|) :
    ∃ (η : ℝ → M) (δ : ℝ), 0 < δ ∧ (∀ t, -δ < t → IsUnitGeodesicAt g η t) ∧ EqOn η σ (Ici 0) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hiso : ∀ L : ℝ, ∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
      Manifold.riemannianEDist 𝓘(ℝ, E) (σ s) (σ t) = ENNReal.ofReal (t - s) :=
    fun L s t hs hst _ => by
      rw [hd, hσ s hs t (hs.trans hst), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  obtain ⟨η₀, δ, hδ, hη₀, he₀⟩ := exists_geodesic_of_isometric g one_pos (hiso 1)
  classical
  refine ⟨fun t => if t < 0 then η₀ t else σ t, δ, hδ, fun t ht => ?_,
    fun t (ht : 0 ≤ t) => by simp [not_lt.2 ht]⟩
  rcases lt_or_ge t 1 with h | h
  · refine (hη₀ t ⟨ht, by linarith⟩).congr ?_
    filter_upwards [Iio_mem_nhds h] with s (hs : s < 1)
    rcases lt_or_ge s 0 with h' | h'
    · simp [h']
    · simp [not_lt.2 h', he₀ ⟨h', hs.le⟩]
  · obtain ⟨η, δ', hδ', hη, he⟩ :=
      exists_geodesic_of_isometric g (show (0 : ℝ) < t + 1 by linarith) (hiso (t + 1))
    refine (hη t ⟨by linarith, by linarith⟩).congr ?_
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < t by linarith) (lt_add_one t)] with s hs
    simp [not_lt.2 hs.1.le, he ⟨hs.1.le, hs.2.le⟩]

/-- Coordinates bound the distance near a point. -/
theorem exists_dist_symm_le {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {c : E}
    (hc : c ∈ e.target) :
    ∃ C ≥ 0, ∀ᶠ p in 𝓝 (c, c), dist (e.symm p.1) (e.symm p.2) ≤ C * ‖p.2 - p.1‖ := by
  obtain ⟨r, hr, a, -, hsub, -, hcomp⟩ := exists_closedBall_chartMetric_comparable g he hc
  set B := chartMetric g.inner e c
  refine ⟨√(2 * ‖B‖), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [prod_mem_nhds (closedBall_mem_nhds c hr) (closedBall_mem_nhds c hr)] with p hp
  have h := riemannianEDist_chart_symm_le g he (convex_closedBall c r) hsub hp.1 hp.2
    (a := √(2 * ‖B‖) * ‖p.2 - p.1‖) fun w hw => by
      refine (Real.sqrt_le_sqrt ((hcomp c (mem_closedBall_self hr.le) w hw _).trans
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (B.le_opNorm₂ _ _)) two_pos.le))).trans_eq ?_
      rw [← mul_assoc, ← mul_assoc, mul_assoc (2 * ‖B‖), ← sq,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  rw [hd] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

omit hd in
/-- The square root of a quadratic function of a small step, against its tangent parabola. -/
theorem sqrt_quadratic_le {R k S Q ε h : ℝ} (hR : 0 < R) (hQS : S ^ 2 ≤ Q) (hε : 0 ≤ ε) :
    √(R ^ 2 + 2 * h * -(R * k * S) + h ^ 2 * (k ^ 2 * Q + ε)) ≤
      R - h * k * S + h ^ 2 * (k ^ 2 * Q + ε) / (2 * R) := by
  set X := R ^ 2 + 2 * h * -(R * k * S) + h ^ 2 * (k ^ 2 * Q + ε) with hX
  have h0 : 0 ≤ X := by
    rw [hX]
    nlinarith [sq_nonneg (R - h * (k * S)), mul_nonneg (mul_nonneg (sq_nonneg h) (sq_nonneg k))
      (sub_nonneg.2 hQS), mul_nonneg (sq_nonneg h) hε]
  have h1 : √X ≤ (X / R + R) / 2 := by
    rw [le_div_iff₀ two_pos, div_add' _ _ _ hR.ne', le_div_iff₀ hR]
    nlinarith [Real.sq_sqrt h0, sq_nonneg (√X - R)]
  refine h1.trans_eq ?_
  rw [hX]
  field_simp
  ring

section Nonneg

variable (hK : ∀ e ∈ atlas E M, ∀ y ∈ e.target, ∀ u v : E, LinearIndependent ℝ ![u, v] →
  0 ≤ sectionalCurvature (chartMetric g.inner e) y u v)

include hK

/-- The part of the second variation beyond the chart: from `η D` to the curve of velocity `k W`
at `η l`. -/
theorem eventually_dist_end_le {η : ℝ → M} {δ : ℝ} (hδ : 0 < δ)
    (hη : ∀ t, -δ < t → IsUnitGeodesicAt g η t) {e : OpenPartialHomeomorph M E}
    (he : e ∈ atlas E M) {l D : ℝ} (hl : 0 ≤ l) (hlD : l < D) (hsrc : η l ∈ e.source)
    (hder : HasDerivAt (e ∘ η) (deriv (e ∘ η) l) l) (k : ℝ) (W : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (0 : ℝ), dist (η D)
        (e.symm (variationPoint (chartMetric g.inner e) (e (η l)) (h • k • W))) ≤
      D - l - h * k * chartMetric g.inner e (e (η l)) W (deriv (e ∘ η) l) +
        h ^ 2 * (k ^ 2 * chartMetric g.inner e (e (η l)) W W + ε) / (2 * (D - l)) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set G := chartMetric g.inner e with hG'
  have hG : IsMetricOn G e.target := isMetricOn_chartMetric g he
  have hy : e (η l) ∈ e.target := e.map_source hsrc
  set y := e (η l)
  set u := deriv (e ∘ η) l
  set R := D - l with hR'
  have hR : 0 < R := sub_pos.2 hlD
  set V := k • W with hV
  set κ := christoffel G y V V with hκ
  set c' : ℝ → M := fun τ => η (-R * τ + D) with hc'
  have hc'geo : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ e' ∈ atlas E M, ∃ J' : Set ℝ, τ ∈ J' ∧
      MapsTo c' J' e'.source ∧
      IsGeodesicOn (chartMetric g.inner e') e'.target (e' ∘ c') J' := fun τ hτ => by
    obtain ⟨e', he', J', hJ', hm', hg'⟩ := (hη (-R * τ + D) (by nlinarith [hτ.1, hτ.2])).1
    exact ⟨e', he', _, hJ', fun u hu => hm' hu, ((hg'.comp_add_const D).comp_mul (-R)).1⟩
  have hend : c' 1 = η l := by simp [hc', hR']
  have hT : deriv (e ∘ c') 1 = -R • u := by
    have h1 : HasDerivAt (fun τ : ℝ => -R * τ + D) (-R) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (-R)).add_const D
    exact (HasDerivAt.scomp_of_eq (1 : ℝ) hder h1 (by simp [hR'])).deriv
  set μ : ℝ → E := fun s => y + s • V - (s ^ 2 / 2) • κ with hμ
  have dμ : ∀ s, HasDerivAt μ (V - s • κ) s := fun s =>
    ((((hasDerivAt_id s).smul_const V).const_add y).sub
      (((hasDerivAt_pow 2 s).div_const 2).smul_const κ)).congr_deriv (by simp)
  have dμ₁ : ∀ s : ℝ, HasDerivAt (fun s => V - s • κ) (-κ) s := fun s =>
    (((hasDerivAt_id s).smul_const κ).const_sub V).congr_deriv (by simp)
  have hfar := eventually_riemannianEDist_le_of_sectional_nonneg g hK (c := c') hc'geo
    (t := 1) (right_mem_Icc.2 zero_le_one) he (by rw [hend]; exact hsrc) one_pos
    (α := μ) (α₁ := fun s => V - s • κ) (α₂ := fun _ => -κ) (w := V)
    (fun s _ => dμ s) (fun s _ => dμ₁ s) continuousOn_const (by simp [hμ, hend, y])
    (by simp) (by simp [hμ, hκ, hG']) (fun h => absurd h one_ne_zero) hε
  have hu : G y u u = 1 := (hη l (by linarith)).2 e he hsrc
  have hQS : (G y W u) ^ 2 ≤ G y W W := by
    have h3 : 0 ≤ G y (W - (G y W u) • u) (W - (G y W u) • u) := by
      rcases eq_or_ne (W - (G y W u) • u) 0 with h4 | h4
      · simp [h4]
      · exact (hG.pos _ hy _ h4).le
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hG.symm y u W, hu] at h3
    linarith
  filter_upwards [hfar] with h e1
  simp only [hend, hT, ← hG', one_mul] at e1
  rw [show c' 0 = η D by simp [hc'], hd, ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)] at e1
  have hquad : G y (-R • u) (-R • u) + 2 * h * G y V (-R • u) + h ^ 2 * (G y V V + ε) =
      R ^ 2 + 2 * h * -(R * k * G y W u) + h ^ 2 * (k ^ 2 * G y W W + ε) := by
    simp only [hV, map_smul, smul_apply, smul_eq_mul, hu]
    ring
  rw [hquad] at e1
  have hμh : variationPoint G y (h • k • W) = μ h := by
    simp only [variationPoint, hμ, hκ, hV, ← christoffelCLM_apply, map_smul, smul_apply, smul_smul]
    module
  rw [hμh]
  exact e1.trans (sqrt_quadratic_le hR hQS hε.le)

/-- **Second variation towards a far point of a ray.** Let the unit geodesic `η` stay in the chart
`e` around the times `[0, l]`, let `P` be parallel along it there and `D ≥ 2 l`.  The distance from
`η D` to the quadratic curve of velocity `w` at `η 0` is at most `D`, less the first variation,
plus half the square of the step times `|w|² / D` and a quarter of the integral of the curvature
term. -/
theorem eventually_dist_variationPoint_le {η : ℝ → M} {δ : ℝ} (hδ : 0 < δ)
    (hη : ∀ t, -δ < t → IsUnitGeodesicAt g η t)
    {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {a b : ℝ} (ha : -δ ≤ a) (ha0 : a < 0)
    {l : ℝ} (hl : 0 < l) (hlb : l < b) (hmaps : MapsTo η (Ioo a b) e.source)
    {P : ℝ → E →L[ℝ] E} (hP : IsParallelAlong (chartMetric g.inner e) (e ∘ η) P (Ioo a b))
    (hP0 : P 0 = ContinuousLinearMap.id ℝ E) {D : ℝ} (hD : 2 * l ≤ D) (w : E) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (0 : ℝ),
      dist (η D) (e.symm (variationPoint (chartMetric g.inner e) (e (η 0)) (h • w))) ≤
        D - h * chartMetric g.inner e (e (η 0)) w (deriv (e ∘ η) 0) + h ^ 2 / 2 *
          (chartMetric g.inner e (e (η 0)) w w / D +
            (∫ s in (0 : ℝ)..l, chartMetric g.inner e (e (η s))
              (curvature (chartMetric g.inner e) (e (η s)) (P s w) (deriv (e ∘ η) s) (P s w))
              (deriv (e ∘ η) s)) / 4 + ε) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set G := chartMetric g.inner e with hG'
  have hG : IsMetricOn G e.target := isMetricOn_chartMetric g he
  set c := e ∘ η with hc
  have hgeo : IsGeodesicOn G e.target c (Ioo a b) := IsGeodesicAt.isGeodesicOn_chart isOpen_Ioo
    (fun s hs => (hη s (ha.trans_lt hs.1)).1) he hmaps
  have hsub : Icc 0 l ⊆ Ioo a b := fun s hs => ⟨ha0.trans_le hs.1, hs.2.trans_lt hlb⟩
  have h0 : (0 : ℝ) ∈ Ioo a b := hsub (left_mem_Icc.2 hl.le)
  have hlJ : l ∈ Ioo a b := hsub (right_mem_Icc.2 hl.le)
  have hunit : ∀ s ∈ Icc 0 l, G (c s) (deriv c s) (deriv c s) = 1 := fun s hs =>
    (hη s (by linarith [hs.1])).2 e he (hmaps (hsub hs))
  have hD0 : 0 < D := by linarith
  have hR : 0 < D - l := by linarith
  set β := -(1 / D) with hβ
  set k := 1 + β * l with hk
  set Q := G (c 0) w w
  set S := G (c 0) w (deriv c 0)
  have hPl : G (c l) (P l w) (P l w) = Q := by
    rw [hP.apply_eq hgeo hG isPreconnected_Ioo hlJ h0, hP0]; rfl
  have hSl : G (c l) (P l w) (deriv c l) = S := by
    rw [hP.apply_deriv_eq hgeo hG isPreconnected_Ioo hlJ h0, hP0]; rfl
  set K : ℝ → ℝ := fun s => G (c s) (curvature G (c s) (P s w) (deriv c s) (P s w)) (deriv c s)
  have hKle : ∀ s ∈ Icc 0 l, K s ≤ 0 := fun s hs => by
    have hy := hgeo.mem s (hsub hs)
    have h1 := hG.apply_curvature_nonneg hy (fun u v => hK e he _ hy u v) (P s w) (deriv c s)
    have h2 := hG.apply_curvature_swap hy (P s w) (deriv c s) (P s w) (deriv c s)
    simp only [K]
    linarith
  have hKc : ContinuousOn K (Icc 0 l) :=
    hG.continuousOn_apply_curvature ((hgeo.contDiffOn hG).1.continuousOn.mono hsub)
      (fun s hs => hgeo.mem s (hsub hs))
      (((hP.contDiffOn hgeo hG).continuousOn.mono hsub).clm_apply continuousOn_const)
      ((hgeo.contDiffOn hG).2.continuousOn.mono hsub)
  have hφK : ContinuousOn (fun s => (1 + β * s) ^ 2 * K s) (Icc 0 l) :=
    ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2).mul hKc
  have hKφ : (∫ s in (0 : ℝ)..l, (1 + β * s) ^ 2 * K s) ≤ (∫ s in (0 : ℝ)..l, K s) / 4 := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_mono_on hl.le (hφK.intervalIntegrable_of_Icc hl.le)
      ((hKc.div_const 4).intervalIntegrable_of_Icc hl.le) fun s hs => ?_
    have h1 : 1 / 2 ≤ 1 + β * s := by
      rw [hβ]
      have : s / D ≤ 1 / 2 := by rw [div_le_iff₀ hD0]; linarith [hs.2]
      linarith [show -(1 / D) * s = -(s / D) by ring]
    have h2 : (1 / 4 : ℝ) ≤ (1 + β * s) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonpos_right h2 (hKle s hs)]
  obtain ⟨ν, hν, hνε⟩ : ∃ ν > 0, ν * ‖w‖ ^ 2 ≤ ε / 4 :=
    ⟨ε / (4 * (‖w‖ ^ 2 + 1)), by positivity, by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg ‖w‖]⟩
  have hfar := eventually_dist_end_le g hd hK hδ hη he hl.le (sub_pos.1 hR) (hmaps hlJ)
    (hgeo.hasDerivAt l hlJ) k (P l w) (ε := ε * (D - l) / 2) (by positivity)
  have hnear := (Continuous.tendsto' (f := fun h : ℝ => h • w) (by fun_prop) (0 : ℝ) 0
    (by simp)).eventually
    (hgeo.eventually_integral_sqrt_le hG hP hl.le hsub hunit 1 β hν)
  filter_upwards [hfar, hnear] with h e1 e2
  obtain ⟨hsm, hmem, hint⟩ := e2
  have hlen := riemannianEDist_symm_comp_le g he
    (c := fun s => variationPoint G (c s) ((1 + β * s) • P s (h • w))) isOpen_Ioo
    (hsm.of_le (by simp)) hl.le hsub hmem
  have hv0 : (1 + β * 0) • P 0 (h • w) = h • w := by simp [hP0]
  have hvl : (1 + β * l) • P l (h • w) = h • k • P l w := by
    rw [map_smul, hk, smul_comm]
  rw [hd, hv0, hvl] at hlen
  have hmono := ((ENNReal.ofReal_le_ofReal_iff (intervalIntegral.integral_nonneg hl.le
    fun s _ => Real.sqrt_nonneg _)).1 hlen).trans hint
  have hint2 : (∫ s in (0 : ℝ)..l, (β ^ 2 * (G (c 0) (P 0 (h • w)) (P 0 (h • w)) -
        G (c 0) (P 0 (h • w)) (deriv c 0) ^ 2) + (1 + β * s) ^ 2 *
          G (c s) (curvature G (c s) (P s (h • w)) (deriv c s) (P s (h • w))) (deriv c s))) =
      h ^ 2 * (β ^ 2 * l * (Q - S ^ 2) + ∫ s in (0 : ℝ)..l, (1 + β * s) ^ 2 * K s) := by
    rw [intervalIntegral.integral_congr (g := fun s => h ^ 2 * (β ^ 2 * (Q - S ^ 2)) +
      h ^ 2 * ((1 + β * s) ^ 2 * K s)) fun s hs => ?_]
    · rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hφK.intervalIntegrable_of_Icc hl.le).const_mul _), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, smul_eq_mul]
      ring
    · rw [uIcc_of_le hl.le] at hs
      simp only [hP0, ContinuousLinearMap.id_apply, K, hG.curvature_eq (hgeo.mem s (hsub hs))]
      simp only [map_smul, smul_apply, map_sub, map_add, smul_eq_mul,
        sub_apply, add_apply, Q, S]
      ring
  have hlin : G (c 0) (P 0 (h • w)) (deriv c 0) = h * S := by
    simp [hP0, S]
  have hnorm : ‖h • w‖ ^ 2 = h ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hint2, hlin, hnorm, sub_zero] at hmono
  have htri := dist_triangle (η D) (e.symm (variationPoint G (c l) (h • k • P l w)))
    (e.symm (variationPoint G (c 0) (h • w)))
  rw [dist_comm (e.symm (variationPoint G (c l) (h • k • P l w)))] at htri
  simp only [hc, Function.comp_apply] at hPl hSl
  rw [hPl, hSl] at e1
  have e4 : h * k * S + -(l * (β * (h * S))) = h * S := by rw [hk]; ring
  have e5 : h ^ 2 * (k ^ 2 * Q + ε * (D - l) / 2) / (2 * (D - l)) + h ^ 2 * (β ^ 2 * l * Q) / 2 =
      h ^ 2 / 2 * (Q / D + ε / 2) := by
    rw [hk, hβ]; field_simp; ring
  have h6 : 0 ≤ h ^ 2 * (β ^ 2 * l * S ^ 2) := by positivity
  have h7 := mul_le_mul_of_nonneg_left hKφ (sq_nonneg h)
  have h8 := mul_le_mul_of_nonneg_left hνε (sq_nonneg h)
  simp only [hc, Function.comp_apply] at htri hmono
  change _ ≤ D - h * S + h ^ 2 / 2 * (Q / D + (∫ s in (0 : ℝ)..l, K s) / 4 + ε)
  linarith

end Nonneg

variable (hK : ∀ e ∈ atlas E M, ∀ y ∈ e.target, ∀ u v : E, LinearIndependent ℝ ![u, v] →
  0 < sectionalCurvature (chartMetric g.inner e) y u v)

include hK

/-- **Strict convexity.** Under positive curvature the exhaustion is not constant on a segment. -/
theorem farFunction_exists_ne_of_isSeg [ProperSpace M] [NoncompactSpace M] (o : M) {γ : ℝ → M}
    {p q : M} (hγ : IsSeg γ p q) (hpq : p ≠ q) :
    ∃ t ∈ Icc (0 : ℝ) 1, farFunction o (γ t) ≠ farFunction o p := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  by_contra! hcon
  have hK0 := fun e he y hy u v huv => (hK e he y hy u v huv).le
  have hX : IsNonnegCurved M := isNonnegCurved_of_sectionalCurvature_nonneg g hd hK0
  set m := farFunction o p with hm
  obtain ⟨c, hc, hcg⟩ := exists_geodesic_of_isSeg g hd hγ
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set x := c (1 / 2) with hx
  set e := chartAt E x
  have he : e ∈ atlas E M := chart_mem_atlas E x
  have hxs : x ∈ e.source := mem_chart_source E x
  obtain ⟨-, -, -, -, J, hJ, hJm, hJg⟩ := (hcg _ hhalf).1.exists_chart he hxs
  set G := chartMetric g.inner e with hG'
  have hG : IsMetricOn G e.target := isMetricOn_chartMetric g he
  set y := e x
  set w := deriv (e ∘ c) (1 / 2) with hw
  have hw2 : G y w w = dist p q ^ 2 := (hcg _ hhalf).2 e he hxs
  have hw0 : w ≠ 0 := fun h => by
    rw [h] at hw2
    simp only [map_zero] at hw2
    exact pow_ne_zero 2 (dist_ne_zero.2 hpq) hw2.symm
  -- the ray and the chart piece
  obtain ⟨σ, hσ0, hσ, hσf⟩ := hX.exists_farFunction_ray o x
  obtain ⟨η, δ, hδ, hη, heta⟩ := exists_geodesic_halfLine g hd hσ
  have hη0 : η 0 = x := by rw [heta (self_mem_Ici), hσ0]
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1
    (((hη 0 (neg_lt_zero.2 hδ)).1.continuousAt).preimage_mem_nhds
      (e.open_source.mem_nhds (hη0.symm ▸ hxs)))
  set r' := min r δ
  have hr' : 0 < r' := lt_min hr hδ
  have hmapsr : MapsTo η (Ioo (-r') r') e.source := fun s hs => hrsub (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨(neg_le_neg (min_le_left r δ)).trans_lt hs.1, hs.2.trans_le (min_le_left r δ)⟩)
  have hgeor : IsGeodesicOn G e.target (e ∘ η) (Ioo (-r') r') :=
    IsGeodesicAt.isGeodesicOn_chart isOpen_Ioo
      (fun s hs => (hη s ((neg_le_neg (min_le_right r δ)).trans_lt hs.1)).1) he hmapsr
  obtain ⟨P, hP0, hP⟩ := hgeor.exists_isParallelAlong hG (a := -(r' / 2)) (b := r' / 2)
    (by linarith) (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) 0
    (ContinuousLinearMap.id ℝ E)
  obtain ⟨l, hl, hl2⟩ := exists_between (half_pos hr')
  have hmaps : MapsTo η (Ioo (-(r' / 2)) (r' / 2)) e.source :=
    hmapsr.mono_left (Ioo_subset_Ioo (by linarith) (by linarith))
  set S := G y w (deriv (e ∘ η) 0) with hS
  set K : ℝ → ℝ := fun s => G (e (η s)) (curvature G (e (η s)) (P s w) (deriv (e ∘ η) s) (P s w))
    (deriv (e ∘ η) s) with hKdef
  -- the comparison with the curve
  obtain ⟨C, hC, hdist⟩ := exists_dist_symm_le g hd he (e.map_source hxs)
  have key : ∀ D, 2 * l ≤ D → S = 0 ∧ 0 ≤ G y w w / D + (∫ s in (0 : ℝ)..l, K s) / 4 := by
    intro D hD
    suffices h : ∀ ε > 0, ∀ᶠ h in 𝓝 (0 : ℝ),
        S * h ≤ ((G y w w / D + (∫ s in (0 : ℝ)..l, K s) / 4) / 2 + ε) * h ^ 2 by
      obtain ⟨h1, h2⟩ := eq_zero_and_nonneg_of_mul_le_sq h
      exact ⟨h1, by linarith⟩
    intro ε hε
    have hvar := eventually_dist_variationPoint_le g hd hK0 hδ hη he
      (a := -(r' / 2)) (b := r' / 2) (by linarith [min_le_right r δ]) (by linarith) hl
      (by linarith) hmaps hP hP0 hD w hε
    rw [hη0] at hvar
    -- the quadratic curve follows `c` to second order
    have hshift : Tendsto (fun s : ℝ => s + 1 / 2) (𝓝 0) (𝓝 (1 / 2)) :=
      (continuous_add_const _).tendsto' 0 (1 / 2) (zero_add _)
    set q : ℝ → E := fun s => variationPoint G y (s • w) with hq
    have hqeq : q = fun s => y + s • w - (s ^ 2 / 2) • christoffel G y w w := funext fun s => by
      simp only [hq, variationPoint, ← christoffelCLM_apply, map_smul, smul_apply, smul_smul]
      module
    have dq : ∀ s, HasDerivAt q (w - s • christoffel G y w w) s := fun s => by
      rw [hqeq]
      exact ((((hasDerivAt_id s).smul_const w).const_add y).sub
        (((hasDerivAt_pow 2 s).div_const 2).smul_const _)).congr_deriv (by simp)
    have dq₁ : HasDerivAt (fun s : ℝ => w - s • christoffel G y w w) (-christoffel G y w w) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const _).const_sub w).congr_deriv (by simp)
    have hq0 : q 0 = y := by simp [hqeq]
    have hne := eventually_norm_sub_le_sq (a := fun s => (e ∘ c) (s + 1 / 2)) (b := q)
      (a₁ := fun s => deriv (e ∘ c) (s + 1 / 2)) (ε := ε / (2 * (C + 1)))
      ((hshift.eventually (hJg.isOpen.mem_nhds hJ)).mono fun s hs =>
        (hJg.hasDerivAt _ hs).comp_add_const s (1 / 2))
      (Eventually.of_forall dq) (by simp [hq0, y, hx]) (by simp [hw])
      (HasDerivAt.comp_add_const 0 (1 / 2) (by
        simpa [hw, y, hx] using hJg.hasDerivAt_deriv _ hJ)) dq₁ (by positivity)
    have hpair : Tendsto (fun s : ℝ => ((e ∘ c) (s + 1 / 2), q s)) (𝓝 0) (𝓝 (y, y)) := by
      refine (((hJg.hasDerivAt _ hJ).continuousAt.tendsto).comp hshift).prodMk_nhds ?_
      exact (dq 0).continuousAt.tendsto.trans_eq (by rw [hq0])
    filter_upwards [hvar, hne, hpair.eventually hdist,
      hshift.eventually (Icc_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) < 1 by norm_num)),
      hshift.eventually (hJg.isOpen.mem_nhds hJ)] with h e1 e2 e3 e4 e5
    simp only [Function.comp_apply, e.left_inv (hJm e5)] at e3
    have hfc : farFunction o (c (h + 1 / 2)) = m := by rw [hc e4]; exact hcon _ e4
    have hfx : farFunction o x = m := by rw [hx, hc hhalf]; exact hcon _ hhalf
    have hfD : farFunction o (η D) = m + D := by
      rw [heta (show D ∈ Ici (0 : ℝ) from le_trans (by linarith) hD), hσf D (by linarith), hfx]
    have h1 := _root_.LocalModels.farFunction_le_add o (η D) (e.symm (q h))
    have h2 := _root_.LocalModels.farFunction_le_add o (e.symm (q h)) (c (h + 1 / 2))
    rw [dist_comm] at e3
    have h3 : C * ‖q h - (e ∘ c) (h + 1 / 2)‖ ≤ ε / 2 * h ^ 2 := by
      rw [norm_sub_rev]
      refine (mul_le_mul_of_nonneg_left e2 hC).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg h)
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    simp only [Function.comp_apply] at h3
    nlinarith
  obtain ⟨hS0, -⟩ := key (2 * l) le_rfl
  -- the curvature term is negative
  have hgeo2 := hgeor.mono (J' := Ioo (-(r' / 2)) (r' / 2)) isOpen_Ioo
    (Ioo_subset_Ioo (by linarith) (by linarith))
  have hsub : Icc 0 l ⊆ Ioo (-(r' / 2)) (r' / 2) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hKc : ContinuousOn K (Icc 0 l) :=
    hG.continuousOn_apply_curvature (c := e ∘ η) ((hgeo2.contDiffOn hG).1.continuousOn.mono hsub)
      (fun s hs => hgeo2.mem s (hsub hs))
      (((hP.contDiffOn hgeo2 hG).continuousOn.mono hsub).clm_apply continuousOn_const)
      ((hgeo2.contDiffOn hG).2.continuousOn.mono hsub)
  have hKle : ∀ s ∈ Icc 0 l, K s ≤ 0 := fun s hs => by
    have hy := hgeo2.mem s (hsub hs)
    have h1 := hG.apply_curvature_nonneg hy (fun u v => hK0 e he _ hy u v) (P s w)
      (deriv (e ∘ η) s)
    have h2 := hG.apply_curvature_swap hy (P s w) (deriv (e ∘ η) s) (P s w) (deriv (e ∘ η) s)
    simp only [hKdef, Function.comp_apply] at h1 h2 ⊢
    linarith
  have hind : LinearIndependent ℝ ![w, deriv (e ∘ η) 0] := by
    rw [LinearIndependent.pair_iff' hw0]
    intro a ha
    have hu : G (e (η 0)) (deriv (e ∘ η) 0) (deriv (e ∘ η) 0) = 1 :=
      (hη 0 (neg_lt_zero.2 hδ)).2 e he (hη0.symm ▸ hxs)
    rw [hη0, ← ha] at hu
    rw [hS, ← ha] at hS0
    simp only [map_smul, smul_apply, smul_eq_mul] at hu hS0
    rw [hS0, mul_zero] at hu
    exact zero_ne_one hu
  have hK00 : K 0 < 0 := by
    have hy : y ∈ e.target := e.map_source hxs
    have h1 := hK e he y hy w _ hind
    rw [sectionalCurvature, div_pos_iff] at h1
    have hden := gram_pos _ (hG.symm y) (hG.pos y hy) hind
    rcases h1 with ⟨h1, -⟩ | ⟨-, h1⟩
    · simp only [hKdef, hP0, ContinuousLinearMap.id_apply, hη0]
      exact neg_pos.1 h1
    · linarith
  have hI : (∫ s in (0 : ℝ)..l, K s) < 0 := by
    have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hl hKc
      continuousOn_const (fun s hs => hKle s (Ioc_subset_Icc_self hs))
      ⟨0, left_mem_Icc.2 hl.le, hK00⟩
    simpa using this
  set I := ∫ s in (0 : ℝ)..l, K s with hI'
  set D := max (2 * l) (G y w w / (-I) * 4 + 1)
  obtain ⟨-, h2⟩ := key D (le_max_left _ _)
  have hD : 0 < D := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have h3 : G y w w / (-I) * 4 < D := (lt_add_one _).trans_le (le_max_right _ _)
  rw [div_mul_eq_mul_div, div_lt_iff₀ (neg_pos.2 hI)] at h3
  rw [div_add' _ _ _ hD.ne', le_div_iff₀ hD, zero_mul] at h2
  linarith

/-- **One minimum.** Under positive curvature the exhaustion attains its least value once. -/
theorem exists_farFunction_strict_minimum [ProperSpace M] [NoncompactSpace M] (o : M) :
    ∃ p, ∀ x ≠ p, farFunction o p < farFunction o x := by
  have hX : IsNonnegCurved M := isNonnegCurved_of_sectionalCurvature_nonneg g hd
    fun e he y hy u v huv => (hK e he y hy u v huv).le
  have hc := (_root_.LocalModels.lipschitzWith_farFunction o).continuous
  obtain ⟨p, -, hp⟩ := (hX.isCompact_setOf_farFunction_le o 0).exists_isMinOn
    ⟨o, (_root_.LocalModels.farFunction_self o).le⟩ hc.continuousOn
  have hp0 : farFunction o p ≤ 0 :=
    (hp (a := o) (_root_.LocalModels.farFunction_self o).le).trans
      (_root_.LocalModels.farFunction_self o).le
  have hmin : ∀ x, farFunction o p ≤ farFunction o x := fun x => by
    rcases le_total (farFunction o x) 0 with h | h
    · exact hp h
    · exact hp0.trans h
  refine ⟨p, fun x hx => (hmin x).lt_of_ne fun heq => ?_⟩
  obtain ⟨γ, hγ⟩ := hX.exists_seg p x
  obtain ⟨t, ht, hne⟩ := farFunction_exists_ne_of_isSeg g hd hK o hγ (Ne.symm hx)
  refine hne (le_antisymm ?_ (hmin _))
  have := hX.farFunction_le o hγ ht
  rw [← heq] at this
  linarith

end Riemannian
