/-
The splitting along a line is smooth.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Line
import Canon.Lemmas.Riemannian.Geodesic.NormalBall
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.ParallelFunction
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.Toponogov

/-!
# The smooth splitting along a line

In a Riemannian manifold whose distance splits off a real factor `b`, the function `b` is affine
along short geodesics and is a combination of two squared distances, so it is smooth with
vanishing Hessian; its gradient has length one and is annihilated by the curvature
(`Riemannian.contMDiff_of_splitting`, `Riemannian.parallel_of_splitting`).  With non-negative
sectional curvature this happens as soon as there is a line
(`Riemannian.exists_parallel_function_of_line`); in dimension two the curvature is then zero
(`Riemannian.sectionalCurvature_eq_zero_of_line`).
-/

open Set Filter Bundle Metric
open scoped Topology ContDiff Manifold ENNReal

set_option maxSynthPendingDepth 3

namespace LocalModels

/-- In a product with the real line the coordinate of the factor is affine along segments. -/
theorem affine_of_splitting {X : Type*} [MetricSpace X] {b : X → ℝ} {P : X → X}
    (hsq : ∀ x y, dist x y ^ 2 = (b x - b y) ^ 2 + dist (P x) (P y) ^ 2) {x z y : X} {t L : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hxz : dist x z ≤ t * L) (hzy : dist z y ≤ (1 - t) * L)
    (hxy : L ≤ dist x y) : b z = (1 - t) * b x + t * b y := by
  have h1 := hsq x z
  have h2 := hsq z y
  have h3 := hsq x y
  have k1 := pow_le_pow_left₀ dist_nonneg hxz 2
  have k2 := pow_le_pow_left₀ dist_nonneg hzy 2
  have hL : 0 ≤ L := by
    nlinarith [dist_nonneg (x := x) (y := z), dist_nonneg (x := z) (y := y)]
  have k3 := pow_le_pow_left₀ hL hxy 2
  have k4 : dist (P x) (P y) ^ 2 ≤ (dist (P x) (P z) + dist (P z) (P y)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (dist_triangle _ _ _) 2
  have key : ((1 - t) * (b x - b z) - t * (b z - b y)) ^ 2 ≤ 0 := by
    rw [h1] at k1
    rw [h2] at k2
    rw [h3] at k3
    have m1 := mul_le_mul_of_nonneg_left k1 (sub_nonneg.2 ht.2)
    have m2 := mul_le_mul_of_nonneg_left k2 ht.1
    have m3 := mul_le_mul_of_nonneg_left (k3.trans (add_le_add le_rfl k4))
      (mul_nonneg ht.1 (sub_nonneg.2 ht.2))
    linarith [sq_nonneg ((1 - t) * dist (P x) (P z) - t * dist (P z) (P y))]
  have := sq_nonpos_iff _ |>.1 key
  linarith

end LocalModels

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open _root_.LocalModels (IsNonnegCurved)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
  {b : M → ℝ} {P : M → M}

/-- **The coordinate of a split real factor is smooth.** -/
theorem contMDiff_of_splitting
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y))
    (hsq : ∀ x y, dist x y ^ 2 = (b x - b y) ^ 2 + dist (P x) (P y) ^ 2)
    (hsurj : ∀ x u, ∃ y, b y = u ∧ P y = P x) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ b := fun x => by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨r, Ex, Lg, W, ρ, hρ, hW, hX, hWs, hball⟩ := exists_normalBall g x
  set e := chartAt E x
  have he : e ∈ atlas E M := chart_mem_atlas E x
  obtain ⟨d, hd0, hdW⟩ := Metric.mem_nhds_iff.1 hW
  set u := min d ρ / 4 with hu
  have hu0 : 0 < u := div_pos (lt_min hd0 hρ) four_pos
  obtain ⟨z, hz, hzP⟩ := hsurj x (b x + u)
  have hxz : dist z x = u := by
    have := hsq z x
    rw [hz, hzP, dist_self, add_sub_cancel_left, zero_pow two_ne_zero, add_zero] at this
    exact (pow_left_inj₀ dist_nonneg hu0.le two_ne_zero).1 this
  have hzW : z ∈ W := hdW (by
    rw [mem_ball, hxz]; linarith [min_le_left d ρ])
  have hxW : x ∈ W := mem_of_mem_nhds hW
  -- near `x` a squared distance from a point of `W` is smooth
  set O : Set E := e.target ∩ e.symm ⁻¹' ball x u with hO
  have hOo : IsOpen O := e.continuousOn_symm.isOpen_inter_preimage e.open_target isOpen_ball
  have hsm : ∀ p ∈ W, dist p x ≤ u →
      ContDiffOn ℝ ∞ (fun q => dist p (e.symm q) ^ 2) O := fun p hp hpx => by
    obtain ⟨hpb, -, hexp⟩ := hball p hp
    have hG := isMetricOn_chartMetric g he
    have hmap : ∀ q ∈ O, (e p, q) ∈ (fun z : E × E => (z.1, Ex z)) '' (ball (e x) r ×ˢ ball 0 r) ∧
        dist p (e.symm q) ^ 2 = chartMetric g.inner e (e p) (Lg (e p, q)) (Lg (e p, q)) := by
      intro q hq
      have hlt : Manifold.riemannianEDist 𝓘(ℝ, E) p (e.symm q) < ENNReal.ofReal ρ := by
        rw [hd]
        refine (ENNReal.ofReal_lt_ofReal_iff hρ).2 ((dist_triangle p x _).trans_lt ?_)
        linarith [(dist_comm x (e.symm q)).trans_lt hq.2, min_le_right d ρ]
      obtain ⟨v, hv, hqv, hdv⟩ := hexp _ hlt
      have hqE : q = Ex (e p, v) := by
        rw [← e.right_inv hq.1, hqv, e.right_inv (hX.mem hpb hv)]
      refine ⟨⟨(e p, v), ⟨hpb, hv⟩, by simp [hqE]⟩, ?_⟩
      have hl : Lg (e p, q) = v := hqE ▸ hX.log_exp (e p, v) ⟨hpb, hv⟩
      rw [hl]
      rw [hd, ENNReal.ofReal_eq_ofReal_iff dist_nonneg (Real.sqrt_nonneg _)] at hdv
      rw [hdv, Real.sq_sqrt]
      rcases eq_or_ne v 0 with rfl | hv0
      · simp
      · exact (hG.pos _ (hX.ball_subset hpb) v hv0).le
    have hL : ContDiffOn ℝ ∞ (fun q => Lg (e p, q)) O :=
      hX.contDiffOn_log.comp (contDiffOn_const.prodMk contDiffOn_id) fun q hq => (hmap q hq).1
    exact ((contDiffOn_const.clm_apply hL).clm_apply hL).congr fun q hq => (hmap q hq).2
  have hcd : ContDiffOn ℝ ∞ (b ∘ e.symm) O :=
    (contDiffOn_const (c := b x)).add ((((hsm x hxW (by rw [dist_self]; exact hu0.le)).sub
      (hsm z hzW hxz.le)).add (contDiffOn_const (c := u ^ 2))).div_const (2 * u)) |>.congr
      fun q _ => by
        have h1 := hsq x (e.symm q)
        have h2 := hsq z (e.symm q)
        rw [hzP, hz] at h2
        simp only [Function.comp_apply]
        rw [← sub_eq_iff_eq_add', eq_div_iff (by positivity)]
        linear_combination h2 - h1
  have hxO : e x ∈ O := ⟨e.map_source (mem_chart_source E x), by
    rw [mem_preimage, e.left_inv (mem_chart_source E x)]; exact mem_ball_self hu0⟩
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ((b ∘ e.symm) ∘ e) x :=
    (contMDiffAt_iff_contDiffAt.2 (hcd.contDiffAt (hOo.mem_nhds hxO))).comp x
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) (mem_chart_source E x))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds (mem_chart_source E x)] with y hy
  simp [e.left_inv hy]

/-- **The gradient of a split real factor is parallel**: in every chart the Hessian vanishes and
the gradient is a unit vector annihilated by the curvature. -/
theorem parallel_of_splitting
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y))
    (hsq : ∀ x y, dist x y ^ 2 = (b x - b y) ^ 2 + dist (P x) (P y) ^ 2)
    (hsurj : ∀ x u, ∃ y, b y = u ∧ P y = P x) {e : OpenPartialHomeomorph M E}
    (he : e ∈ atlas E M) {y : E} (hy : y ∈ e.target) :
    (∀ u v, fderiv ℝ (fderiv ℝ (b ∘ e.symm)) y u v =
        fderiv ℝ (b ∘ e.symm) y (christoffel (chartMetric g.inner e) y u v)) ∧
      ∃ T, chartMetric g.inner e y T T = 1 ∧
        (∀ v, chartMetric g.inner e y T v = fderiv ℝ (b ∘ e.symm) y v) ∧
        ∀ u v w, chartMetric g.inner e y (curvature (chartMetric g.inner e) y u v w) T = 0 := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hG := isMetricOn_chartMetric g he
  set G := chartMetric g.inner e with hGdef
  have hf : ContDiffOn ℝ ∞ (b ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiff_of_splitting g hd hsq hsurj).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)))
  have hnn : ∀ z ∈ e.target, ∀ v, 0 ≤ G z v v := fun z hz v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hG.pos z hz v hv).le
  -- short radial geodesics at a point
  have local_ : ∀ z ∈ e.target, ∃ (r : ℝ) (Ex Lg : E × E → E), IsExpNear G e.target z r Ex Lg ∧
      ∃ δ > 0, δ ≤ r ∧ (∀ w ∈ ball (0 : E) δ,
        dist (e.symm z) (e.symm (Ex (z, w))) = √(G z w w) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          b (e.symm (Ex (z, t • w))) =
            (1 - t) * b (e.symm z) + t * b (e.symm (Ex (z, w)))) ∧
        ∃ η > 0, ∀ p, dist (e.symm z) p < η → ∃ w ∈ ball (0 : E) δ, p = e.symm (Ex (z, w)) := by
    intro z hz
    obtain ⟨r, Ex, Lg, hE⟩ := exists_isExpNear hG hz
    have hzr : z ∈ ball z r := mem_ball_self hE.pos
    obtain ⟨k, hk, hkG⟩ := LocalModels.exists_pos_mul_sq_le (G z) (hG.pos z hz)
    set ρ := √k * (r / 2) with hρdef
    have hρ0 : 0 < ρ := mul_pos (Real.sqrt_pos.2 hk) (half_pos hE.pos)
    have hnorm : ∀ v, √k * ‖v‖ ≤ √(G z v v) := fun v => by
      rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hk.le]
      exact Real.sqrt_le_sqrt (hkG v)
    have hρb : ∀ v, √(G z v v) ≤ ρ → v ∈ ball (0 : E) r := fun v hv => by
      rw [mem_ball_zero_iff]
      have := le_of_mul_le_mul_left ((hnorm v).trans hv) (Real.sqrt_pos.2 hk)
      linarith [hE.pos]
    obtain ⟨δ₀, hδ₀, hδ₀G⟩ := Metric.eventually_nhds_iff.1
      ((((G z).continuous₂.comp (continuous_id.prodMk continuous_id)).sqrt.tendsto (0 : E)).eventually
        (Iio_mem_nhds (show √(G z (0 : E) 0) < ρ by simpa using hρ0)))
    set δ := min δ₀ r
    have hδ : 0 < δ := lt_min hδ₀ hE.pos
    refine ⟨r, Ex, Lg, hE, δ, hδ, min_le_right _ _, fun w hw => ?_, ?_⟩
    · have hwr : w ∈ ball (0 : E) r := ball_subset_ball (min_le_right _ _) hw
      set J : Set ℝ := {t : ℝ | t • w ∈ ball (0 : E) r} with hJ
      have hsub : ∀ t ∈ Icc (0 : ℝ) 1, t • w ∈ ball (0 : E) δ := fun t ht => by
        rw [mem_ball_zero_iff] at hw ⊢
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt hw
      have hdist : ∀ t ∈ Icc (0 : ℝ) 1,
          dist (e.symm z) (e.symm (Ex (z, t • w))) = t * √(G z w w) := fun t ht => by
        have htb := ball_subset_ball (min_le_right δ₀ r) (hsub t ht)
        have hlt : √(G z (t • w) (t • w)) < ρ := hδ₀G (ball_subset_ball (min_le_left δ₀ r) (hsub t ht))
        have hle := hE.riemannianEDist_exp_le g he hzr htb
        obtain ⟨v, hv, hev, hdv⟩ := hE.exists_eq_exp_of_edist_lt g he hzr hρb
          (hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ0).2 hlt))
        have hvt : v = t • w := by
          have h1 := e.symm.injOn (hE.mem hzr htb) (hE.mem hzr hv) hev
          exact (hE.log_exp (z, v) ⟨hzr, hv⟩).symm.trans
            ((congrArg (fun q => Lg (z, q)) h1.symm).trans (hE.log_exp (z, t • w) ⟨hzr, htb⟩))
        rw [hvt, hd, ENNReal.ofReal_eq_ofReal_iff dist_nonneg (Real.sqrt_nonneg _)] at hdv
        simp only [map_smul, smul_apply, smul_eq_mul] at hdv
        rw [hdv, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg t), Real.sqrt_mul_self ht.1]
      refine ⟨by simpa using hdist 1 (right_mem_Icc.2 zero_le_one), fun t ht => ?_⟩
      have hgeo := hE.geodesic z hzr w
      have hJc : IsPreconnected J :=
        ((convex_ball (0 : E) r).linear_preimage (LinearMap.toSpanSingleton ℝ E w)).isPreconnected
      have hIJ : Icc (0 : ℝ) 1 ⊆ J := fun s hs =>
        ball_subset_ball (min_le_right δ₀ r) (hsub s hs)
      have h2 := riemannianEDist_symm_comp_le g he (c := fun s : ℝ => Ex (z, s • w)) hgeo.isOpen
        ((hgeo.contDiffOn hG).1.of_le (by simp)) ht.2
        (fun s hs => hIJ ⟨ht.1.trans hs.1, hs.2⟩)
        fun s hs => hgeo.mem s (hIJ ⟨ht.1.trans hs.1, hs.2⟩)
      rw [intervalIntegral.integral_congr (g := fun _ => √(G z w w)) fun s hs => by
        rw [uIcc_of_le ht.2] at hs
        show √_ = _
        rw [hgeo.speed_eq hG hJc (hIJ ⟨ht.1.trans hs.1, hs.2⟩) (hIJ (left_mem_Icc.2 zero_le_one)),
          hE.deriv_zero z hzr w, zero_smul, hE.map_zero z hzr],
        intervalIntegral.integral_const, smul_eq_mul, hd,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 ht.2) (Real.sqrt_nonneg _)),
        one_smul] at h2
      exact _root_.LocalModels.affine_of_splitting hsq ht (hdist t ht).le h2
        (by simpa using (hdist 1 (right_mem_Icc.2 zero_le_one)).ge)
    · refine ⟨min ρ (√k * δ), lt_min hρ0 (mul_pos (Real.sqrt_pos.2 hk) hδ), fun p hp => ?_⟩
      obtain ⟨v, -, hpv, hdv⟩ := hE.exists_eq_exp_of_edist_lt g he hzr hρb (y := p)
        (by rw [hd]; exact (ENNReal.ofReal_lt_ofReal_iff hρ0).2 (hp.trans_le (min_le_left _ _)))
      rw [hd, ENNReal.ofReal_eq_ofReal_iff dist_nonneg (Real.sqrt_nonneg _)] at hdv
      refine ⟨v, mem_ball_zero_iff.2 (lt_of_mul_lt_mul_left ?_ (Real.sqrt_nonneg k)), hpv⟩
      exact (hnorm v).trans_lt (hdv ▸ hp.trans_le (min_le_right _ _))
  have hhess : ∀ z ∈ e.target, ∀ u v, fderiv ℝ (fderiv ℝ (b ∘ e.symm)) z u v =
      fderiv ℝ (b ∘ e.symm) z (christoffel G z u v) := fun z hz => by
    obtain ⟨r, Ex, Lg, hE, δ, hδ, hδr, hrad, -⟩ := local_ z hz
    exact (hE.hess_eq_zero_of_affine hG hf hδ hδr fun w hw => (hrad w hw).2).1
  obtain ⟨T, hT, hR⟩ := hG.exists_gradient hf hhess hy
  refine ⟨hhess y hy, T, ?_, hT, hR⟩
  obtain ⟨r, Ex, Lg, hE, δ, hδ, hδr, hrad, η, hη, hnear⟩ := local_ y hy
  have hslope := (hE.hess_eq_zero_of_affine hG hf hδ hδr fun w hw => (hrad w hw).2).2
  have hlip : ∀ p q, |b p - b q| ≤ dist p q := fun p q =>
    abs_le_of_sq_le_sq (by nlinarith [hsq p q, sq_nonneg (dist (P p) (P q))]) dist_nonneg
  set a := √(G y T T) with ha
  have ha2 : a ^ 2 = G y T T := Real.sq_sqrt (hnn y hy T)
  have hle : a ≤ 1 := by
    -- the slope in the direction of the gradient is at most one
    set s := δ / 2 / (‖T‖ + 1) with hs
    have hs0 : 0 < s := by positivity
    have hsT : s • T ∈ ball (0 : E) δ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hs, div_mul_eq_mul_div,
        div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg T]
    have h1 := hlip (e.symm (Ex (y, s • T))) (e.symm y)
    rw [show b (e.symm (Ex (y, s • T))) - b (e.symm y) = fderiv ℝ (b ∘ e.symm) y (s • T) from
      (hslope _ hsT).symm, dist_comm, (hrad _ hsT).1, ← hT] at h1
    simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc, ← ha2] at h1
    rw [abs_of_nonneg (by positivity), Real.sqrt_mul (mul_self_nonneg s),
      Real.sqrt_mul_self hs0.le, Real.sqrt_sq (Real.sqrt_nonneg _)] at h1
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos hs0 (mul_pos (zero_lt_one.trans hcon) (sub_pos.2 hcon))]
  have hge : 1 ≤ a := by
    -- along the line through the point the slope is one
    obtain ⟨p, hp, hpP⟩ := hsurj (e.symm y) (b (e.symm y) + η / 2)
    have hdp : dist (e.symm y) p = η / 2 := by
      have := hsq (e.symm y) p
      rw [hp, hpP, dist_self, sub_add_cancel_left, neg_sq, zero_pow two_ne_zero, add_zero] at this
      exact (pow_left_inj₀ dist_nonneg (half_pos hη).le two_ne_zero).1 this
    obtain ⟨w, hw, hpw⟩ := hnear p (by linarith)
    have h1 : G y T w = η / 2 := by
      rw [hT, hslope w hw]
      show b (e.symm (Ex (y, w))) - b (e.symm y) = η / 2
      rw [← hpw, hp]
      ring
    have h2 : √(G y w w) = η / 2 := by rw [← (hrad w hw).1, ← hpw, hdp]
    have h3 := apply_le_sqrt_mul_sqrt (G y) (hG.symm y) (hG.pos y hy) T w
    rw [h1, h2, ← ha] at h3
    exact le_of_mul_le_mul_right (by rwa [one_mul]) (half_pos hη)
  rw [← ha2, le_antisymm hle hge, one_pow]

/-- **The splitting theorem, smooth form.** A complete manifold of non-negative sectional
curvature with a line has a function with unit parallel gradient, annihilated by the curvature,
that splits off a real factor from the distance. -/
theorem exists_parallel_function_of_line [ProperSpace M]
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y))
    (hK : ∀ e ∈ atlas E M, ∀ y ∈ e.target, ∀ u v : E, LinearIndependent ℝ ![u, v] →
      0 ≤ sectionalCurvature (chartMetric g.inner e) y u v)
    {γ : ℝ → M} (hγ : Isometry γ) (o : M) :
    ∃ (b : M → ℝ) (P : M → M), b o = 0 ∧ (∀ x, b (P x) = 0) ∧ (∀ x, b x = 0 → P x = x) ∧
      (∀ x y, dist x y ^ 2 = (b x - b y) ^ 2 + dist (P x) (P y) ^ 2) ∧
      (∀ x u, ∃ y, b y = u ∧ P y = P x) ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ b ∧
      ∀ e ∈ atlas E M, ∀ y ∈ e.target,
        (∀ u v, fderiv ℝ (fderiv ℝ (b ∘ e.symm)) y u v =
            fderiv ℝ (b ∘ e.symm) y (christoffel (chartMetric g.inner e) y u v)) ∧
          ∃ T, chartMetric g.inner e y T T = 1 ∧
            (∀ v, chartMetric g.inner e y T v = fderiv ℝ (b ∘ e.symm) y v) ∧
            ∀ u v w, chartMetric g.inner e y (curvature (chartMetric g.inner e) y u v w) T = 0 := by
  obtain ⟨b, P, h1, h2, h3, h4, h5⟩ := _root_.LocalModels.exists_splitting_of_line
    (isNonnegCurved_of_sectionalCurvature_nonneg g hd hK) hγ o
  exact ⟨b, P, h1, h2, h3, h4, h5, contMDiff_of_splitting g hd h4 h5,
    fun e he y hy => parallel_of_splitting g hd h4 h5 he hy⟩

/-- **A complete surface of non-negative curvature with a line is flat.** -/
theorem sectionalCurvature_eq_zero_of_line [ProperSpace M]
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y))
    (hK : ∀ e ∈ atlas E M, ∀ y ∈ e.target, ∀ u v : E, LinearIndependent ℝ ![u, v] →
      0 ≤ sectionalCurvature (chartMetric g.inner e) y u v)
    (h2 : Module.finrank ℝ E = 2) {γ : ℝ → M} (hγ : Isometry γ)
    {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) {y : E} (hy : y ∈ e.target) (u v : E) :
    sectionalCurvature (chartMetric g.inner e) y u v = 0 := by
  obtain ⟨b, P, -, -, -, -, -, -, hpar⟩ := exists_parallel_function_of_line g hd hK hγ (γ 0)
  obtain ⟨-, T, hT, -, hR⟩ := hpar e he y hy
  exact (isMetricOn_chartMetric g he).sectionalCurvature_eq_zero_of_finrank_two hy h2
    (fun h => by simp [h] at hT) hR u v

end Riemannian
