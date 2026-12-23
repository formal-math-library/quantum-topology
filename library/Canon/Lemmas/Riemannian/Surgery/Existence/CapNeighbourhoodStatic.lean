/-
The canonical neighbourhoods of a cap when it is put in.
-/
import Canon.Lemmas.Riemannian.Geometrisation.ChartDistance
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.CapCoordinates
import Canon.Lemmas.Riemannian.PositiveRicci.ScalarContractions
import Canon.Lemmas.Riemannian.Surgery.Existence.CapCurvature
import Canon.Lemmas.Riemannian.Surgery.Necks.SurgeryCap
import Canon.Lemmas.Riemannian.Surgery.Necks.DerivativeBound
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.FarLimit

/-!
# Canonical neighbourhoods of a new cap

Far out the standard cap is a cylinder, so a surgery cap of small quality has necks about its
large spheres. The ball inside such a sphere is a cap about each of its points, and on a ball of
given radius the scalar curvature is comparable with the scale of the cap and the derivatives of
the curvature are bounded at that scale.

* `Riemannian.Surgery.exists_curvature_bounds_surgeryCap`: the bounds at the scale of the cap.
* `Riemannian.Surgery.exists_isCapPoint_surgeryCap`: the cap.
* `Riemannian.Surgery.exists_isCanonicalAt_surgeryCap`: the neighbourhoods.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Bundle Set Filter Metric

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The squared norm of the Ricci tensor is bounded by that of the curvature. -/
theorem tensorInner_ric_le_derivSq_zero (hg : IsMetricOn g U) (hy : y ∈ U) :
    tensorInner g (ric g) (ric g) y ≤ (n : ℝ) ^ 2 * derivSq g 0 y := by
  rw [← compInner_two]
  exact compSq_covIter_ricComp_le hg hy 0

end Coord

namespace Surgery

open Coord (Space)
open StandardCap (capCoord isMetricOn_capCoord)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {Q : ℝ}

/-- The rates of canonical neighbourhoods at a point, from bounds of the derivatives of the
curvature at a scale `Q` that is at most a multiple of the scalar curvature. -/
theorem bounds_of_derivSq_le {p : M} {B a : ℝ} (hQ : 0 < Q) (hB : 1 ≤ B) (ha : 1 ≤ a)
    (hQR : Q ≤ a * Global.scal g p) (hk : ∀ k ≤ 2, Global.derivSq g k p ≤ B * Q ^ (2 + k)) :
    Q ≤ 81 * B * a ^ 3 * Global.scal g p ∧ Global.scal g p ≤ 81 * B * a ^ 3 * Q ∧
      Global.gradInner g (Global.scal g) (Global.scal g) p ≤
        81 * B * a ^ 3 * Global.scal g p ^ 3 ∧
      |Global.lap g (Global.scal g) p + 2 * Global.ricNormSq g p| ≤
        81 * B * a ^ 3 * Global.scal g p ^ 2 := by
  have hm := Global.isMetricOn_chartG g p
  have hy := Global.chartPt_mem (M := M) (n := 3) p
  set e := chartAt (Space 3) p
  have hev : Global.scal g ∘ e.symm =ᶠ[𝓝 (Global.chartPt p)] Coord.scal (Global.chartG g p) := by
    filter_upwards [e.open_target.mem_nhds hy] with w hw
    rw [Function.comp_apply, Global.scal_eq g (chart_mem_atlas _ p) (e.map_target hw),
      e.right_inv hw]
    rfl
  have hgrad : Global.gradInner g (Global.scal g) (Global.scal g) p =
      Coord.gradInner (Global.chartG g p) (Coord.scal (Global.chartG g p))
        (Coord.scal (Global.chartG g p)) (Global.chartPt p) := by
    simp only [Global.gradInner, Coord.gradInner, e, Coord.pd_congr hev]
  have hlapeq : Global.lap g (Global.scal g) p =
      Coord.lap (Global.chartG g p) (Coord.scal (Global.chartG g p)) (Global.chartPt p) :=
    Entropy.lap_congr hev
  have hR0 : 0 < Global.scal g p := pos_of_mul_pos_right (hQ.trans_le hQR) (by positivity)
  have ha3 : a ≤ a ^ 3 := le_self_pow₀ ha (by norm_num)
  have hC : 9 * B ≤ 81 * B * a ^ 3 := by nlinarith [one_le_pow₀ ha (n := 3)]
  have hB2 : ∀ q : ℝ, B * q ^ 2 ≤ (B * q) ^ 2 := fun q => by
    nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans hB) (sub_nonneg.2 hB)) (sq_nonneg q)]
  refine ⟨hQR.trans (mul_le_mul_of_nonneg_right (by nlinarith) hR0.le), ?_, ?_, ?_⟩
  · have h1 : Global.scal g p ^ 2 ≤ (9 * B * Q) ^ 2 := by
      refine (Coord.sq_scal_le_derivSq_zero hm hy).trans ?_
      refine (mul_le_mul_of_nonneg_left (hk 0 (by norm_num)) (by positivity)).trans ?_
      push_cast
      nlinarith [hB2 Q]
    exact (le_abs_self _).trans ((abs_le_of_sq_le_sq h1 (by positivity)).trans
      (mul_le_mul_of_nonneg_right hC hQ.le))
  · rw [hgrad]
    refine ((Coord.gradInner_scal_le_derivSq_one hm hy).trans
      (mul_le_mul_of_nonneg_left (hk 1 (by norm_num)) (by positivity))).trans ?_
    have h3 : Q ^ 3 ≤ a ^ 3 * Global.scal g p ^ 3 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hQ.le hQR 3
    refine le_trans (le_of_eq (by push_cast; ring)) (le_trans
      (mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 81 * B)) (le_of_eq (by ring)))
  · have h2 : Q ^ 2 ≤ a ^ 3 * Global.scal g p ^ 2 := by
      refine (pow_le_pow_left₀ hQ.le hQR 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by norm_num)) (sq_nonneg _)
    have hlap : |Global.lap g (Global.scal g) p| ≤ 27 * B * Q ^ 2 := by
      rw [hlapeq]
      refine abs_le_of_sq_le_sq (((Coord.sq_lap_scal_le hm hy).trans
        (mul_le_mul_of_nonneg_left (hk 2 le_rfl) (by positivity))).trans ?_) (by positivity)
      push_cast
      nlinarith [hB2 (Q ^ 2)]
    have hric : |Global.ricNormSq g p| ≤ 9 * B * Q ^ 2 := by
      rw [abs_of_nonneg (show 0 ≤ Global.ricNormSq g p from
        Coord.tensorInner_self_nonneg hm hy _)]
      refine (Coord.tensorInner_ric_le_derivSq_zero hm hy).trans
        ((mul_le_mul_of_nonneg_left (hk 0 (by norm_num)) (by positivity)).trans (le_of_eq ?_))
      push_cast
      ring
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    refine le_trans (add_le_add hlap (mul_le_mul_of_nonneg_left hric zero_le_two)) ?_
    calc 27 * B * Q ^ 2 + 2 * (9 * B * Q ^ 2) ≤ 81 * B * Q ^ 2 := by
          nlinarith [mul_nonneg (zero_le_one.trans hB) (sq_nonneg Q)]
      _ ≤ _ := by
          rw [mul_assoc (81 * B)]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Bounds at the scale of the cap.** On a ball of given radius of a cap of small quality the
scalar curvature is comparable with the scale and the two rates of canonical neighbourhoods are
bounded. -/
theorem exists_curvature_bounds_surgeryCap (R : ℝ) :
    ∃ δ₀ > 0, ∃ C ≥ (1 : ℝ), ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {δ Q : ℝ} {ψ : Space 3 → M}, IsSurgeryCap g δ Q ψ → 0 < δ → δ ≤ δ₀ → 0 < Q →
      ∀ z ∈ closedBall (0 : Space 3) R,
        Q ≤ C * Global.scal g (ψ z) ∧ Global.scal g (ψ z) ≤ C * Q ∧
        Global.gradInner g (Global.scal g) (Global.scal g) (ψ z) ≤
          C * Global.scal g (ψ z) ^ 3 ∧
        |Global.lap g (Global.scal g) (ψ z) + 2 * Global.ricNormSq g (ψ z)| ≤
          C * Global.scal g (ψ z) ^ 2 := by
  obtain ⟨δ₁, hδ₁, c, hc, hlow⟩ := exists_le_scal_surgeryCap R
  obtain ⟨δ₂, hδ₂, D₀, hbd⟩ := StandardCap.exists_bounds_of_close R 2
  set B := max D₀ 1 with hBdef
  set a := max c⁻¹ 1
  have ha : 1 ≤ a := le_max_right _ _
  have hB : 1 ≤ B := le_max_right _ _
  refine ⟨min (min δ₁ δ₂) (min 1 (|R| + 1)⁻¹), lt_min (lt_min hδ₁ hδ₂)
    (lt_min one_pos (by positivity)), 81 * B * a ^ 3, ?_,
    fun {M} _ _ _ g {δ Q ψ} hψ hδ hδ₀ hQ z hz => ?_⟩
  · exact le_trans (by norm_num) (mul_le_mul (mul_le_mul (le_refl (81 : ℝ)) hB zero_le_one
      (by norm_num)) (one_le_pow₀ ha) zero_le_one (by positivity))
  simp only [le_min_iff] at hδ₀
  obtain ⟨⟨hle1, hle2⟩, hδ1, hR⟩ := hδ₀
  have hsub : closedBall (0 : Space 3) R ⊆ Metric.ball 0 (Real.exp δ⁻¹) := by
    refine Metric.closedBall_subset_ball ((le_abs_self R).trans_lt ?_)
    linarith [Real.add_one_le_exp δ⁻¹, (le_inv_comm₀ hδ (by positivity)).1 hR]
  obtain ⟨hinj, hG, -⟩ := hψ.isMetricOn_smul_pullback hδ hδ1 hQ
  have hP := isMetricOn_pullback_of_injective_mfderiv g Metric.isOpen_ball hψ.contMDiffOn hinj
  obtain ⟨-, hD⟩ := hbd δ hδ hle2 _ hG hψ.close z hz
  refine bounds_of_derivSq_le hQ hB ha ?_ fun k hk => ?_
  · have h1 : c * Q ≤ Global.scal g (ψ z) := hlow g hψ hδ hle1 hQ z hz
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left c⁻¹ 1)
      ((mul_nonneg hc.le hQ.le).trans h1))
    rwa [le_inv_mul_iff₀ hc]
  · have h1 := (hD k hk).trans (le_max_left D₀ 1)
    rw [Coord.derivSq_smul hQ hP (hsub hz),
      derivSq_pullback_of_contMDiffOn g Metric.isOpen_ball hψ.contMDiffOn hinj (hsub hz) k,
      inv_mul_le_iff₀ (pow_pos hQ _), ← hBdef] at h1
    linarith

/-- **The cap inside a large sphere.** For `ε > 0` and a radius `R`, on caps of small quality the
points of coordinates of size at most `R` are cap points. -/
theorem exists_isCapPoint_surgeryCap {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ δ₀ > 0, ∃ C ≥ (1 : ℝ), ∀ {M : Type*} [TopologicalSpace M] [T2Space M]
      [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {δ Q : ℝ} {ψ : Space 3 → M}, IsSurgeryCap g δ Q ψ → 0 < δ → δ ≤ δ₀ → 0 < Q →
      ∀ z ∈ closedBall (0 : Space 3) R, IsCapPoint g ε C (ψ z) := by
  set t := ε⁻¹ + |R|
  set D := Real.exp t
  have hD0 : 0 < D := Real.exp_pos t
  have hRD : R < D := by linarith [Real.add_one_le_exp t, le_abs_self R, inv_pos.2 hε]
  obtain ⟨δ₁, hδ₁, C₀, hC₀, hbd⟩ := exists_curvature_bounds_surgeryCap D
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : Space 3) D).exists_bound_of_continuousOn
    ((contDiffOn_univ.1 (isMetricOn_capCoord (E := Space 3)).contDiffOn).continuous.continuousOn)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (Metric.mem_closedBall_self hD0.le))
  set C := max C₀ (√(2 * L * (2 * D) ^ 2) + 1)
  have hT : 0 < t + ε⁻¹ + 1 := by positivity
  refine ⟨min (min δ₁ ε) (min 1 (t + ε⁻¹ + 1)⁻¹), by positivity, C,
    hC₀.trans (le_max_left _ _), fun {M} _ _ _ _ g {δ Q ψ} hψ hδ hδ₀ hQ z hz => ?_⟩
  simp only [le_min_iff] at hδ₀
  obtain ⟨⟨hle1, hleε⟩, hδ1, hleD⟩ := hδ₀
  have htδ : t + ε⁻¹ < δ⁻¹ := by linarith [(le_inv_comm₀ hδ hT).1 hleD]
  have hbig : D * Real.exp ε⁻¹ < Real.exp δ⁻¹ := by
    rw [← Real.exp_add]
    exact Real.exp_lt_exp.2 htδ
  have hsub : closedBall (0 : Space 3) D ⊆ Metric.ball 0 (Real.exp δ⁻¹) :=
    Metric.closedBall_subset_ball (lt_of_le_of_lt
      (le_mul_of_one_le_right hD0.le (Real.one_le_exp (inv_pos.2 hε).le)) hbig)
  have hzD : z ∈ closedBall (0 : Space 3) D := Metric.closedBall_subset_closedBall hRD.le hz
  have hC : C₀ ≤ C := le_max_left _ _
  obtain ⟨e, hes, hee, -, -⟩ := hψ.exists_openPartialHomeomorph hδ hδ1 hQ
  have hm : ∀ v : closedBall (0 : Space 3) 1, D • (v : Space 3) ∈ closedBall (0 : Space 3) D :=
    fun v => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hD0.le]
      exact mul_le_of_le_one_right hD0.le (mem_closedBall_zero_iff.1 v.2)
  refine ⟨ψ '' closedBall 0 D, Q, fun v => ψ (D • v),
    hψ.isNeck_far hQ hε hδ hleε (le_add_of_nonneg_right (abs_nonneg R)) htδ.le, ?_, Or.inl ?_, ?_, ?_, ?_⟩
  · refine mem_interior.2 ⟨ψ '' Metric.ball 0 D, image_mono Metric.ball_subset_closedBall, ?_,
      mem_image_of_mem ψ (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt hRD))⟩
    rw [← hee]
    exact e.isOpen_image_of_subset_source Metric.isOpen_ball
      (hes ▸ (Metric.ball_subset_closedBall.trans hsub))
  · refine ⟨fun v => ψ (D • (v : Space 3)), ?_, ?_, ?_⟩
    · refine ((hψ.contMDiffOn.continuousOn.mono hsub).comp_continuous
        (continuous_subtype_val.const_smul D) hm).isClosedEmbedding (fun v w hvw => ?_)
        |>.isEmbedding
      exact Subtype.ext (smul_right_injective _ hD0.ne'
        (hψ.injOn (hsub (hm v)) (hsub (hm w)) hvw))
    · rw [show (fun v : closedBall (0 : Space 3) 1 => ψ (D • (v : Space 3))) =
        ψ ∘ (fun v => D • v) ∘ Subtype.val from rfl, range_comp, range_comp, Subtype.range_val,
        image_smul, smul_closedBall D (0 : Space 3) zero_le_one, smul_zero,
        Real.norm_of_nonneg hD0.le, mul_one]
    · ext p
      constructor
      · rintro ⟨θ, rfl⟩
        exact ⟨(θ : Space 3), θ.2, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, hv⟩, rfl⟩
  · rintro _ ⟨v, ⟨-, hv⟩, rfl⟩
    exact mem_image_of_mem ψ (hm ⟨v, mem_closedBall_zero_iff.2 hv⟩)
  · rw [disjoint_left]
    rintro _ ⟨v, ⟨hvs, hv⟩, rfl⟩ ⟨w, hw, hwv⟩
    have hvb : D • v ∈ Metric.ball (0 : Space 3) (Real.exp δ⁻¹) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hD0.le]
      exact (mul_lt_mul_of_pos_left hvs.2 hD0).trans hbig
    rw [hψ.injOn (hsub hw) hvb hwv, mem_closedBall_zero_iff, norm_smul,
      Real.norm_of_nonneg hD0.le, mul_le_iff_le_one_right hD0] at hw
    exact absurd hw hv.not_ge
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨h1, h2, -⟩ := hbd g hψ hδ hle1 hQ w hw
    have h0 : 0 ≤ Global.scal g (ψ w) := (pos_of_mul_pos_right (hQ.trans_le h1) (by linarith)).le
    refine ⟨h1.trans (mul_le_mul_of_nonneg_right hC h0),
      h2.trans (mul_le_mul_of_nonneg_right hC hQ.le), ?_⟩
    have hcmp := (hψ.isMetricOn_smul_pullback hδ hδ1 hQ).2.2
    let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
    have hseg := (convex_closedBall (0 : Space 3) D).segment_subset hzD hw
    refine lt_of_le_of_lt (Manifold.riemannianEDist_le_of_segment
      (a := ENNReal.ofReal (√(2 * L * (2 * D) ^ 2) / √Q))
      (fun u hu => (hψ.contMDiffOn.contMDiffAt (Metric.isOpen_ball.mem_nhds
        (hsub (hseg hu)))).of_le (WithTop.coe_le_coe.2 le_top)) fun u hu => ?_)
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        (div_lt_div_of_pos_right ((lt_add_one _).trans_le (le_max_right _ _))
          (Real.sqrt_pos.2 hQ)))
    rw [enorm_tangentSpace_eq g, ← Real.sqrt_div' _ hQ.le]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    show pullback g ψ u (w - z) (w - z) ≤ _
    rw [le_div_iff₀ hQ, mul_comm]
    refine ((hcmp u (hsub (hseg hu)) _).2).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    refine ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      ((capCoord u).le_opNorm₂ (w - z) (w - z)))).trans ?_
    rw [mul_assoc, ← sq]
    refine mul_le_mul (hL u (hseg hu)) (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _) hL0
    linarith [norm_sub_le w z, mem_closedBall_zero_iff.1 hzD, mem_closedBall_zero_iff.1 hw]

/-- **Canonical neighbourhoods of a new cap.** For `ε > 0` there is `C` such that, for every radius
`R`, on caps of small quality every point of coordinates of size at most `R` has a canonical
neighbourhood and scalar curvature within the factor `C` of the scale: near the tip it is a cap
point, farther out the centre of a neck. -/
theorem exists_isCanonicalAt_surgeryCap {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (1 : ℝ), ∀ R : ℝ, ∃ δ₀ > 0, ∀ {M : Type*} [TopologicalSpace M] [T2Space M]
      [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {δ Q : ℝ} {ψ : Space 3 → M}, IsSurgeryCap g δ Q ψ → 0 < δ → δ ≤ δ₀ → 0 < Q →
      ∀ z ∈ closedBall (0 : Space 3) R, IsCanonicalAt g ε C (ψ z) ∧
        Q ≤ C * Global.scal g (ψ z) ∧ Global.scal g (ψ z) ≤ C * Q := by
  obtain ⟨ε₁, hε₁, B₀, hB₀⟩ := exists_derivSq_le_neck 2
  obtain ⟨ε₂, hε₂, hscal⟩ := exists_scal_near_neck (show (0 : ℝ) < 1 / 2 by norm_num)
  set ε' := min ε (min ε₁ ε₂)
  have hε' : 0 < ε' := lt_min hε (lt_min hε₁ hε₂)
  set R₁ := Real.exp ε'⁻¹
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hcap⟩ := exists_isCapPoint_surgeryCap hε R₁
  obtain ⟨δ₂, hδ₂, C₂, hC₂, hbd⟩ := exists_curvature_bounds_surgeryCap R₁
  set C₃ := 81 * max B₀ 1 * (2 : ℝ) ^ 3
  refine ⟨max C₁ (max C₂ C₃), hC₁.trans (le_max_left _ _), fun R => ?_⟩
  refine ⟨min (min δ₁ δ₂) (min ε' (|R| + ε'⁻¹)⁻¹), by positivity,
    fun {M} _ _ _ _ g {δ Q ψ} hψ hδ hδ₀ hQ z hz => ?_⟩
  simp only [le_min_iff] at hδ₀
  obtain ⟨⟨hle1, hle2⟩, hleε, hleR⟩ := hδ₀
  set C := max C₁ (max C₂ C₃)
  obtain ⟨hshape, h1, h2, h3, h4⟩ : (IsNeckCentre g ε (ψ z) ∨ IsCapPoint g ε C (ψ z)) ∧
      Q ≤ C * Global.scal g (ψ z) ∧ Global.scal g (ψ z) ≤ C * Q ∧
      Global.gradInner g (Global.scal g) (Global.scal g) (ψ z) ≤ C * Global.scal g (ψ z) ^ 3 ∧
      |Global.lap g (Global.scal g) (ψ z) + 2 * Global.ricNormSq g (ψ z)| ≤
        C * Global.scal g (ψ z) ^ 2 := by
    have key : ∀ {K}, 1 ≤ K → K ≤ C → (Q ≤ K * Global.scal g (ψ z) ∧
        Global.scal g (ψ z) ≤ K * Q ∧
        Global.gradInner g (Global.scal g) (Global.scal g) (ψ z) ≤
          K * Global.scal g (ψ z) ^ 3 ∧
        |Global.lap g (Global.scal g) (ψ z) + 2 * Global.ricNormSq g (ψ z)| ≤
          K * Global.scal g (ψ z) ^ 2) →
        Q ≤ C * Global.scal g (ψ z) ∧
          Global.scal g (ψ z) ≤ C * Q ∧
          Global.gradInner g (Global.scal g) (Global.scal g) (ψ z) ≤
            C * Global.scal g (ψ z) ^ 3 ∧
          |Global.lap g (Global.scal g) (ψ z) + 2 * Global.ricNormSq g (ψ z)| ≤
            C * Global.scal g (ψ z) ^ 2 := by
      rintro K hK hle ⟨q1, q2, q3, q4⟩
      have h0 := (pos_of_mul_pos_right (hQ.trans_le q1) (zero_le_one.trans hK)).le
      exact ⟨q1.trans (mul_le_mul_of_nonneg_right hle h0),
        q2.trans (mul_le_mul_of_nonneg_right hle hQ.le),
        q3.trans (mul_le_mul_of_nonneg_right hle (pow_nonneg h0 3)),
        q4.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))⟩
    rcases le_or_gt ‖z‖ R₁ with hz1 | hz1
    · have hzb : z ∈ closedBall (0 : Space 3) R₁ := mem_closedBall_zero_iff.2 hz1
      obtain ⟨K, Q', φ, hφ, hxK, htop, hin, hout, hb⟩ := hcap g hψ hδ hle1 hQ z hzb
      refine ⟨Or.inr ⟨K, Q', φ, hφ, hxK, htop, hin, hout, fun w hw => ?_⟩, ?_⟩
      · obtain ⟨q1, q2, q3⟩ := hb w hw
        have hle : C₁ ≤ C := le_max_left _ _
        have h0 := (pos_of_mul_pos_right (hφ.scale_pos.trans_le q1) (by linarith)).le
        exact ⟨q1.trans (mul_le_mul_of_nonneg_right hle h0),
          q2.trans (mul_le_mul_of_nonneg_right hle hφ.scale_pos.le),
          ball_subset_ball (div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)) q3⟩
      · exact key hC₂ ((le_max_left _ _).trans (le_max_right _ _)) (hbd g hψ hδ hle2 hQ z hzb)
    · have hz0 : 0 < ‖z‖ := (Real.exp_pos _).trans hz1
      have hzR : Real.log ‖z‖ + ε'⁻¹ ≤ δ⁻¹ := by
        linarith [Real.log_le_sub_one_of_pos hz0, mem_closedBall_zero_iff.1 hz, le_abs_self R,
          (le_inv_comm₀ hδ (by positivity)).1 hleR]
      have hneck := hψ.isNeck_far hQ hε' hδ hleε
        ((Real.le_log_iff_exp_le hz0).2 hz1.le) hzR
      rw [Real.exp_log hz0] at hneck
      have hu : ‖‖z‖⁻¹ • z‖ = 1 := norm_smul_inv_norm (norm_pos_iff.1 hz0)
      have hψu : (fun v => ψ (‖z‖ • v)) (‖z‖⁻¹ • z) = ψ z := by
        simp only [smul_inv_smul₀ hz0.ne']
      refine ⟨Or.inl ⟨Q, _, hneck.mono (min_le_left _ _), _, hu, hψu⟩, ?_⟩
      refine key (K := C₃) (by nlinarith [le_max_right B₀ 1])
        ((le_max_right _ _).trans (le_max_right _ _))
        (bounds_of_derivSq_le hQ (le_max_right B₀ 1) one_le_two ?_ fun k hk => ?_)
      · have h := (abs_le.1 (hscal g hneck ((min_le_right _ _).trans (min_le_right _ _)) _
          (mem_shell_of_norm_eq_one (inv_pos.2 hε') hu))).1
        simp only [hψu] at h
        linarith
      · have h := hB₀ g hneck ((min_le_right _ _).trans (min_le_left _ _)) _ hu k hk
        simp only [hψu] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hQ.le _))
  exact ⟨⟨hshape.imp_right Or.inl, h3, h4⟩, h1, h2⟩

end Surgery

end Riemannian

end
