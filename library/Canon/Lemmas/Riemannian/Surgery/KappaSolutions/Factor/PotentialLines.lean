/-
A function with unit gradient on a complete manifold can be left at unit rate everywhere.
-/
import Canon.Lemmas.Riemannian.Geodesic.LaplacianComparison
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Line

/-!
# Functions with unit gradient

Let `φ` have gradient of length one.  It is `1`-Lipschitz, and on a complete manifold every
value `φ x + u` is taken at distance `|u|` from `x`.  Under non-negative curvature it is
therefore the coordinate of a real factor of the distance.

* `Riemannian.HasUnitGradient g φ`: in every chart some unit vector represents `dφ`.
* `Riemannian.HasUnitGradient.abs_sub_le_dist`: the function is `1`-Lipschitz.
* `Riemannian.HasUnitGradient.exists_eq_add`: every value is taken at the least distance.
* `Riemannian.HasUnitGradient.exists_splitting`: it splits off a line from the distance.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord (Space)

variable {n : ℕ}

/-- The gradient of `φ` has length one: in every chart a unit vector represents `dφ`. -/
def HasUnitGradient {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
    (φ : M → ℝ) : Prop :=
  ∀ e ∈ atlas (Space n) M, ∀ y ∈ e.target, ∃ T : Space n, chartMetric g.inner e y T T = 1 ∧
    ∀ v, chartMetric g.inner e y T v = fderiv ℝ (φ ∘ e.symm) y v

namespace HasUnitGradient

variable {M : Type*} [MetricSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
  {φ : M → ℝ}

/-- The differential is at most the length. -/
theorem abs_fderiv_le (h : HasUnitGradient g φ) {e : OpenPartialHomeomorph M (Space n)}
    (he : e ∈ atlas (Space n) M) {y : Space n} (hy : y ∈ e.target) (v : Space n) :
    |fderiv ℝ (φ ∘ e.symm) y v| ≤ √(chartMetric g.inner e y v v) := by
  obtain ⟨T, hT, hTv⟩ := h e he y hy
  have hG := isMetricOn_chartMetric g he
  have h1 := apply_le_sqrt_mul_sqrt (chartMetric g.inner e y) (hG.symm y) (hG.pos y hy) T v
  have h2 := apply_le_sqrt_mul_sqrt (chartMetric g.inner e y) (hG.symm y) (hG.pos y hy) T (-v)
  simp only [map_neg, neg_apply, neg_neg, hT, Real.sqrt_one, one_mul, hTv] at h1 h2
  exact abs_le.2 ⟨by linarith, h1⟩

variable [ProperSpace M]

/-- **A function with unit gradient is `1`-Lipschitz.** -/
theorem abs_sub_le_dist (h : HasUnitGradient g φ) (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y)) (x y : M) :
    |φ x - φ y| ≤ dist x y := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
  · obtain rfl := dist_eq_zero.1 h0.symm
    simp
  obtain ⟨γ, δ, hδ, hγ0, hγ1, hγ, -⟩ := exists_minimal_geodesic g h0 (hd x y) (by
    simp_rw [hd, ENNReal.ofReal_le_ofReal_iff dist_nonneg, dist_comm x]
    exact isCompact_closedBall x _)
  have hder : ∀ t ∈ Icc 0 (dist x y),
      ∃ d, |d| ≤ 1 ∧ HasDerivAt (φ ∘ γ) d t := fun t ht => by
    obtain ⟨hat, hunit⟩ := hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨e, he, J, htJ, hm, hJ⟩ := hat
    have hy : e (γ t) ∈ e.target := hJ.mem t htJ
    refine ⟨fderiv ℝ (φ ∘ e.symm) (e (γ t)) (deriv (e ∘ γ) t),
      (h.abs_fderiv_le he hy _).trans_eq (by rw [hunit e he (hm htJ), Real.sqrt_one]), ?_⟩
    have hs : ContDiffOn ℝ ∞ (φ ∘ e.symm) e.target :=
      contMDiffOn_iff_contDiffOn.1 (hφ.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)))
    refine (((hs.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (hJ.hasDerivAt t htJ)).congr_of_eventuallyEq ?_
    filter_upwards [hJ.isOpen.mem_nhds htJ] with s hs
    simp [e.left_inv (hm hs)]
  choose d hd1 hd2 using hder
  have := (convex_Icc 0 (dist x y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ ∘ γ) (f' := fun t => if ht : t ∈ Icc 0 (dist x y) then d t ht else 0) (C := 1)
    (fun t ht => by simpa [ht] using (hd2 t ht).hasDerivWithinAt)
    (fun t ht => by simpa [ht] using hd1 t ht) (right_mem_Icc.2 h0.le) (left_mem_Icc.2 h0.le)
  simpa [hγ0, hγ1, abs_of_pos h0] using this

omit [ProperSpace M] in
/-- Near a point the values above it are taken at nearly the least distance. -/
theorem exists_near (h : HasUnitGradient g φ) (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    (p : M) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε ∈ Icc 0 δ, ∃ q, φ q = φ p + ε ∧ dist p q ≤ (1 + η) * ε := by
  set e := chartAt (Space n) p
  have he : e ∈ atlas (Space n) M := chart_mem_atlas _ _
  have hp : p ∈ e.source := mem_chart_source _ _
  obtain ⟨T, hT, hTv⟩ := h e he (e p) (e.map_source hp)
  set G := chartMetric g.inner e
  set w : ℝ → Space n := fun x => variationPoint G (e p) (x • T) with hw
  have hwd : HasDerivAt w T 0 := by
    simp only [hw, variationPoint_smul]
    refine (((hasDerivAt_id (0 : ℝ)).smul (((hasDerivAt_id (0 : ℝ)).div_const 2).smul_const
      (christoffel G (e p) T T) |>.const_sub T)).const_add (e p)).congr_deriv ?_
    simp
  have hwc : Continuous w := by
    simp only [hw, variationPoint_smul]
    fun_prop
  have hw0 : w 0 = e p := by simp [hw, variationPoint_smul]
  have hs : ContDiffOn ℝ ∞ (φ ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.1 (hφ.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)))
  set f : ℝ → ℝ := fun x => φ (e.symm (w x)) with hf
  have hfd : HasDerivAt f 1 0 := by
    have := (hs.contDiffAt (e.open_target.mem_nhds (e.map_source hp))).differentiableAt
      (by simp) |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 hwd hw0.symm
    rw [← hTv, hT] at this
    exact this
  set θ := η / (2 + η) with hθ
  have hθ0 : 0 < θ := by positivity
  have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), |f x - f 0 - x| ≤ θ * |x| := by
    simpa using (hasDerivAt_iff_isLittleO_nhds_zero.1 hfd).def hθ0
  have h2 := eventually_sq_dist_variationPoint_le g hd he hp T (η := θ) hθ0
  have h3 : ∀ᶠ x in 𝓝 (0 : ℝ), w x ∈ e.target :=
    hwc.continuousAt.eventually_mem (e.open_target.mem_nhds (hw0 ▸ e.map_source hp))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and h3))
  set x₀ := r / 2 with hx₀
  have hmem : ∀ x ∈ Icc 0 x₀, dist x 0 < r := fun x hx => by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    linarith [hx.2]
  have hθ1 : θ < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hf0 : f 0 = φ p := by simp [hf, hw0, e.left_inv hp]
  refine ⟨(1 - θ) * x₀, mul_pos (sub_pos.2 hθ1) (half_pos hr), fun ε hε => ?_⟩
  have hlow : ∀ x ∈ Icc 0 x₀, (1 - θ) * x ≤ f x - f 0 := fun x hx => by
    have := abs_le.1 (hball (hmem x hx)).1
    rw [abs_of_nonneg hx.1] at this
    linarith
  have hcont : ContinuousOn f (Icc 0 x₀) := fun x hx =>
    (hφ.continuous.continuousAt.comp ((e.continuousAt_symm (hball (hmem x hx)).2.2).comp
      hwc.continuousAt)).continuousWithinAt
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (half_pos hr).le hcont
    (show f 0 + ε ∈ Icc (f 0) (f x₀) from ⟨le_add_of_nonneg_right hε.1,
      by linarith [hlow x₀ ⟨(half_pos hr).le, le_rfl⟩, hε.2]⟩)
  refine ⟨e.symm (w x), hfx.trans (by rw [hf0]), ?_⟩
  have hd2 := (hball (hmem x hx)).2.1
  rw [show chartMetric g.inner e (e p) T T = 1 from hT] at hd2
  have hxε : (1 - θ) * x ≤ ε := by linarith [hlow x hx]
  have hk : √(1 + θ) ≤ (1 + η) * (1 - θ) := by
    refine (Real.sqrt_le_left (by nlinarith)).2 ?_
    have e1 : (1 + η) * (1 - θ) = (2 + 2 * η) / (2 + η) := by rw [hθ]; field_simp; ring
    have e2 : 1 + θ = (2 + 2 * η) / (2 + η) := by rw [hθ]; field_simp; ring
    rw [e1, e2]
    have h1 : 1 ≤ (2 + 2 * η) / (2 + η) := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  calc dist p (e.symm (w x)) ≤ √(1 + θ) * x := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) hx.1) ?_
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        exact hd2
    _ ≤ (1 + η) * (1 - θ) * x := mul_le_mul_of_nonneg_right hk hx.1
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hxε (by linarith)

/-- Every value above `φ x` is taken at nearly the least distance. -/
theorem exists_above (h : HasUnitGradient g φ) (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    (x : M) {η : ℝ} (hη : 0 < η) {u : ℝ} (hu : 0 ≤ u) :
    ∃ y, φ y = φ x + u ∧ dist x y ≤ (1 + η) * u := by
  set S : Set ℝ := {s ∈ Icc 0 u | ∃ y, φ y = φ x + s ∧ dist x y ≤ (1 + η) * s}
  have hS0 : (0 : ℝ) ∈ S := ⟨left_mem_Icc.2 hu, x, by simp, by simp⟩
  have hbdd : BddAbove S := ⟨u, fun s hs => hs.1.2⟩
  set m := sSup S
  have hmu : m ≤ u := csSup_le ⟨0, hS0⟩ fun s hs => hs.1.2
  -- the supremum is reached
  have hm : m ∈ S := by
    refine IsClosed.csSup_mem ?_ ⟨0, hS0⟩ hbdd
    refine IsSeqClosed.isClosed fun s m hs hlim => ?_
    choose hsI y hy hyd using hs
    have hb : ∀ k, y k ∈ Metric.closedBall x ((1 + η) * u) := fun k => by
      rw [Metric.mem_closedBall']
      exact (hyd k).trans (mul_le_mul_of_nonneg_left (hsI k).2 (by linarith))
    obtain ⟨z, -, ψ, hψ, hz⟩ := (isCompact_closedBall x ((1 + η) * u)).tendsto_subseq hb
    refine ⟨isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall hsI), z, ?_, ?_⟩
    · refine tendsto_nhds_unique ((hφ.continuous.tendsto z).comp hz) ?_
      simp only [Function.comp_def, hy]
      exact (hlim.comp hψ.tendsto_atTop).const_add _
    · exact le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hz)
        ((hlim.comp hψ.tendsto_atTop).const_mul _) (Eventually.of_forall fun k => hyd (ψ k))
  obtain ⟨hmI, y, hy, hyd⟩ := hm
  rcases hmu.eq_or_lt with hmeq | hlt
  · exact ⟨y, by rw [hy, hmeq], hmeq ▸ hyd⟩
  exfalso
  obtain ⟨δ, hδ, hnear⟩ := h.exists_near hφ hd y hη
  set ε := min δ (u - m)
  have hε : 0 < ε := lt_min hδ (sub_pos.2 hlt)
  obtain ⟨q, hq, hqd⟩ := hnear ε ⟨hε.le, min_le_left _ _⟩
  have : m + ε ∈ S := ⟨⟨by linarith [hmI.1], by linarith [min_le_right δ (u - m)]⟩, q,
    by rw [hq, hy, add_assoc], (dist_triangle x y q).trans (by linarith)⟩
  linarith [le_csSup hbdd this]

omit [ProperSpace M] in
/-- The negative of a function with unit gradient has unit gradient. -/
theorem neg (h : HasUnitGradient g φ) : HasUnitGradient g fun z => -φ z := fun e he y hy => by
  obtain ⟨T, hT, hTv⟩ := h e he y hy
  refine ⟨-T, by simpa using hT, fun v => ?_⟩
  rw [show ((fun z => -φ z) ∘ e.symm) = fun z => -(φ ∘ e.symm) z from rfl, fderiv_fun_neg]
  simp [hTv]

/-- **Every value is taken at the least distance.** -/
theorem exists_eq_add (h : HasUnitGradient g φ) (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    (x : M) (u : ℝ) : ∃ y, φ y = φ x + u ∧ dist x y ≤ |u| := by
  have happ : ∀ k : ℕ, ∃ y, φ y = φ x + u ∧ dist x y ≤ (1 + 1 / (k + 1)) * |u| := fun k => by
    rcases le_total 0 u with hu | hu
    · obtain ⟨y, hy, hyd⟩ := h.exists_above hφ hd x (η := 1 / ((k : ℝ) + 1)) (by positivity) hu
      exact ⟨y, hy, by rwa [abs_of_nonneg hu]⟩
    · obtain ⟨y, hy, hyd⟩ := h.neg.exists_above (contDiff_neg.contMDiff.comp hφ) hd x
        (η := 1 / ((k : ℝ) + 1)) (by positivity) (neg_nonneg.2 hu)
      exact ⟨y, by linarith, by rwa [abs_of_nonpos hu]⟩
  choose y hy hyd using happ
  have hb : ∀ k, y k ∈ Metric.closedBall x (2 * |u|) := fun k => by
    rw [Metric.mem_closedBall']
    refine (hyd k).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg u))
    have : (1 : ℝ) / (k + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    linarith
  obtain ⟨z, -, ψ, hψ, hz⟩ := (isCompact_closedBall x (2 * |u|)).tendsto_subseq hb
  refine ⟨z, tendsto_nhds_unique ((hφ.continuous.tendsto z).comp hz) ?_,
    le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hz) ?_
      (Eventually.of_forall fun k => hyd (ψ k))⟩
  · simp only [Function.comp_def, hy]
    exact tendsto_const_nhds
  · have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ.tendsto_atTop).const_add 1
      |>.mul_const |u|
    simpa using this

/-- **The splitting by a function with unit gradient** under non-negative curvature. -/
theorem exists_splitting (h : HasUnitGradient g φ) (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    (hM : _root_.LocalModels.IsNonnegCurved M) :
    ∃ P : M → M, (∀ x, φ (P x) = 0) ∧ (∀ x, φ x = 0 → P x = x) ∧
      (∀ x y, dist x y ^ 2 = (φ x - φ y) ^ 2 + dist (P x) (P y) ^ 2) ∧
      ∀ x u, ∃ y, φ y = u ∧ P y = P x :=
  _root_.LocalModels.exists_splitting_of_descending hM (h.abs_sub_le_dist hφ hd) fun x =>
    _root_.LocalModels.exists_descending_line_of_reachable hM.exists_seg (h.abs_sub_le_dist hφ hd)
      (h.exists_eq_add hφ hd) x

end HasUnitGradient

end Riemannian
