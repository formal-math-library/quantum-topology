/-
The geometry of a metric multiplied by a positive constant.
-/
import Canon.Lemmas.RicciFlow.Derivative
import Canon.Lemmas.Riemannian.Ball
import Canon.Lemmas.Riemannian.ConstantCurvatureTensors
import Canon.Lemmas.Riemannian.Global.Defs
import Canon.Riemannian.RicciFlow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Scaling a metric and a Ricci flow

For `c > 0` the metric `c g` of `Riemannian.scaleMetric` has the curvature tensor of `g`, so the
Ricci tensor of `g`, scalar curvature and curvature norm divided by `c`, distances multiplied by
`√c` and volumes by `√c ^ n`.

* `Riemannian.Global.scal_scaleMetric`, `Riemannian.curvatureNorm_scaleMetric`,
  `Riemannian.ball_scaleMetric`, `Riemannian.IsComplete.scaleMetric`,
  `Riemannian.volumeMeasure_scaleMetric`.
* `Riemannian.IsRicciFlowOn.rescale`: `s ↦ g (c s) / c` is a Ricci flow.
-/

open Bundle Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology ENNReal
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

section Coordinates

variable {n : ℕ} {m : Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ}
  {U : Set (Coord.Space n)} {y : Coord.Space n} {c : ℝ}

/-- A positive multiple of a metric in coordinates has the same curvature tensor. -/
theorem IsMetricOn.curvature_const_smul (hm : IsMetricOn m U) (hy : y ∈ U) (hc : 0 < c)
    (u v w : Coord.Space n) :
    curvature (fun z => c • m z) y u v w = curvature m y u v w := by
  have hs : ∀ z a b, (c • m z) a b = (c • m z) b a := fun z a b => by
    rw [smul_apply, smul_apply, smul_apply, smul_apply, hm.symm]
  have hΓ : ∀ z ∈ U, ∀ a b, christoffel (fun z => c • m z) z a b = christoffel m z a b :=
    fun z hz a b => by
      refine christoffel_eq_of_compatible hs (isInvertible_of_pos _ fun w hw => ?_)
        (christoffel_comm hm.symm z) (fun w p q => ?_) a b
      · simpa using mul_pos hc (hm.pos z hz w hw)
      · have hd : HasFDerivAt (fun z => c • m z) (c • fderiv ℝ m z) z :=
          ((hm.contDiffAt hz).differentiableAt (by simp)).hasFDerivAt.const_smul c
        rw [hd.fderiv]
        simp [fderiv_eq_christoffel hm.symm (hm.isInvertible hz) w p q, mul_add]
  have he : ∀ a b, fderiv ℝ (fun z => christoffel (fun z => c • m z) z a b) y =
      fderiv ℝ (fun z => christoffel m z a b) y := fun a b =>
    EventuallyEq.fderiv_eq <|
      eventually_of_mem (hm.isOpen.mem_nhds hy) fun z hz => hΓ z hz a b
  simp only [curvature, he, hΓ y hy]

/-- The inverse of the matrix of a multiple of a metric. -/
theorem IsMetricOn.inv_gram_const_smul (hm : IsMetricOn m U) (hy : y ∈ U) (hc : 0 < c) :
    (Coord.gram (fun z => c • m z) y)⁻¹ = c⁻¹ • (Coord.gram m y)⁻¹ := by
  have h : Coord.gram (fun z => c • m z) y = c • Coord.gram m y := rfl
  refine Matrix.inv_eq_right_inv ?_
  rw [h, smul_mul_smul_comm, mul_inv_cancel₀ hc.ne', one_smul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (Coord.det_gram_pos hm hy).ne')]

/-- A positive multiple of a metric in coordinates has the same Ricci tensor. -/
theorem IsMetricOn.ricci_const_smul (hm : IsMetricOn m U) (hy : y ∈ U) (hc : 0 < c)
    (v w : Coord.Space n) : ricci (fun z => c • m z) y v w = ricci m y v w := by
  simp only [ricci, hm.curvature_const_smul hy hc]

/-- The scalar curvature of a multiple of a metric. -/
theorem IsMetricOn.scal_const_smul (hm : IsMetricOn m U) (hy : y ∈ U) (hc : 0 < c) :
    Coord.scal (fun z => c • m z) y = c⁻¹ * Coord.scal m y := by
  simp only [Coord.scal, Coord.ginv, Coord.ric, Coord.riem, hm.inv_gram_const_smul hy hc,
    hm.curvature_const_smul hy hc, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The curvature norm of a multiple of a metric. -/
theorem IsMetricOn.curvatureNormSq_const_smul (hm : IsMetricOn m U) (hy : y ∈ U) (hc : 0 < c) :
    curvatureNormSq (fun z => c • m z) y = (c⁻¹) ^ 2 * curvatureNormSq m y := by
  have e : (Matrix.of fun i a => c * m y (EuclideanSpace.single i 1) (EuclideanSpace.single a 1) :
      Matrix (Fin n) (Fin n) ℝ)⁻¹ = c⁻¹ •
        (Matrix.of fun i a => m y (EuclideanSpace.single i 1) (EuclideanSpace.single a 1))⁻¹ :=
    hm.inv_gram_const_smul hy hc
  simp only [curvatureNormSq, hm.curvature_const_smul hy hc, smul_apply, smul_eq_mul, e,
    Matrix.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  field_simp

end Coordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {c : ℝ}

/-- The coordinate expression of `c g` in the preferred chart. -/
theorem Global.chartG_scaleMetric (hc : 0 < c) (x : M) :
    Global.chartG (scaleMetric g c) x = fun y => c • Global.chartG g x y :=
  funext (chartMetric_scaleMetric hc _)

/-- The scalar curvature of `c g` is that of `g` divided by `c`. -/
theorem Global.scal_scaleMetric (hc : 0 < c) (x : M) :
    Global.scal (scaleMetric g c) x = c⁻¹ * Global.scal g x := by
  rw [Global.scal, Global.chartG_scaleMetric hc]
  exact (isMetricOn_chartMetric g (chart_mem_atlas _ x)).scal_const_smul
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)) hc

/-- The Ricci tensor of `c g` is that of `g`. -/
theorem ricciTensor_scaleMetric (hc : 0 < c) (x : M) (v w : TangentSpace (𝓡 n) x) :
    ricciTensor (scaleMetric g c) x v w = ricciTensor g x v w := by
  rw [ricciTensor, show chartMetric (scaleMetric g c).inner (chartAt _ x) =
    fun y => c • chartMetric g.inner (chartAt _ x) y from funext (chartMetric_scaleMetric hc _)]
  exact (isMetricOn_chartMetric g (chart_mem_atlas _ x)).ricci_const_smul
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)) hc v w

/-- The curvature norm of `c g` is that of `g` divided by `c`. -/
theorem curvatureNorm_scaleMetric (hc : 0 < c) (x : M) :
    curvatureNorm (scaleMetric g c) x = c⁻¹ * curvatureNorm g x := by
  rw [curvatureNorm, curvatureNorm,
    show chartMetric (scaleMetric g c).inner (chartAt _ x) =
      fun y => c • chartMetric g.inner (chartAt _ x) y from funext (chartMetric_scaleMetric hc _),
    (isMetricOn_chartMetric g (chart_mem_atlas _ x)).curvatureNormSq_const_smul
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)) hc,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hc.le)]

/-- The ball of radius `√c r` of `c g` is the ball of radius `r` of `g`. -/
theorem ball_scaleMetric (hc : 0 < c) (x : M) (r : ℝ) :
    ball (scaleMetric g c) x (√c * r) = ball g x r :=
  ball_eq_ball_of_inner_eq g (scaleMetric g c) (Real.sqrt_pos.2 hc)
    (fun x v => by rw [scaleMetric_inner hc, Real.sq_sqrt hc.le]) x r

/-- A positive multiple of a complete metric is complete. -/
theorem IsComplete.scaleMetric (h : IsComplete g) (hc : 0 < c) :
    IsComplete (Riemannian.scaleMetric g c) := by
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have hle : ∀ a b (ε : ℝ),
      ((letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) :=
        ⟨(Riemannian.scaleMetric g c).toRiemannianMetric⟩
      riemannianEDist (𝓡 n) a b < ENNReal.ofReal (√c * ε)) ↔
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      riemannianEDist (𝓡 n) a b < ENNReal.ofReal ε)) := fun a b ε =>
    Set.ext_iff.1 (ball_scaleMetric (g := g) hc a ε) b
  intro u hu
  obtain ⟨x, hx⟩ := h u fun ε hε => by
    obtain ⟨N, hN⟩ := hu (√c * ε) (by positivity)
    exact ⟨N, fun m hm k hk => (hle _ _ ε).1 (hN m hm k hk)⟩
  refine ⟨x, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hx (ε / √c) (div_pos hε hs)
  refine ⟨N, fun m hm => ?_⟩
  have := (hle _ _ _).2 (hN m hm)
  rwa [mul_div_cancel₀ ε hs.ne'] at this

/-- The volume measure of `c g` is `√c ^ n` times that of `g`. -/
theorem volumeMeasure_scaleMetric [MeasurableSpace M] [BorelSpace M] (hc : 0 < c) :
    Riemannian.volumeMeasure (scaleMetric g c) =
      ENNReal.ofReal (√c ^ n) • Riemannian.volumeMeasure g := by
  have hd : ∀ (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) y,
      chartVolumeDensity (scaleMetric g c) e y =
        ENNReal.ofReal (√c ^ n) * chartVolumeDensity g e y := fun e y => by
    rw [chartVolumeDensity, chartVolumeDensity, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h : (Matrix.of fun i j : Fin n => chartMetric (scaleMetric g c).inner e y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        c • Matrix.of fun i j : Fin n => chartMetric g.inner e y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      ext i j
      simp [chartMetric_scaleMetric hc e y]
    rw [h, Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (pow_nonneg hc.le n)]
    congr 1
    rw [Real.sqrt_eq_iff_eq_sq (pow_nonneg hc.le n) (pow_nonneg (Real.sqrt_nonneg c) n),
      ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hc.le]
  have hm : ∀ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
      chartVolumeMeasure (scaleMetric g c) e =
        ENNReal.ofReal (√c ^ n) • chartVolumeMeasure g e := fun e => by
    rw [chartVolumeMeasure, chartVolumeMeasure, ← Measure.map_smul, ← Measure.restrict_smul,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 3
    funext y
    exact hd e y
  set k := ENNReal.ofReal (√c ^ n)
  have hk : k ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  simp only [Riemannian.volumeMeasure, hm]
  refine le_antisymm (iSup₂_le fun e he => Measure.le_iff'.2 fun t => ?_)
    (Measure.le_iff'.2 fun t => ?_)
  · simp only [Measure.smul_apply, smul_eq_mul]
    gcongr
    exact le_biSup (chartVolumeMeasure g) he
  · have h : (⨆ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, chartVolumeMeasure g e) ≤
        k⁻¹ • ⨆ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, k • chartVolumeMeasure g e :=
      iSup₂_le fun e he => Measure.le_iff'.2 fun t => by
        simp only [Measure.smul_apply, smul_eq_mul]
        calc chartVolumeMeasure g e t = k⁻¹ * (k * chartVolumeMeasure g e t) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hk ENNReal.ofReal_ne_top, one_mul]
          _ ≤ _ := by
              gcongr
              exact Measure.le_iff'.1 (le_biSup (fun e => k • chartVolumeMeasure g e) he) t
    simp only [Measure.smul_apply, smul_eq_mul]
    refine (mul_le_mul_right (Measure.le_iff'.1 h t) k).trans_eq ?_
    rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hk ENNReal.ofReal_ne_top, one_mul]

/-- The parabolic rescaling `s ↦ g (c s) / c` of a Ricci flow is a Ricci flow. -/
theorem IsRicciFlowOn.rescale {G : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ}
    (h : IsRicciFlowOn G I) (hc : 0 < c) :
    IsRicciFlowOn (fun s => scaleMetric (G (c * s)) c⁻¹) ((fun s => c * s) ⁻¹' I) where
  ordConnected := h.ordConnected.preimage_mono fun p q hpq => mul_le_mul_of_nonneg_left hpq hc.le
  nontrivial := h.nontrivial.preimage fun y => ⟨y / c, by field_simp⟩
  contDiffOn_chartMetric e he := by
    have h0 : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        chartMetric (G (c * p.1)).inner e p.2) (((fun s => c * s) ⁻¹' I) ×ˢ e.target) :=
      ContDiffOn.comp (h.contDiffOn_chartMetric e he)
        (f := fun p : ℝ × EuclideanSpace ℝ (Fin n) => (c * p.1, p.2))
        ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
        fun p hp => ⟨hp.1, hp.2⟩
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) =>
        c⁻¹ • chartMetric (G (c * p.1)).inner e p.2) (((fun s => c * s) ⁻¹' I) ×ˢ e.target) :=
      fun z hz => (contDiffWithinAt_const (c := c⁻¹)).smul (h0 z hz)
    exact h1.congr fun p _ => chartMetric_scaleMetric (inv_pos.2 hc) e p.2
  derivWithin_inner t ht x v w := by
    refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffWithinAt_of_ordConnected
      (h.ordConnected.preimage_mono fun p q hpq => mul_le_mul_of_nonneg_left hpq hc.le)
      (h.nontrivial.preimage fun y => ⟨y / c, by field_simp⟩) ht)
    have h1 : HasDerivWithinAt (fun s => c * s) c ((fun s => c * s) ⁻¹' I) t := by
      simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
    have h2 := ((h.hasDerivWithinAt_inner (c * t) ht x v w).scomp t h1
      (mapsTo_preimage _ _)).const_mul c⁻¹
    refine (h2.congr (fun s _ => scaleMetric_inner (inv_pos.2 hc) x v w)
      (scaleMetric_inner (inv_pos.2 hc) x v w)).congr_deriv ?_
    rw [ricciTensor_scaleMetric (inv_pos.2 hc), smul_eq_mul]
    field_simp

end Riemannian
