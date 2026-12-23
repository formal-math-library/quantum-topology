/-
A Ricci flow of surfaces compares its metrics by the curvature.
-/
import Canon.Lemmas.Riemannian.Ball
import Canon.Lemmas.Riemannian.Coordinate.Surface
import Canon.Lemmas.Riemannian.Global.LocalComparison
import Canon.Lemmas.RicciFlow.Derivative
import Canon.Riemannian.RicciFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Comparison of the slices of a surface flow

* `Riemannian.IsRicciFlowOn.inner_le_exp_scal_mul`: on a surface `g_s ≤ exp (K (t - s)) g_t` at
  a point where `R ≤ K` between the times `s ≤ t`.
* `Riemannian.IsRicciFlowOn.inner_le_of_scal_nonneg`: where `R ≥ 0` it does not increase.
* `Riemannian.riemannianEDist_le_mul_of_inner_le_on_ball`: where `g' ≤ L² g` on the `g`-ball of
  radius `s` about `x`, distances from `x` less than `s` grow at most by the factor `L`.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle MeasureTheory Set

set_option maxSynthPendingDepth 3

namespace Riemannian

/-- **The metric of a surface flow grows backwards at most exponentially in the curvature.** -/
theorem IsRicciFlowOn.inner_le_exp_scal_mul {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M => TangentSpace (𝓡 2) x)} {I : Set ℝ} (hg : IsRicciFlowOn g I) {s t K : ℝ}
    (hst : s ≤ t) (hI : Icc s t ⊆ I) {x : M} (hK : ∀ u ∈ Icc s t, Global.scal (g u) x ≤ K)
    (v : TangentSpace (𝓡 2) x) :
    (g s).inner x v v ≤ Real.exp (K * (t - s)) * (g t).inner x v v := by
  have hd : ∀ u ∈ Icc s t, HasDerivWithinAt (fun r => (g r).inner x v v * Real.exp (K * r))
      ((K - Global.scal (g u) x) * (g u).inner x v v * Real.exp (K * u)) (Icc s t) u :=
    fun u hu => (((hg.hasDerivWithinAt_inner u (hI hu) x v v).mono hI).fun_mul
      ((hasDerivWithinAt_id u _).const_mul K).exp).congr_deriv (by
        rw [Global.ricciTensor_eq_half_scal_mul]
        simp only [id_eq]
        ring)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
    (f := fun r => (g r).inner x v v * Real.exp (K * r))
    (f' := fun u => (K - Global.scal (g u) x) * (g u).inner x v v * Real.exp (K * u))
    (fun u hu => (hd u hu).continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).mono interior_subset)
    fun u hu => mul_nonneg (mul_nonneg (sub_nonneg.2 (hK u (interior_subset hu)))
      (Global.inner_apply_self_nonneg _ _)) (Real.exp_pos _).le
  have h := hmono (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
  rw [← mul_le_mul_iff_of_pos_right (Real.exp_pos (K * s))]
  refine h.trans_eq ?_
  rw [mul_sub, Real.exp_sub]
  field_simp [(Real.exp_pos (K * s)).ne']

/-- On a surface flow with `R ≥ 0` the metric does not increase. -/
theorem IsRicciFlowOn.inner_le_of_scal_nonneg {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M => TangentSpace (𝓡 2) x)} {I : Set ℝ} (hg : IsRicciFlowOn g I) {s t : ℝ}
    (hst : s ≤ t) (hI : Icc s t ⊆ I) {x : M} (hR : ∀ u ∈ Icc s t, 0 ≤ Global.scal (g u) x)
    (v : TangentSpace (𝓡 2) x) : (g t).inner x v v ≤ (g s).inner x v v := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t) (f := fun u => (g u).inner x v v)
    (f' := fun u => -2 * ricciTensor (g u) x v v)
    (fun u hu => ((hg.hasDerivWithinAt_inner u (hI hu) x v v).mono hI).continuousWithinAt)
    (fun u hu => (hg.hasDerivWithinAt_inner u (hI (interior_subset hu)) x v v).mono
      (interior_subset.trans hI))
    (fun u hu => ?_) (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
  rw [Global.ricciTensor_eq_half_scal_mul]
  nlinarith [mul_nonneg (hR u (interior_subset hu))
    (Global.inner_apply_self_nonneg (h := g u) x v)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g g' : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- Where `g' ≤ L² g` on the ball of radius `s` about `x`, the distances of `g'` from `x` to the
points of that ball are at most `L` times those of `g`. -/
theorem riemannianEDist_le_mul_of_inner_le_on_ball {L s : ℝ} (hL : 0 < L) {x y : M}
    (h : ∀ z ∈ ball g x s, ∀ v : TangentSpace 𝓘(ℝ, E) z, g'.inner z v v ≤ L ^ 2 * g.inner z v v)
    (hy : y ∈ ball g x s) :
    (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g'.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E) x y) ≤ ENNReal.ofReal L *
      (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist 𝓘(ℝ, E) x y) := by
  set d := (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
      ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E) x y)
  refine ENNReal.le_mul_of_forall_lt (Or.inl (ENNReal.ofReal_pos.2 hL).ne')
    (Or.inl ENNReal.ofReal_ne_top) fun a ha b hb => ?_
  -- a shorter curve stays in the ball
  have hd : d < min b (ENNReal.ofReal s) := lt_min hb hy
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, -, -⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hd zero_lt_one
  rw [lt_min_iff] at hlen
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ ball g x s := fun u hu =>
    lt_of_le_of_lt ((Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn hγ0 rfl hu.1).trans
      (Manifold.pathELength_mono le_rfl hu.2)) hlen.2
  refine le_trans ?_ (mul_le_mul' ha.le hlen.1.le)
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g'.toRiemannianMetric⟩
  refine (Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn hγ0 hγ1 zero_le_one).trans ?_
  simp only [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
  rw [enorm_tangentSpace_eq g', enorm_tangentSpace_eq g, ← ENNReal.ofReal_mul hL.le]
  refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt (h _ (hmem u hu) _)).trans_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le]

end Riemannian
