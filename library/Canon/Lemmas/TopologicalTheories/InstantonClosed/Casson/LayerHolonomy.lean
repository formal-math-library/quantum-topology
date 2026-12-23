/-
The curvature equation in a layer, and the holonomy round loops without curvature along them.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerGradient
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The equation of a layer and the covariance of its holonomy

At a point of a layer the equation `*F_A + s ν = 0`, for a gradient `ν` of the cylinder function,
says that the pulled back curvature vanishes on time with either coordinate of the disc and is
`-s` times the density times the imaginary part of the holonomy on the disc.  Where the curvature
vanishes on the time and a vector along a loop, the holonomy based on the loop is covariantly
constant in that vector.

## Main results

* `FarTopology.InstantonClosed.Casson.IsLayer.critical_iff`: the equation in coordinates.
* `FarTopology.InstantonClosed.Casson.fderiv_layerHolonomy_add_lie`,
  `fderiv_imPart_layerHolonomy_add_lie`: the holonomy is parallel.
-/

noncomputable section

open InstantonFloer.Closed MeasureTheory Metric Set Filter
open scoped Manifold ContDiff Quaternion Topology

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {φ : ℝ × EuclideanSpace ℝ (Fin 2) → M} {A ν : Form M}

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- **The equation in a layer**: `*F_A + s ν = 0` at a point, in the coordinates of the layer. -/
theorem IsLayer.critical_iff (hφ : IsLayer e φ) (hA : IsConnection A)
    (hν : IsGradient e (hφ.datum.eval e) A ν) (s : ℝ) {t : ℝ × EuclideanSpace ℝ (Fin 2)}
    (ht : ‖t.2‖ < 1) :
    (∀ a, starCurvature e A a (φ t) + s • ν a (φ t) = 0) ↔
      layerCurvature e φ A t (layerVec 0) (layerVec 1) = 0 ∧
        layerCurvature e φ A t (layerVec 0) (layerVec 2) = 0 ∧
        layerCurvature e φ A t (layerVec 1) (layerVec 2) =
          -(s * layerDensity t.2) • imPart (layerHolonomy e φ A t) := by
  have hJ := (hφ.jacobian_pos t ht.le).ne'
  set k := s * (layerDensity t.2 / layerJacobian e φ t)
  set P := imPart (layerHolonomy e φ A t)
  have hsum : ∀ v w, ∑ a, layerMinor e φ t v w a • (starCurvature e A a (φ t) + s • ν a (φ t)) =
      layerCurvature e φ A t v w +
        (k * ∑ a, layerMinor e φ t v w a * layerCoeff e φ t (layerVec 0) a) • P := fun v w => by
    rw [layerCurvature_eq hφ.contMDiff hA, Finset.mul_sum, Finset.sum_smul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hφ.gradient_apply hA hν ht a, smul_add, smul_smul, smul_smul]
    congr 2
    simp only [k]
    ring
  have h01 : ∑ a, layerMinor e φ t (layerVec 0) (layerVec 1) a *
      layerCoeff e φ t (layerVec 0) a = 0 := by
    simp only [Fin.sum_univ_three, layerMinor, show (0 : Fin 3) + 1 = 1 from rfl,
      show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl]
    ring
  have h02 : ∑ a, layerMinor e φ t (layerVec 0) (layerVec 2) a *
      layerCoeff e φ t (layerVec 0) a = 0 := by
    simp only [Fin.sum_univ_three, layerMinor, show (0 : Fin 3) + 1 = 1 from rfl,
      show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl]
    ring
  have h12 : k * ∑ a, layerMinor e φ t (layerVec 1) (layerVec 2) a *
      layerCoeff e φ t (layerVec 0) a = s * layerDensity t.2 := by
    rw [show ∑ a, layerMinor e φ t (layerVec 1) (layerVec 2) a *
        layerCoeff e φ t (layerVec 0) a = layerJacobian e φ t by
      simp only [layerJacobian, Matrix.det_fin_three, Matrix.of_apply, Fin.sum_univ_three,
        layerMinor, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
        show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
        show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
      ring]
    simp only [k]
    field_simp
  constructor
  · intro h
    have hz : ∀ v w, ∑ a, layerMinor e φ t v w a •
        (starCurvature e A a (φ t) + s • ν a (φ t)) = 0 := fun v w => by simp [h]
    refine ⟨?_, ?_, ?_⟩
    · have h1 := hz (layerVec 0) (layerVec 1)
      rwa [hsum, h01, mul_zero, zero_smul, add_zero] at h1
    · have h2 := hz (layerVec 0) (layerVec 2)
      rwa [hsum, h02, mul_zero, zero_smul, add_zero] at h2
    · have h3 := hz (layerVec 1) (layerVec 2)
      rw [hsum, h12] at h3
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h3
  · rintro ⟨c01, c02, c12⟩
    exact eq_zero_of_minors hJ (by rw [hsum, h01, mul_zero, zero_smul, c01, add_zero])
      (by rw [hsum, h02, mul_zero, zero_smul, c02, add_zero])
      (by rw [hsum, h12, c12, neg_smul, neg_add_cancel])

section Covariance

variable (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ)
  (hper : ∀ y, Function.Periodic (fun τ => φ (τ, y)) (2 * Real.pi))
include hs hper

/-- The pull-back along periodic loops is periodic. -/
theorem layerPullback_periodic (A : Form M) (t v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    layerPullback e φ A (t.1 + 2 * Real.pi, t.2) v = layerPullback e φ A t v := by
  set c : ℝ × EuclideanSpace ℝ (Fin 2) := (2 * Real.pi, 0)
  have hf : φ ∘ (fun t' => t' + c) = φ := funext fun t' => by
    show φ (t'.1 + 2 * Real.pi, t'.2 + 0) = φ t'
    rw [add_zero]
    exact hper t'.2 t'.1
  have hh : HasFDerivAt (fun t' : ℝ × EuclideanSpace ℝ (Fin 2) => t' + c)
      (ContinuousLinearMap.id ℝ _) t := (hasFDerivAt_id t).add_const c
  have hm := mfderiv_comp t (g := φ) (f := fun t' => t' + c)
    ((hs _).mdifferentiableAt (by simp)) hh.differentiableAt.mdifferentiableAt
  rw [hf, mfderiv_eq_fderiv, hh.fderiv] at hm
  have hd : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ t v =
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ (t + c) v :=
    congrFun (congrArg DFunLike.coe hm) v
  have hφc : φ (t + c) = φ t := congrFun hf t
  rw [show (t.1 + 2 * Real.pi, t.2) = t + c by simp [c, Prod.ext_iff]]
  refine Finset.sum_congr rfl fun a _ => ?_
  show e.isFrame.coeff a (φ (t + c)) _ • A a (φ (t + c)) = e.isFrame.coeff a (φ t) _ • A a (φ t)
  rw [hd]
  generalize mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ (t + c) v = V
  rw [hφc]

/-- **The holonomy is parallel**: where the curvature vanishes on the time and `v` along the loop
through `t`, the covariant derivative of the holonomy in the direction `v` vanishes at `t`. -/
theorem fderiv_layerHolonomy_add_lie (hA : IsConnection A)
    (t v : ℝ × EuclideanSpace ℝ (Fin 2))
    (hC : ∀ r, layerCurvature e φ A (t.1 + r, t.2) (layerVec 0) v = 0) :
    fderiv ℝ (layerHolonomy e φ A) t v +
      ⁅layerPullback e φ A t v, layerHolonomy e φ A t⁆ = 0 := by
  set a : ℝ × EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] := loopPullback e φ A
  set b : ℝ × EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] := fun t' => layerPullback e φ A t' v
  set T := LinearTransport.transport 0 a
  obtain ⟨S, hSs⟩ := exists_clm_eq_star
  set z : ℝ → ℝ × EuclideanSpace ℝ (Fin 2) := fun r => (t.1 + r, t.2)
  have ha : ContDiff ℝ ∞ a := contDiff_loopPullback e hs hA
  have hb : ContDiff ℝ ∞ b := contDiff_layerPullback hs hA v
  have hre := re_loopPullback e (q := φ) hA
  have hT : ContDiff ℝ ∞ T := LinearTransport.contDiff_transport 0 ha
  have hTd : ∀ p, DifferentiableAt ℝ T p := fun p => (hT.differentiable (by simp)) p
  have hdT : ContDiff ℝ ∞ (fderiv ℝ T) := hT.fderiv_right (by simp)
  have hunit : ∀ p, star (T p) * T p = 1 ∧ T p * star (T p) = 1 := fun p =>
    LinearTransport.star_mul_self_of_norm_eq_one (LinearTransport.norm_transport 0 ha hre p)
  have hτ : ∀ p, fderiv ℝ T p (layerVec 0) = -a p * T p := fun p => by
    have h1 := (hTd p).hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, p.2)) p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact h1.unique (LinearTransport.hasDerivAt_transport 0 ha p.1 p.2)
  have hz : ∀ r, HasDerivAt z (layerVec 0) r := fun r =>
    HasDerivAt.prodMk ((hasDerivAt_id r).const_add t.1) (hasDerivAt_const r t.2)
  set D : ℝ × EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] := fun p => fderiv ℝ T p v + b p * T p
  have hf : ∀ r, HasDerivAt (fun r' => star (T (z r')) * D (z r')) 0 r := fun r => by
    set p := z r
    have hTz : HasDerivAt (fun r' => T (z r')) (-a p * T p) r := by
      have h0 := (hTd p).hasFDerivAt.comp_hasDerivAt r (hz r)
      exact h0.congr_deriv (hτ p)
    have hsT : HasDerivAt (fun r' => star (T (z r'))) (star (T p) * a p) r := by
      simp only [← hSs]
      refine (S.hasFDerivAt.comp_hasDerivAt r hTz).congr_deriv ?_
      rw [hSs, hSs, StarMul.star_mul, star_neg, Quaternion.star_eq_neg.2 (hre p), neg_neg]
    have hdz : HasDerivAt (fun r' => fderiv ℝ T (z r') v)
        (-(fderiv ℝ a p v * T p + a p * fderiv ℝ T p v)) r := by
      refine ((((ContinuousLinearMap.apply ℝ ℍ[ℝ] v).hasFDerivAt.comp p
        ((hdT.differentiable (by simp)) p).hasFDerivAt).comp_hasDerivAt r (hz r))).congr_deriv ?_
      show fderiv ℝ (fderiv ℝ T) p (layerVec 0) v = _
      have h2 : HasFDerivAt (fun y => fderiv ℝ T y (layerVec 0))
          (((ContinuousLinearMap.apply ℝ ℍ[ℝ] (layerVec 0))).comp (fderiv ℝ (fderiv ℝ T) p)) p :=
        (ContinuousLinearMap.apply ℝ ℍ[ℝ] (layerVec 0)).hasFDerivAt.comp p
          ((hdT.differentiable (by simp)) p).hasFDerivAt
      rw [funext hτ] at h2
      rw [(hT.contDiffAt.isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.2 le_top)).eq]
      refine (congrArg (fun F : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℍ[ℝ] => F v)
        h2.fderiv.symm).trans ?_
      simp only [neg_mul]
      rw [fderiv_fun_neg, fderiv_fun_mul' ((ha.differentiable (by simp)) p) (hTd p)]
      simp
      abel
    have hbz : HasDerivAt (fun r' => b (z r')) (fderiv ℝ b p (layerVec 0)) r := by
      have h3 := ((hb.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt r (hz r)
      exact h3
    refine (hsT.mul (hdz.add (hbz.mul hTz))).congr_deriv ?_
    have hc : fderiv ℝ b p (layerVec 0) - fderiv ℝ a p v + (a p * b p - b p * a p) = 0 := hC r
    have hc' : fderiv ℝ b p (layerVec 0) = fderiv ℝ a p v - (a p * b p - b p * a p) :=
      eq_sub_of_add_eq (sub_eq_zero.1 (by rw [← hc]; abel))
    simp only [Pi.add_apply, Pi.mul_apply, hc', p]
    noncomm_ring
  have hconst := is_const_of_deriv_eq_zero (fun r => (hf r).differentiableAt)
    (fun r => (hf r).deriv) (2 * Real.pi) 0
  simp only [z, add_zero] at hconst
  set P := layerHolonomy e φ A t
  have hP : T (t.1 + 2 * Real.pi, t.2) = P * T t := by
    rw [show P = _ from layerHolonomy_eq hs hA 0 t, mul_assoc, (hunit t).1, mul_one]
  have hbp : b (t.1 + 2 * Real.pi, t.2) = b t := layerPullback_periodic hs hper A t v
  have hD : fderiv ℝ T (t.1 + 2 * Real.pi, t.2) v + b t * (P * T t) =
      P * (fderiv ℝ T t v + b t * T t) := by
    calc fderiv ℝ T (t.1 + 2 * Real.pi, t.2) v + b t * (P * T t)
        = D (t.1 + 2 * Real.pi, t.2) := by simp only [D, hbp, hP]
      _ = T (t.1 + 2 * Real.pi, t.2) * (star (T t) * D t) := by
          rw [show star (T t) * D t = _ from hconst.symm, ← mul_assoc, (hunit _).2, one_mul]
      _ = P * (fderiv ℝ T t v + b t * T t) := by
          rw [hP, mul_assoc P, ← mul_assoc (T t), (hunit t).2, one_mul]
  have hnull : fderiv ℝ T t v * star (T t) + T t * star (fderiv ℝ T t v) = 0 := by
    have h1 := ((hTd t).hasFDerivAt.mul' (S.hasFDerivAt.comp t (hTd t).hasFDerivAt)).fderiv
    have h2 : T * (S ∘ T) = fun _ => 1 := funext fun p => by simp [hSs, (hunit p).2]
    rw [h2, fderiv_fun_const] at h1
    have h3 := congrArg (fun F : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℍ[ℝ] => F v) h1
    simpa [hSs, add_comm] using h3.symm
  set c : ℝ × EuclideanSpace ℝ (Fin 2) := (2 * Real.pi, 0)
  have hH : layerHolonomy e φ A = fun p => T (p + c) * (S ∘ T) p := funext fun p => by
    rw [layerHolonomy_eq hs hA 0 p]
    simp only [Function.comp_apply, hSs, T, a]
    congr 2
    simp [c, Prod.ext_iff]
  have htc : t + c = (t.1 + 2 * Real.pi, t.2) := by simp [c, Prod.ext_iff]
  have hd : fderiv ℝ (layerHolonomy e φ A) t v =
      fderiv ℝ T (t + c) v * star (T t) + T (t + c) * star (fderiv ℝ T t v) := by
    rw [hH]
    show fderiv ℝ (fun p => (T ∘ fun x => id x + c) p * (S ∘ T) p) t v = _
    rw [(((hTd (t + c)).hasFDerivAt.comp t ((hasFDerivAt_id t).add_const c)).fun_mul'
      (S.hasFDerivAt.comp t (hTd t).hasFDerivAt)).fderiv]
    simp [hSs, add_comm]
  rw [hd, htc, eq_sub_of_add_eq hD, hP, Ring.lie_def]
  calc _ = P * (fderiv ℝ T t v * star (T t) + T t * star (fderiv ℝ T t v)) +
        P * b t * (T t * star (T t)) - b t * P * (T t * star (T t)) + (b t * P - P * b t) := by
        noncomm_ring
    _ = 0 := by rw [hnull, (hunit t).2]; noncomm_ring

/-- **The imaginary part of the holonomy is parallel.** -/
theorem fderiv_imPart_layerHolonomy_add_lie (hA : IsConnection A)
    (t v : ℝ × EuclideanSpace ℝ (Fin 2))
    (hC : ∀ r, layerCurvature e φ A (t.1 + r, t.2) (layerVec 0) v = 0) :
    fderiv ℝ (fun t' => imPart (layerHolonomy e φ A t')) t v +
      ⁅layerPullback e φ A t v, imPart (layerHolonomy e φ A t)⁆ = 0 := by
  have h := fderiv_layerHolonomy_add_lie hs hper hA t v hC
  set P := layerHolonomy e φ A t
  set b := layerPullback e φ A t v
  have hb : star b = -b := Quaternion.star_eq_neg.2 (re_layerPullback hA t v)
  have hd := ((contDiff_layerHolonomy (e := e) hs hA).differentiable (by simp)) t
  have hdi : fderiv ℝ (fun t' => imPart (layerHolonomy e φ A t')) t v =
      imPart (fderiv ℝ (layerHolonomy e φ A) t v) := by
    obtain ⟨S, hSs⟩ := exists_clm_eq_star
    let Q : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ ℍ[ℝ] - S)
    have hQ : ∀ q, imPart q = Q q := fun q => by simp [imPart, Q, hSs]
    simp only [hQ]
    exact congrArg (fun F : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℍ[ℝ] => F v)
      (Q.hasFDerivAt.comp t hd.hasFDerivAt).fderiv
  rw [hdi, eq_neg_of_add_eq_zero_left h, Ring.lie_def, Ring.lie_def]
  simp only [imPart, star_neg, star_sub, StarMul.star_mul, hb, mul_sub, sub_mul, mul_smul_comm,
    smul_mul_assoc, mul_neg, neg_mul]
  module

end Covariance

end FarTopology.InstantonClosed.Casson

end
