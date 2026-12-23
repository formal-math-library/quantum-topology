/-
The trivial connection under small perturbations.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallHodge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallTrivial.Basic
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance
import Canon.Lemmas.InstantonFloer.Closed.GradientDerivSymmetric
import Canon.Lemmas.InstantonFloer.PerturbationLipschitz

/-!
# The trivial connection under a perturbation

The gradient of every perturbation vanishes at the trivial connection, by its covariance under
constant gauge transformations.  In square mean it is Lipschitz, and its derivative is bounded, by
multiples of the norm of the perturbation, so for small perturbations the trivial connection
stays non-degenerate over a perfect fundamental group.

* `FarTopology.InstantonClosed.zero_mem_criticalSet`: the trivial connection is critical.
* `FarTopology.InstantonClosed.exists_pos_isNondegenerate_zero`: non-degeneracy near zero.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory InstantonFloer.Closed
open Manifold.FrameHodge (codifferential)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)

omit [MeasurableSpace M] [BorelSpace M] in
/-- A derivative of a constant along the frame vanishes. -/
theorem deriv_const' (e : OrientedFrame o) (a : Fin 3) (c : ℍ[ℝ]) (x : M) :
    e.deriv a (fun _ => c) x = 0 :=
  Manifold.frameDeriv_fun_const e.toFun a c x

/-- **The gradient of every perturbation vanishes at the trivial connection.** -/
theorem gradient_zero [CompactSpace M] (π : P.Element) : P.gradient π 0 = 0 := by
  have hre := fun a x => (P.isConnection_gradient π isConnection_trivial a).2 x
  have hfix : ∀ q : ℍ[ℝ], ‖q‖ = 1 → ∀ a x,
      P.gradient π 0 a x = star q * P.gradient π 0 a x * q := by
    intro q hq a x
    have hg : (fun _ => q) ∈ gaugeGroup M := ⟨contMDiff_const, fun _ => hq⟩
    have h0 : gaugeTransform e (fun _ => q) (0 : Form M) = 0 := by
      funext b y
      simp [gaugeTransform, deriv_const']
    have h := congrFun (congrFun (P.gradient_gaugeTransform π hg isConnection_trivial) a) x
    rwa [h0] at h
  funext a x
  have hn : ∀ q : ℍ[ℝ], q.re * q.re + q.imI * q.imI + q.imJ * q.imJ + q.imK * q.imK = 1 →
      ‖q‖ = 1 := fun q h => by
    have h1 := Quaternion.normSq_eq_norm_mul_self q
    rw [Quaternion.normSq_def'] at h1
    nlinarith [norm_nonneg q]
  obtain ⟨qi, hqi⟩ : ∃ q : ℍ[ℝ], q = ⟨0, 1, 0, 0⟩ := ⟨_, rfl⟩
  obtain ⟨qj, hqj⟩ : ∃ q : ℍ[ℝ], q = ⟨0, 0, 1, 0⟩ := ⟨_, rfl⟩
  have hi := hfix qi (hn _ (by simp [hqi])) a x
  have hj := hfix qj (hn _ (by simp [hqj])) a x
  have h0 := hre a x
  have i1 := congrArg (fun q : ℍ[ℝ] => q.imJ) hi
  have i2 := congrArg (fun q : ℍ[ℝ] => q.imK) hi
  have j1 := congrArg (fun q : ℍ[ℝ] => q.imI) hj
  simp only [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    at i1 i2 j1
  simp [hqi, hqj, h0] at i1 i2 j1
  ext <;> simp <;> linarith

/-- **The trivial connection is critical for every perturbation.** -/
theorem zero_mem_criticalSet [CompactSpace M] (π : P.Element) :
    (0 : Form M) ∈ criticalSet P π := by
  refine ⟨isConnection_trivial, funext fun a => funext fun x => ?_⟩
  have hd : ∀ b, e.deriv b (0 : M → ℍ[ℝ]) x = 0 := fun b => deriv_const' e b 0 x
  simp [vectorField, gradient_zero P π, starCurvature, hd, Ring.lie_def]

variable [T2Space M] [ConnectedSpace M] {x₀ : M}

/-- **Non-degeneracy near zero.**  For small perturbations the trivial connection is
non-degenerate over a perfect fundamental group. -/
theorem exists_pos_isNondegenerate_zero [CompactSpace M]
    (hπ : _root_.commutator (FundamentalGroup M x₀) = ⊤) :
    ∃ r > 0, ∀ π : P.Element, P.norm π < r → IsNondegenerate P π 0 := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_sq_le_signature e hπ
  obtain ⟨K, hK0, hK⟩ := exists_l2_gradientDeriv_le P
  refine ⟨(4 * (C + 1) * (K + 1))⁻¹, by positivity, fun π hr u hu hhess => ?_⟩
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set ν := Manifold.frameVolume e.toFun
  set he := e.isFrame
  obtain ⟨hu1, -, hu2⟩ := hu
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h ν :=
    fun hh => hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set G := P.gradientDeriv π 0 u.2
  have hGc : ∀ a, Continuous (G a) := fun a =>
    continuous_gradientDeriv P π isConnection_trivial hu2 a
  simp only [hessian, extendedHessian, Prod.mk_add_mk, add_zero, Prod.mk_eq_zero] at hhess
  -- the equations of each coordinate
  have hcoord : ∀ L : ℍ[ℝ] →L[ℝ] ℝ,
      (∀ k x, Manifold.frameDeriv e.toFun k (fun y => L (u.1 y)) x +
        Manifold.frameCurl he (fun i y => L (u.2 i y)) k x = -L (G k x)) ∧
      ∀ x, codifferential he (fun i y => L (u.2 i y)) x = 0 := by
    intro L
    have hd : ∀ {f : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f → ∀ k x,
        Manifold.frameDeriv e.toFun k (fun y => L (f y)) x = L (e.deriv k f x) := fun hf k x =>
      deriv_clm_comp e L ((hf x).mdifferentiableAt (by simp)) k
    refine ⟨fun k x => ?_, fun x => ?_⟩
    · have h := congrArg L (congrFun (congrFun hhess.2 k) x)
      simp only [covDeriv, starCovCurl, Pi.add_apply, Pi.zero_apply, Ring.lie_def, zero_mul,
        mul_zero, sub_self, add_zero, sub_zero, map_add, map_sub, map_sum, map_smul, map_zero,
        smul_eq_mul] at h
      simp only [Manifold.frameCurl, hd hu1, hd (hu2 _).1]
      exact eq_neg_of_add_eq_zero_left h
    · have h := congrArg L (congrFun hhess.1 x)
      simp only [covAdjoint, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_self, add_zero,
        map_neg, map_add, map_sum, map_smul, map_zero, smul_eq_mul] at h
      simp only [codifferential, hd (hu2 _).1]
      exact h
  set sI : Fin 3 → ℍ[ℝ] →L[ℝ] ℝ := fun i => Manifold.FrameHodge.imCoord i
  have hnorm : ∀ q : ℍ[ℝ], q.re = 0 → ‖q‖ ^ 2 = ∑ i, sI i q ^ 2 := fun q hq => by
    rw [← real_inner_self_eq_norm_sq, Manifold.FrameHodge.inner_eq_coord]
    simp [sI, Manifold.FrameHodge.reCoord_apply, hq, sq]
  have hle : ∀ i (q : ℍ[ℝ]), sI i q ^ 2 ≤ ‖q‖ ^ 2 := fun i q => by
    rw [← real_inner_self_eq_norm_sq, Manifold.FrameHodge.inner_eq_coord]
    simp only [sI, ← sq]
    have := Finset.single_le_sum (f := fun j => Manifold.FrameHodge.imCoord j q ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_nonneg (Manifold.FrameHodge.reCoord q)]
  have hcoordc : ∀ i a, Continuous fun x => sI i (u.2 a x) := fun i a =>
    (sI i).continuous.comp (hu2 a).1.continuous
  set X := ∫ x, ∑ a, ‖u.2 a x‖ ^ 2 ∂ν
  have hX : X = ∑ i, ∫ x, ∑ a, sI i (u.2 a x) ^ 2 ∂ν := by
    rw [← integral_finsetSum _ fun i _ =>
      hint (h := fun x => ∑ a, sI i (u.2 a x) ^ 2) (continuous_finsetSum _ fun a _ => (hcoordc i a).pow 2)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => hnorm _ ((hu2 a).2 x)
  have hbound : ∀ i, ∫ x, ∑ a, sI i (u.2 a x) ^ 2 ∂ν ≤ C * ((K * P.norm π) ^ 2 * X) := by
    intro i
    have hφ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => sI i (u.1 y) := (sI i).contDiff.comp_contMDiff hu1
    have hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y a => sI i (u.2 a y) :=
      contMDiff_pi_space.2 fun a => (sI i).contDiff.comp_contMDiff (hu2 a).1
    have hc := Manifold.FrameHodge.contMDiff_frameCurl_pi he hb
    have hdφ := Manifold.FrameHodge.contMDiff_frameDeriv_pi he hφ
    refine (hC _ hb).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    refine le_trans ?_ (hK π 0 u.2 isConnection_trivial hu2)
    have horth := Manifold.FrameHodge.integral_sum_frameCurl_mul_eq_zero he hb hdφ
      fun k y => Manifold.frameCurl_frameDeriv he hφ k y
    simp only [(hcoord (sI i)).2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add]
    have hcc : Continuous fun x =>
        ∑ k, Manifold.frameCurl he (fun a y => sI i (u.2 a y)) k x ^ 2 :=
      continuous_finsetSum _ fun k _ => (contMDiff_pi_space.1 hc k).continuous.pow 2
    have hdd : Continuous fun x => ∑ k, Manifold.frameCurl he (fun a y => sI i (u.2 a y)) k x *
        Manifold.frameDeriv e.toFun k (fun y => sI i (u.1 y)) x :=
      continuous_finsetSum _ fun k _ =>
        (contMDiff_pi_space.1 hc k).continuous.mul (contMDiff_pi_space.1 hdφ k).continuous
    calc ∫ x, ∑ k, Manifold.frameCurl he (fun a y => sI i (u.2 a y)) k x ^ 2 ∂ν
        = ∫ x, ∑ k, Manifold.frameCurl he (fun a y => sI i (u.2 a y)) k x ^ 2 +
            2 * ∑ k, Manifold.frameCurl he (fun a y => sI i (u.2 a y)) k x *
              Manifold.frameDeriv e.toFun k (fun y => sI i (u.1 y)) x ∂ν := by
          rw [integral_add (hint hcc) ((hint hdd).const_mul 2), integral_const_mul, horth,
            mul_zero, add_zero]
      _ ≤ ∫ x, ∑ a, ‖G a x‖ ^ 2 ∂ν := by
          refine integral_mono (hint (hcc.add (continuous_const.mul hdd)))
            (hint (continuous_finsetSum _ fun a _ => (hGc a).norm.pow 2)) fun x => ?_
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun k _ => le_trans ?_ (hle i (G k x))
          have h := (hcoord (sI i)).1 k x
          rw [show sI i (G k x) = -(Manifold.frameDeriv e.toFun k (fun y => sI i (u.1 y)) x +
              Manifold.frameCurl he (fun a y => sI i (u.2 a y)) k x) by rw [h, neg_neg]]
          nlinarith [sq_nonneg (Manifold.frameDeriv e.toFun k (fun y => sI i (u.1 y)) x)]
  have hX0 : 0 ≤ X := integral_nonneg fun _ => by positivity
  have hsmall : 3 * C * (K * P.norm π) ^ 2 ≤ 1 / 2 := by
    have hN : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
    have h1 : P.norm π * (4 * (C + 1) * (K + 1)) ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_right hr.le
        (show (0 : ℝ) ≤ 4 * (C + 1) * (K + 1) by positivity)
      rwa [inv_mul_cancel₀ (by positivity)] at h2
    have h3 : (4 * (C + 1)) * (K * P.norm π) ≤ 1 := by nlinarith [mul_nonneg hC0 hN]
    have h4 : K * P.norm π ≤ 1 / 4 := by nlinarith [mul_nonneg hC0 (mul_nonneg hK0 hN)]
    nlinarith [mul_nonneg hC0 (mul_nonneg hK0 hN), mul_nonneg hK0 hN]
  have hX1 : X = 0 := by
    have h : X ≤ ∑ _i : Fin 3, C * ((K * P.norm π) ^ 2 * X) :=
      hX.le.trans (Finset.sum_le_sum fun i _ => hbound i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at h
    nlinarith
  have hz := eq_zero_of_integral_eq_zero (e := e)
    (continuous_finsetSum _ fun a _ => (hu2 a).1.continuous.norm.pow 2)
    (fun x => Finset.sum_nonneg fun a _ => sq_nonneg _)
    (hint (continuous_finsetSum _ fun a _ => (hu2 a).1.continuous.norm.pow 2)) hX1
  have hu0 : u.2 = 0 := by
    funext a x
    have h := congrFun hz x
    simp only [Pi.pow_apply, Pi.zero_apply] at h
    rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _] at h
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (h a (Finset.mem_univ a)))
  have hG0 : G = 0 := by
    funext a x
    simp [G, hu0, PerturbationFamily.gradientDeriv]
  refine ⟨hu0, ?_⟩
  funext k x
  have h := congrFun (congrFun hhess.2 k) x
  rw [show P.gradientDeriv π 0 u.2 = 0 from hG0] at h
  simp only [Pi.add_apply, Pi.zero_apply, add_zero] at h
  have hd : ∀ b, e.deriv b (0 : M → ℍ[ℝ]) x = 0 := fun b => deriv_const' e b 0 x
  simpa [starCovCurl, hu0, hd, Ring.lie_def] using h

end FarTopology.InstantonClosed

end
