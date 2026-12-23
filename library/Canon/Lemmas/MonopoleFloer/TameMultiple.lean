/-
Multiples of tame perturbations of the Chern-Simons-Dirac functional.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Sum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.TameFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.DualEstimate

/-!
# Multiples of tame perturbations

The multiples of a tame perturbation of the Chern-Simons-Dirac functional are tame, so they are a
family of tame perturbations with a real parameter.

## Main results

* `MonopoleFloer.IsTame.smul`: multiples of tame perturbations are tame.
* `MonopoleFloer.IsTame.exists_tameFamily`: the family of the multiples.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory SeibergWitten Filter FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Derivatives of all orders of a multiple. -/
theorem fieldDerivative_smul (r : ℝ) (q : Field Y → Field Y) {m : ℕ} (h : Fin m → Field Y)
    (x : Field Y) : fieldDerivative (r • q) h x = r • fieldDerivative q h x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    have h1 (s : ℝ) := ih (Fin.tail h) (x + s • h 0)
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · show deriv (fun s : ℝ => (fieldDerivative (r • q) (Fin.tail h) (x + s • h 0)).1 y) 0 = _
      simp only [h1]
      exact deriv_const_smul_field r _
    · show deriv (fun s : ℝ => (fieldDerivative (r • q) (Fin.tail h) (x + s • h 0)).2 y) 0 = _
      simp only [h1]
      exact deriv_const_smul_field r _

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Multiples of maps whose derivatives extend continuously, for homogeneous norms. -/
theorem extendsContinuously_smul {k m : ℕ} {σ : Fin m → (ℝ → Field Y) → ℝ}
    {l : (ℝ → Field Y) → ℝ} (r : ℝ)
    (hl : ∀ {z : ℝ → Field Y}, IsSmoothFamily z → l (r • z) ≤ |r| * l z)
    (hσ : ∀ i z, 0 ≤ σ i z) (hq : IsSmoothMap q) (h : ExtendsContinuously e q k σ l) :
    ExtendsContinuously e (r • q) k σ l := by
  have hs {v : Fin m → ℝ → Field Y} (hv : ∀ i, IsSmoothFamily (v i)) {z : ℝ → Field Y}
      (hz : IsSmoothFamily z) : IsSmoothFamily (slicewiseDerivative q v z) :=
    isSmoothFamily_fieldDerivative hq hv hz
  have hr (v : Fin m → ℝ → Field Y) (z : ℝ → Field Y) :
      slicewiseDerivative (r • q) v z = r • slicewiseDerivative q v z :=
    funext fun t => fieldDerivative_smul r q _ _
  refine ⟨fun z hz => ?_, fun z hz hc ε hε => ?_⟩
  · obtain ⟨C, hC⟩ := h.1 z hz
    refine ⟨|r| * C, fun v hv => ?_⟩
    rw [hr, mul_assoc]
    exact (hl (hs hv hz)).trans (mul_le_mul_of_nonneg_left (hC v hv) (abs_nonneg r))
  · filter_upwards [h.2 z hz hc (ε / (|r| + 1)) (by positivity)] with p hp v hv
    rw [hr, hr, ← smul_sub]
    refine (hl ((smoothPaths Y).sub_mem (hs hv (hz _)) (hs hv (hz _)))).trans
      ((mul_le_mul_of_nonneg_left (hp v hv) (abs_nonneg r)).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => hσ i _)
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hε.le

variable [CompactSpace Y]

include he in
/-- The dual norms of multiples. -/
theorem dualPathNorm_smul_le (k : ℕ) {z : ℝ → Field Y} (hz : IsSmoothFamily z) (r : ℝ) :
    dualPathNorm e k (r • z) ≤ |r| * dualPathNorm e k z := by
  refine Real.sSup_le ?_ (mul_nonneg (abs_nonneg r) (dualPathNorm_nonneg k z))
  rintro s ⟨w, hw, hs, hn, rfl⟩
  have h1 : pathPairing e (r • z) w = pathPairing e z (r • w) := by
    simp only [pathPairing, fieldInner, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      real_inner_smul_left, real_inner_smul_right, mul_assoc, mul_left_comm]
  rw [h1]
  refine (pathPairing_le_mul he hz ((smoothPaths Y).smul_mem r hw)
    ((tsupport_smul_subset_right (fun _ => r) w).trans hs) k).trans ?_
  rw [pathNormNat_smul he k hw, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (dualPathNorm_nonneg k z) hn)
    (abs_nonneg r)

omit [CompactSpace Y] in
/-- The covariant norms of multiples. -/
theorem covariantNormSq_smul (c : ℝ → Y → ℝ) (a : ℝ → Y → Fin 3 → ℝ) {w : ℝ → Field Y}
    (hw : IsSmoothFamily w) (r : ℝ) :
    covariantNormSq he u c a (r • w) = r ^ 2 * covariantNormSq he u c a w := by
  have h1 (t : ℝ) (y : Y) :
      covariantSq he u c a (r • w) t y = r ^ 2 * covariantSq he u c a w t y := by
    have h2 (i : Fin 3) : frameDeriv e i (r • (w t).2) y = r • frameDeriv e i (w t).2 y :=
      frameDeriv_const_smul i _ ((isSmoothField_slice hw t).2.mdifferentiableAt (by simp))
    have h3 (i j : Fin 3) : frameDeriv e j (fun p => r * (w t).1 p i) y =
        r * frameDeriv e j (fun p => (w t).1 p i) y :=
      frameDeriv_const_smul j _ ((contMDiff_pi_space.1
        (isSmoothField_slice hw t).1 i).mdifferentiableAt (by simp))
    have h4 : deriv (fun s => r • (w s).2 y) t = r • deriv (fun s => (w s).2 y) t :=
      deriv_const_smul_field r _
    have h5 (i : Fin 3) : deriv (fun s => r * (w s).1 y i) t = r * deriv (fun s => (w s).1 y i) t :=
      deriv_const_mul_field r
    have h6 (i : Fin 3) : spinorDeriv he u y (a t y) (r • (w t).2 y)
        (fun j => frameDeriv e j (r • (w t).2) y) i = r • spinorDeriv he u y (a t y) ((w t).2 y)
          (fun j => frameDeriv e j (w t).2 y) i := by
      simp only [spinorDeriv, h2, mul_smul_comm, smul_mul_assoc]
      module
    have h7 : deriv (fun s => r • (w s).2 y) t + (c t y / 2) •
        spinorSMul (direction he u y) Complex.I (r • (w t).2 y) =
          r • (deriv (fun s => (w s).2 y) t + (c t y / 2) •
            spinorSMul (direction he u y) Complex.I ((w t).2 y)) := by
      simp only [h4, spinorSMul_smul, smul_add, smul_comm r]
    change ‖r • (w t).2 y‖ ^ 2 + ∑ i, (r * (w t).1 y i) ^ 2 + ‖_‖ ^ 2 + ∑ i, ‖spinorDeriv he u y
      (a t y) (r • (w t).2 y) (fun j => frameDeriv e j (r • (w t).2) y) i‖ ^ 2 +
        ∑ i, deriv (fun s => r * (w s).1 y i) t ^ 2 +
          ∑ i, ∑ j, frameDeriv e j (fun p => r * (w t).1 p i) y ^ 2 = _
    simp only [h6, h5, h3, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum,
      covariantSq, Pi.smul_apply, Prod.smul_snd, h7]
    ring
  change ∫ t in Icc (0 : ℝ) 1, ∫ y, covariantSq he u c a (r • w) t y ∂frameVolume e =
    r ^ 2 * ∫ t in Icc (0 : ℝ) 1, ∫ y, covariantSq he u c a w t y ∂frameVolume e
  simp only [h1, integral_const_mul]

variable [T2Space Y]

/-- **Multiples of tame perturbations are tame.** -/
theorem IsTame.smul (hq : IsTame he u q) (r : ℝ) : IsTame he u (r • q) where
  exists_gradient := by
    obtain ⟨f, hf, hfd⟩ := hq.exists_gradient
    refine ⟨r • f, fun g hg x hx => congrArg (r • ·) (hf g hg x hx), fun x h hx hh => ?_⟩
    have h1 : fieldInner e ((r • q) x) h = r * fieldInner e (q x) h := by
      simp only [fieldInner, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [real_inner_smul_left, Fin.sum_univ_three]
      ring
    rw [h1]
    exact (hfd x h hx hh).const_mul r
  smooth n z hz := isSmoothFamily_smul (hq.smooth n z hz) contDiff_const
  smooth_sobolev k hk m := extendsContinuously_smul r (fun hz => (pathNormNat_smul he k hz r).le)
    (fun _ _ => Real.sqrt_nonneg _) hq.smooth (hq.smooth_sobolev k hk m)
  continuous_sobolev j hj := extendsContinuously_smul r (fun hz => (pathNormNat_smul he j hz r).le)
    (fun _ _ => Real.sqrt_nonneg _) hq.smooth (hq.continuous_sobolev j hj)
  derivative_sobolev k hk j hj m := extendsContinuously_smul r
    (fun hz => (pathNormNat_smul he j hz r).le) (Fin.cases (fun _ => Real.sqrt_nonneg _)
      fun _ _ => Real.sqrt_nonneg _) hq.smooth (hq.derivative_sobolev k hk j hj m)
  derivative_sobolev_dual k hk j hj m := extendsContinuously_smul r
    (fun hz => dualPathNorm_smul_le (he := he) j hz r) (Fin.cases (dualPathNorm_nonneg j)
      fun _ _ => Real.sqrt_nonneg _) hq.smooth (hq.derivative_sobolev_dual k hk j hj m)
  linear_bound := by
    obtain ⟨C, hC⟩ := hq.linear_bound
    refine ⟨|r| * C, fun x hx => ?_⟩
    rw [show (r • q) x = r • q x from rfl, fieldNorm_smul he 0 (isSmoothField_apply hq.smooth hx),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x hx) (abs_nonneg r)
  covariant_bound c₀ a₀ hc₀ ha₀ := by
    obtain ⟨μ, hμ⟩ := hq.covariant_bound c₀ a₀ hc₀ ha₀
    refine ⟨fun s => |r| * μ s, fun c z hc hz => ?_⟩
    rw [show (fun t => (r • q) (z t)) = r • fun t => q (z t) from rfl, covariantNormSq_smul _ _
      (IsSmoothMap.isSmoothFamily hq.smooth hz), Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
    exact mul_le_mul_of_nonneg_left (hμ c z hc hz) (abs_nonneg r)
  continuous_slice x hx hc := by
    have h := (hq.continuous_slice x hx hc).const_mul |r|
    rw [mul_zero] at h
    refine h.congr fun p => ?_
    rw [← fieldNorm_smul he 0 (isSmoothField_sub (isSmoothField_apply hq.smooth (hx _))
      (isSmoothField_apply hq.smooth (hx _))), smul_sub]
    rfl
  derivative_slice x hx := by
    obtain ⟨C, hC⟩ := hq.derivative_slice x hx
    refine ⟨|r| * C, fun h hh => ?_⟩
    rw [fieldDerivative_smul, fieldNorm_smul he 0 (isSmoothField_fieldDerivative hq.smooth hx hh),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC h hh) (abs_nonneg r)
  derivative_slice_continuous x hx hc ε hε := by
    filter_upwards [hq.derivative_slice_continuous x hx hc (ε / (|r| + 1)) (by positivity)] with p
      hp h hh
    rw [fieldDerivative_smul, fieldDerivative_smul, ← smul_sub, fieldNorm_smul he 0
      (isSmoothField_sub (isSmoothField_fieldDerivative hq.smooth (hx _) hh)
        (isSmoothField_fieldDerivative hq.smooth (hx _) hh))]
    refine (mul_le_mul_of_nonneg_left (hp h hh) (abs_nonneg r)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hε.le

/-- **The multiples of a tame perturbation** are a family of tame perturbations. -/
theorem IsTame.exists_tameFamily (hq : IsTame he u q) :
    ∃ Q : TameFamily he u ℝ, ∀ r, Q.map r = r • q :=
  ⟨{  map := LinearMap.toSpanSingleton ℝ _ q
      isTame := hq.smul
      exists_pathNormNat_le := fun k z hz => ⟨pathNormNat e k fun t => q (z t), fun r =>
        (pathNormNat_smul he k (IsSmoothMap.isSmoothFamily hq.smooth hz) r).le.trans_eq
          (mul_comm _ _)⟩ }, fun _ => rfl⟩

end MonopoleFloer
