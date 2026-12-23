/-
The operator of Laplace on a cylinder and square integrable functions.
-/
import Canon.Lemmas.MonopoleFloer.PathNorm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.ScalarSolution

/-!
# The operator of Laplace on a cylinder

On the cylinder over a closed framed three-manifold let `m ≥ 0` be a bounded potential with a gap on
each slice.  Then the functions `-div (dF) + m F`, `F` smooth with compact support, are dense in
square mean: the solutions of the equation for a given test function are square integrable and are
cut off in the time.

## Main definitions

* `MonopoleFloer.cylinderLaplacian he F`: the divergence of the gradient.

## Main results

* `MonopoleFloer.cylinderLaplacian_time_mul`: the product with a function of the time.
* `MonopoleFloer.integral_mul_cylinderLaplacian`: integration by parts.
* `MonopoleFloer.ae_eq_zero_of_forall_integral_mul_laplacian`: the functions are dense.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.MonopoleKnot (exists_scalarSolution)
open FurtherProofs.PropertyP (frameDeriv_cylinderFrame_succ frameDeriv_cylinderFrame_zero
  frameDivergence_cylinderFrame)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {F G : ℝ × Y → ℝ}

/-- The divergence of the gradient of a function on the cylinder. -/
def cylinderLaplacian (F : ℝ × Y → ℝ) (x : ℝ × Y) : ℝ :=
  ∑ i, (frameDeriv (cylinderFrame e) i (frameDeriv (cylinderFrame e) i F) x +
    frameDivergence (isLocalFrameOn_cylinderFrame he) i x * frameDeriv (cylinderFrame e) i F x)

include he in
/-- The derivatives of a smooth function on the cylinder are smooth. -/
theorem contMDiff_frameDeriv_cylinderFrame (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F)
    (i : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (frameDeriv (cylinderFrame e) i F) :=
  contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn (isLocalFrameOn_cylinderFrame he) i)
    hF

/-- The result is smooth. -/
theorem contMDiff_cylinderLaplacian (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (cylinderLaplacian he F) :=
  ContMDiff.sum fun i _ => (contMDiff_frameDeriv_cylinderFrame he
    (contMDiff_frameDeriv_cylinderFrame he hF i) i).add ((contMDiff_frameDivergence
      (isLocalFrameOn_cylinderFrame he) i).mul (contMDiff_frameDeriv_cylinderFrame he hF i))

/-- The result vanishes off the support of the function. -/
theorem cylinderLaplacian_eq_zero {x : ℝ × Y} (hx : x ∉ tsupport F) :
    cylinderLaplacian he F x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : tsupport (frameDeriv (cylinderFrame e) i F) ⊆ tsupport F :=
    closure_minimal (fun _ h => by_contra fun h' =>
      h (frameDeriv_eq_zero_of_notMem_tsupport _ _ h')) (isClosed_tsupport F)
  rw [frameDeriv_eq_zero_of_notMem_tsupport _ _ hx,
    frameDeriv_eq_zero_of_notMem_tsupport _ _ fun h' => hx (h h'), mul_zero, add_zero]

/-- The operator is linear. -/
theorem cylinderLaplacian_add_smul (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ G) (c : ℝ) :
    cylinderLaplacian he (F + c • G) = cylinderLaplacian he F + c • cylinderLaplacian he G := by
  have h {F G : ℝ × Y → ℝ} (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F)
      (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ G) (i : Fin 4) :
      frameDeriv (cylinderFrame e) i (F + c • G) =
        frameDeriv (cylinderFrame e) i F + c • frameDeriv (cylinderFrame e) i G := funext fun x =>
    (frameDeriv_fun_add _ i (hF.mdifferentiable (by simp) x)
      (((c • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hG).mdifferentiable
        (by simp) x)).trans (congrArg (_ + ·)
        (frameDeriv_clm_apply _ i (c • ContinuousLinearMap.id ℝ ℝ)
          (hG.mdifferentiable (by simp) x)))
  funext x
  simp only [cylinderLaplacian, h hF hG, h (contMDiff_frameDeriv_cylinderFrame he hF _)
    (contMDiff_frameDeriv_cylinderFrame he hG _), Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

variable [T2Space Y] [CompactSpace Y]

/-- The product with a function of the time. -/
theorem cylinderLaplacian_time_mul {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F) (x : ℝ × Y) :
    cylinderLaplacian he (fun x => χ x.1 * F x) x = χ x.1 * cylinderLaplacian he F x +
      (2 * deriv χ x.1 * frameDeriv (cylinderFrame e) 0 F x + deriv (deriv χ) x.1 * F x) := by
  have hd {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (x : ℝ × Y) :
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) (fun x : ℝ × Y => χ x.1) x :=
    (hχ.contMDiff.comp contMDiff_fst).mdifferentiable (by simp) x
  have h0 {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {F : ℝ × Y → ℝ}
      (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F) (x : ℝ × Y) :
      frameDeriv (cylinderFrame e) 0 (fun x => χ x.1 * F x) x =
        χ x.1 * frameDeriv (cylinderFrame e) 0 F x + deriv χ x.1 * F x := by
    rw [frameDeriv_fun_mul _ _ (hd hχ x) (hF.mdifferentiable (by simp) x),
      frameDeriv_cylinderFrame_zero (hd hχ x)]
  have hs {F : ℝ × Y → ℝ} (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F) (i : Fin 3)
      (x : ℝ × Y) : frameDeriv (cylinderFrame e) i.succ (fun x => χ x.1 * F x) x =
        χ x.1 * frameDeriv (cylinderFrame e) i.succ F x := by
    have h : frameDeriv e i (fun y => χ (x.1, y).1) x.2 = 0 := frameDeriv_fun_const e i (χ x.1) x.2
    rw [frameDeriv_fun_mul _ _ (hd hχ x) (hF.mdifferentiable (by simp) x),
      frameDeriv_cylinderFrame_succ (hd hχ x), h, zero_mul, add_zero]
  have hχ' : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.1 hχ).2
  have hF' := contMDiff_frameDeriv_cylinderFrame he hF
  have h1 : frameDeriv (cylinderFrame e) 0 (frameDeriv (cylinderFrame e) 0 fun x => χ x.1 * F x) x =
      χ x.1 * frameDeriv (cylinderFrame e) 0 (frameDeriv (cylinderFrame e) 0 F) x +
        (2 * deriv χ x.1 * frameDeriv (cylinderFrame e) 0 F x + deriv (deriv χ) x.1 * F x) := by
    rw [funext (h0 hχ hF)]
    refine (frameDeriv_fun_add _ _ ((hd hχ x).mul ((hF' 0).mdifferentiable (by simp) x))
      ((hd hχ' x).mul (hF.mdifferentiable (by simp) x))).trans
        ((congrArg₂ (· + ·) (h0 hχ (hF' 0) x) (h0 hχ' hF x)).trans ?_)
    ring
  have h2 (i : Fin 3) : frameDeriv (cylinderFrame e) i.succ (frameDeriv (cylinderFrame e) i.succ
      fun x => χ x.1 * F x) x = χ x.1 * frameDeriv (cylinderFrame e) i.succ
        (frameDeriv (cylinderFrame e) i.succ F) x := by
    rw [funext (hs hF i), hs (hF' i.succ)]
  have h3 : frameDivergence (isLocalFrameOn_cylinderFrame he) 0 x = 0 :=
    frameDivergence_cylinderFrame he 0 x
  simp only [cylinderLaplacian, Fin.sum_univ_succ (n := 3), h1, h2, h3, hs hF, zero_mul, add_zero,
    mul_add, Finset.mul_sum]
  rw [add_right_comm]
  refine congrArg (· + _) (congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_))
  ring

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Integration by parts. -/
theorem integral_mul_cylinderLaplacian (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F)
    (hFc : HasCompactSupport F) :
    ∫ x, F x * cylinderLaplacian he F x ∂frameVolume (cylinderFrame e) =
      -∫ x, ∑ i, frameDeriv (cylinderFrame e) i F x ^ 2 ∂frameVolume (cylinderFrame e) := by
  have h := (integral_sum_frameDeriv_mul_eq_neg (isLocalFrameOn_cylinderFrame he)
    (c := fun x i => frameDeriv (cylinderFrame e) i F x)
    (fun i => (contMDiff_frameDeriv_cylinderFrame he hF i).of_le (by simp)) hF hFc).2
  simp only [← sq] at h
  rw [h, neg_neg]
  rfl

/-- **The equation of Laplace has a dense image** if the potential has a gap on each slice. -/
theorem ae_eq_zero_of_forall_integral_mul_laplacian {m : ℝ × Y → ℝ}
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ m) (hm0 : ∀ x, 0 ≤ m x) {C K : ℝ}
    (hC : ∀ x, m x ≤ C) (hgap : ∀ t, ∀ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f →
      ∫ y, f y ^ 2 ∂frameVolume e ≤
        K * ∫ y, ∑ i, frameDeriv e i f y ^ 2 + m (t, y) * f y ^ 2 ∂frameVolume e)
    {z : ℝ × Y → ℝ} (hz : MemLp z 2 (frameVolume (cylinderFrame e)))
    (h : ∀ F : ℝ × Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F → HasCompactSupport F →
      ∫ x, z x * (-cylinderLaplacian he F x + m x * F x) ∂frameVolume (cylinderFrame e) = 0) :
    z =ᵐ[frameVolume (cylinderFrame e)] 0 := by
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame he)
  refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓘(ℝ, ℝ).prod (𝓡 3))
    (hz.locallyIntegrable one_le_two) fun g hg hgc => ?_
  have hg2 := hg.continuous.memLp_of_hasCompactSupport (μ := frameVolume (cylinderFrame e))
    (p := 2) hgc
  obtain ⟨θ, hθ, hθ2, hθd, hθe⟩ := exists_scalarSolution he hm hm0 hC hgap hg hg2
  -- the cut-off functions
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  have hχ' : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.1 hχ).2
  obtain ⟨C₁, hC₁⟩ := χ.hasCompactSupport.deriv.exists_bound_of_continuous hχ'.continuous
  obtain ⟨C₂, hC₂⟩ := χ.hasCompactSupport.deriv.deriv.exists_bound_of_continuous
    (hχ'.continuous_deriv (by simp))
  let c (n : ℕ) : ℝ := 1 / (n + 1)
  have hc (n : ℕ) : 0 < c n := Nat.one_div_pos_of_nat
  have hc1 (n : ℕ) : c n ≤ 1 := by
    refine div_le_one_of_le₀ ?_ ?_ <;> linarith [n.cast_nonneg (α := ℝ)]
  have hc0 : Tendsto c atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let φ (n : ℕ) (t : ℝ) : ℝ := χ (c n * t)
  have hφ (n : ℕ) : ContDiff ℝ ∞ (φ n) := hχ.comp (contDiff_const.mul contDiff_id)
  have hφ1 (n : ℕ) : deriv (φ n) = fun t => c n * deriv χ (c n * t) :=
    funext fun t => deriv_comp_mul_left _ _ _
  have hφ2 (n : ℕ) : deriv (deriv (φ n)) = fun t => c n * (c n * deriv (deriv χ) (c n * t)) := by
    rw [hφ1]
    exact funext fun t => (deriv_const_mul_field _).trans
      (congrArg (c n * ·) (deriv_comp_mul_left _ _ _))
  have h1 (n : ℕ) : ∫ x, z x * (φ n x.1 * g x - (2 * deriv (φ n) x.1 *
      frameDeriv (cylinderFrame e) 0 θ x + deriv (deriv (φ n)) x.1 * θ x))
        ∂frameVolume (cylinderFrame e) = 0 := by
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (h (fun x => φ n x.1 * θ x)
      (((hφ n).contMDiff.comp contMDiff_fst).mul hθ) ?_)
    · simp only [cylinderLaplacian_time_mul he (hφ n) hθ, ← hθe x]
      change z x * (φ n x.1 * (-cylinderLaplacian he θ x + m x * θ x) - _) = _
      ring
    · refine HasCompactSupport.intro ((isCompact_Icc (a := -(2 / c n)) (b := 2 / c n)).prod
        isCompact_univ) fun x hx => mul_eq_zero_of_left (χ.zero_of_le_dist ?_) _
      have h3 : ¬ |x.1| ≤ 2 / c n := fun h => hx ⟨abs_le.1 h, mem_univ _⟩
      rw [dist_zero_right, norm_mul, Real.norm_of_nonneg (hc n).le, ← div_le_iff₀' (hc n)]
      exact (not_le.1 h3).le
  have h2 : Tendsto (fun n => ∫ x, z x * (φ n x.1 * g x - (2 * deriv (φ n) x.1 *
      frameDeriv (cylinderFrame e) 0 θ x + deriv (deriv (φ n)) x.1 * θ x))
        ∂frameVolume (cylinderFrame e)) atTop
      (nhds (∫ x, z x * g x ∂frameVolume (cylinderFrame e))) := by
    have hd := (hθd 0).norm.const_mul (2 * C₁)
    refine tendsto_integral_of_dominated_convergence (fun x => ‖z x‖ * (‖g x‖ +
      (2 * C₁ * ‖frameDeriv (cylinderFrame e) 0 θ x‖ + C₂ * ‖θ x‖))) (fun n => ?_)
        (hz.norm.integrable_mul (hg2.norm.add (hd.add (hθ2.norm.const_mul C₂)))) (fun n => ?_) ?_
    · have h3 {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) : Continuous fun x : ℝ × Y => χ x.1 :=
        hχ.continuous.comp continuous_fst
      have h4 := (contDiff_infty_iff_deriv.1 (hφ n)).2
      exact hz.1.mul (((h3 (hφ n)).mul hg.continuous).sub (((continuous_const.mul (h3 h4)).mul
        (contMDiff_frameDeriv_cylinderFrame he hθ 0).continuous).add
          ((h3 (contDiff_infty_iff_deriv.1 h4).2).mul hθ.continuous))).aestronglyMeasurable
    · refine ae_of_all _ fun x => ?_
      have h3 : ‖φ n x.1‖ ≤ 1 := (Real.norm_of_nonneg χ.nonneg).trans_le χ.le_one
      have h4 : ‖deriv (φ n) x.1‖ ≤ C₁ := by
        rw [hφ1, norm_mul, Real.norm_of_nonneg (hc n).le]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hc1 n)).trans (hC₁ _)
      have h5 : ‖deriv (deriv (φ n)) x.1‖ ≤ C₂ := by
        rw [hφ2, norm_mul, norm_mul, Real.norm_of_nonneg (hc n).le]
        exact (mul_le_of_le_one_left (mul_nonneg (hc n).le (norm_nonneg _)) (hc1 n)).trans
          ((mul_le_of_le_one_left (norm_nonneg _) (hc1 n)).trans (hC₂ _))
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_
        ((norm_add_le _ _).trans (add_le_add ?_ ?_)))) (norm_nonneg _)
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) h3
      · rw [norm_mul, norm_mul, Real.norm_two]
        gcongr
      · rw [norm_mul]
        gcongr
    · refine ae_of_all _ fun x => ?_
      have h3 {χ : ℝ → ℝ} (hχ : Continuous χ) :
          Tendsto (fun n => χ (c n * x.1)) atTop (nhds (χ 0)) := by
        simpa [Function.comp_def] using (hχ.tendsto _).comp (hc0.mul_const x.1)
      have h4 := (((h3 hχ.continuous).mul_const (g x)).sub ((((hc0.mul
        (h3 hχ'.continuous)).const_mul 2).mul_const (frameDeriv (cylinderFrame e) 0 θ x)).add
          ((hc0.mul (hc0.mul (h3 (hχ'.continuous_deriv (by simp))))).mul_const
            (θ x)))).const_mul (z x)
      have h5 : χ 0 = 1 := χ.eventuallyEq_one.eq_of_nhds
      simp only [zero_mul, mul_zero, add_zero, sub_zero, h5, one_mul] at h4
      exact h4.congr fun n => by rw [hφ2, hφ1]
  simp only [h1] at h2
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => mul_comm _ _))
    (tendsto_nhds_unique h2 tendsto_const_nhds)

end MonopoleFloer
