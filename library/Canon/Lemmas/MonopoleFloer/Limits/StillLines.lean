/-
Lines of monopole fields without energy.
-/
import Canon.Lemmas.MonopoleFloer.Limits.FormGrowth
import Canon.Lemmas.MonopoleFloer.Limits.RestPoints
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Kernel
import Canon.Lemmas.SeibergWitten.Conjugate.Pointwise

/-!
# Lines without energy

A line in Coulomb gauge along which the gradient is zero moves in the direction of the gauge orbit
only.  As it grows at most linearly, it is constant.

## Main result

* `MonopoleFloer.IsFiniteLine.pairField_eq_zero`: the line consists of zeros of the vector field.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction spinorSMul contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- A function which grows at most linearly, and whose derivative grows exponentially at one end. -/
private theorem mul_eq_zero_of_abs_le {y r : ℝ → ℝ} {l C : ℝ} (hy : ∀ t, HasDerivAt y (r t) t)
    (hr : ∀ t, HasDerivAt r (l * r t) t) (hC : ∀ t, |y t| ≤ C * (1 + |t|)) (t : ℝ) :
    l * r t = 0 := by
  rcases eq_or_ne l 0 with rfl | hl
  · exact zero_mul _
  have h1 (t) : r t * Real.exp (-(l * t)) = r 0 := by
    have h (t : ℝ) : HasDerivAt (fun t => r t * Real.exp (-(l * t))) 0 t :=
      ((hr t).mul ((hasDerivAt_id t).const_mul l).neg.exp).congr_deriv (by simp; ring)
    have h2 := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
      (fun t => (h t).deriv) t 0
    simpa using h2
  have h2 (t) : l * y t - r t = l * y 0 - r 0 := by
    have h (t : ℝ) : HasDerivAt (fun t => l * y t - r t) 0 t :=
      (((hy t).const_mul l).sub (hr t)).congr_deriv (sub_self _)
    exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0
  set D := l * y 0 - r 0
  have h3 (s : ℝ) (hs : 0 ≤ s) : |r 0| ≤ (|l| * C + |D|) * (s ^ 0 * Real.exp (-s)) +
      C * (s ^ 1 * Real.exp (-s)) := by
    have h4 := h1 (s / l)
    have h5 := hC (s / l)
    have h6 := h2 (s / l)
    rw [mul_div_cancel₀ _ hl] at h4
    rw [← h4, abs_mul, Real.abs_exp, show r (s / l) = l * y (s / l) - D by linarith]
    have h7 : |l * y (s / l) - D| ≤ |l| * (C * (1 + |s / l|)) + |D| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      gcongr
    have h8 : |l| * (C * (1 + |s / l|)) = |l| * C + C * s := by
      rw [abs_div, abs_of_nonneg hs]
      field_simp [abs_ne_zero.2 hl]
    rw [h8] at h7
    refine (mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le).trans_eq ?_
    ring
  have h4 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul (|l| * C + |D|)).add
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul C)
  rw [mul_zero, mul_zero, add_zero] at h4
  have h5 : r 0 = 0 := abs_nonpos_iff.1 (ge_of_tendsto h4 ((eventually_ge_atTop 0).mono h3))
  rw [(mul_eq_zero.1 ((h1 t).trans h5)).resolve_right (Real.exp_pos _).ne', mul_zero]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {q : Field Y → Field Y}
include hu hu0

/-- **Lines without energy** are constant: they consist of zeros of the vector field. -/
theorem IsFiniteLine.pairField_eq_zero {A : ℝ} {w : ℝ → FrameFields e.isFrame SpinorPair}
    (hw : IsFiniteLine u (fun _ => q) A univ w)
    (h0 : ∀ t, gradient e.isFrame u q (extendedSection.symm ⇑(w t)).2 = 0) (t : ℝ) :
    pairField e.isFrame u q (extendedSection.symm ⇑(w t)) = 0 := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  have hj := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨ι, b, f₀, lam, hb, hlam, -⟩ :=
    FarTopology.InstantonClosed.Cylinder.exists_eigenBasis hT.toRegularOperator
  obtain ⟨hξ, hz⟩ := hw.isSmoothFamily_symm
  set ξ : ℝ → Y → ℝ := fun t => (extendedSection.symm ⇑(w t)).1
  set z : ℝ → Field Y := fun t => (extendedSection.symm ⇑(w t)).2
  let α (t : ℝ) : Y → ℝ := orbitAdjoint e.isFrame u 0 (z t)
  let O (t : ℝ) : Field Y := orbitDirection e.isFrame u 0 (ξ t)
  have hc : IsSmoothFamily fun _ : ℝ => (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hα := isSmoothFamily_orbitAdjoint hn hc hz
  have hO := isSmoothFamily_orbitDirection hn hc hξ
  have hz' (t : ℝ) : timeDeriv 1 z t = -orbitDirection e.isFrame u (z t) (ξ t) := by
    have h1 := fun y => (hw.hasDerivAt_triple (mem_univ t) y).2
    have h2 : (pairField e.isFrame u q (extendedSection.symm ⇑(w t))).2 =
        orbitDirection e.isFrame u (z t) (ξ t) := by
      rw [pairField, h0, zero_add]
    rw [h2] at h1
    rw [timeDeriv_one]
    exact Prod.ext (funext fun y => (h1 y).1.deriv) (funext fun y => (h1 y).2.deriv)
  have h1 (t : ℝ) (y : Y) : HasDerivAt (fun s => ξ s y) (-α t y) t := by
    refine (hw.hasDerivAt_triple (mem_univ t) y).1.congr_deriv ?_
    simp [pairField, hw.integral_eq_zero t (mem_univ t), α, z]
  have hs : FarTopology.InstantonClosed.IsSmoothFamily fun t =>
      extendedSection (ξ t, (z t).1, (0 : Y → ℍ[ℝ])) :=
    isSmoothFamily_extendedSection_iff.2 ⟨hξ, hz.1, contMDiff_const⟩
  have hr : FarTopology.InstantonClosed.IsSmoothFamily fun t => extendedSection (α t, O t) :=
    isSmoothFamily_extendedSection_iff.2 ⟨hα, hO⟩
  let s (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_slice hs t)
  let r (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_slice hr t)
  have h2 (t : ℝ) (y : Y) : HasDerivAt (fun t => s t y) ((-r t) y) t := by
    refine ((extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair).hasFDerivAt.comp_hasDerivAt t
      ((h1 t y).prodMk ((hasDerivAt_timeDeriv hz t y).1.prodMk
        (hasDerivAt_const t 0)))).congr_deriv ?_
    rw [hz']
    show _ = -extendedValue (α t y, (O t).1 y, (O t).2 y)
    rw [← map_neg]
    refine congrArg extendedValue (Prod.ext rfl (Prod.ext rfl ?_))
    simp [O, orbitDirection, spinorSMul]
  have h3 (t : ℝ) (y : Y) : HasDerivAt (fun t => r t y) (freeOperator hn (r t) y) t := by
    refine ((extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_orbitAdjoint hc hz t y).prodMk ((hasDerivAt_timeDeriv hO t y).1.prodMk
        (hasDerivAt_timeDeriv hO t y).2))).congr_deriv ?_
    have h4 : pairHessian e.isFrame u (fun _ => 0) 0 (α t, O t) =
        (orbitAdjoint e.isFrame u 0 (O t), orbitDirection e.isFrame u 0 (α t)) := by
      refine Prod.ext rfl ?_
      have ht : IsTame e.isFrame u 0 := isTame_zero_of_frame hu hu0
      have h5 := fieldDerivative_gradient_orbitDirection (contMDiff_slice hξ t) hu hu0 ht
        (x := 0) ⟨contMDiff_const, contMDiff_const⟩
      rw [show (gradient e.isFrame u 0 0).2 = 0 from
        gradient_reducible_snd hu hu0 ht contMDiff_const] at h5
      show fieldDerivative (gradient e.isFrame u 0) ![O t] 0 + _ = _
      rw [h5]
      refine Prod.ext (zero_add _) (funext fun y => ?_)
      simp [spinorSMul]
    have h5 : timeDeriv 1 (fun _ : ℝ => (0 : Field Y)) t = 0 := by
      rw [timeDeriv_one]
      exact Prod.ext (funext fun y => deriv_const t _) (funext fun y => deriv_const t _)
    have hneg (f : Y → ℝ) (k : Fin 3) (y : Y) :
        frameDeriv e.toFun k (fun y => -f y) y = -frameDeriv e.toFun k f y :=
      SeibergWitten.frameDeriv_neg k f y
    have h6 : timeDeriv 1 O t = -orbitDirection e.isFrame u 0 (α t) := by
      rw [timeDeriv_orbitDirection hc hξ, h5, funext fun y => (h1 t y).deriv]
      refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
      · simp [orbitDirection, hneg]
      · simp [orbitDirection, spinorSMul]
    rw [hz', coe_freeOperator hn (v := r t) rfl, h4, h5, h6, ← map_neg, extendedSection_eq]
    refine congrArg extendedValue (Prod.ext ?_ rfl)
    simp [orbitAdjoint, spinorSMul, O, orbitDirection, hneg, ← neg_add, Finset.sum_neg_distrib,
      -neg_add_rev]
  have hcoe (x : FrameFields e.isFrame SpinorPair) (k : ι) : ⟪b k, hT.embed 0 x⟫ = ⟪f₀ k, x⟫ := by
    rw [← hb]
    exact Completion.inner_coe _ _
  have h4 (k : ι) : lam k * ⟪f₀ k, r t⟫ = 0 := by
    have h5 {p : ℝ → FrameFields e.isFrame SpinorPair}
        (hp : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(p t))
        {v : FrameFields e.isFrame SpinorPair} {t : ℝ}
        (hv : ∀ y, HasDerivAt (fun s => p s y) (v y) t) :
        HasDerivAt (fun t => ⟪f₀ k, p t⟫) ⟪f₀ k, v⟫ t := by
      simpa only [hcoe, inner_zero_left, add_zero] using
        (hasDerivAt_const t (b k)).inner ℝ (hj.hasDerivAt_embed hp hv 0)
    refine mul_eq_zero_of_abs_le (y := fun t => -⟪f₀ k, s t⟫) (C := ‖f₀ k‖ * (‖w 0‖ + |A|))
      (fun t => (h5 hs (h2 t)).neg.congr_deriv (by simp)) (fun t => (h5 hr (h3 t)).congr_deriv ?_)
        (fun t => ?_) t
    · rw [← hT.isSymmetric, hlam, real_inner_smul_left]
    · have h6 : ‖s t‖ ≤ ‖w t‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [norm_sq_extendedSection (x := (ξ t, (z t).1, 0)) rfl,
          norm_sq_extendedSection (extendedSection.apply_symm_apply ⇑(w t)).symm]
        have h7 : Continuous fun y => ∑ k, (z t).1 y k ^ 2 := continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp (isSmoothField_slice hz t).1.continuous).pow 2
        have h8 := (contMDiff_slice hξ t).continuous.pow 2
        have h9 := (isSmoothField_slice hz t).2.continuous.norm.pow 2
        refine integral_mono (integrable_frameVolume e.isFrame
          (h8.add ((continuous_const.norm.pow 2).add (h7.const_mul _))))
            (integrable_frameVolume e.isFrame (h8.add (h9.add (h7.const_mul _)))) fun y => ?_
        simp only [Pi.zero_apply, norm_zero]
        gcongr
        exact norm_nonneg _
      have h7 := hw.norm_le_add 0 t (mem_univ _) (mem_univ _)
      rw [sub_zero] at h7
      rw [abs_neg]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (h6.trans (h7.trans ?_)) (norm_nonneg _)
      nlinarith [norm_nonneg (w 0), abs_nonneg t, le_abs_self A]
  have h5 : freeOperator hn (r t) = 0 := by
    have h6 : hT.embed 0 (freeOperator hn (r t)) = 0 := by
      refine b.repr.injective (lp.ext (funext fun k => ?_))
      rw [b.repr_apply_apply, hcoe, ← hT.isSymmetric, hlam, real_inner_smul_left, h4, map_zero]
      rfl
    exact hT.embed_injective 0 (h6.trans (map_zero _).symm)
  obtain ⟨⟨c, hc'⟩, h6⟩ := exists_eq_const_of_freeOperator_eq_zero hu hu0 hn h5
  have hr0 : extendedSection.symm ⇑(r t) = (α t, O t) := extendedSection.symm_apply_apply _
  rw [hr0] at hc' h6
  have h0' : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have h8 : α t = 0 := eq_zero_of_integral_eq_zero e ⟨c, hc'⟩
    (integral_orbitAdjoint_zero hu hu0 (isSmoothField_slice hz t))
  have h9 : ξ t = 0 := by
    refine eq_zero_of_integral_eq_zero e (exists_eq_const e.isFrame (contMDiff_slice hξ t)
      (congrArg Prod.fst (eq_zero_of_fieldInner_self e.isFrame (isSmoothField_slice hO t) ?_))) ?_
    · refine (fieldInner_orbitDirection (he := e.isFrame) hn h0' (isSmoothField_slice hO t)
        (contMDiff_slice hξ t)).trans ?_
      rw [h6]
      simp
    · exact hw.integral_eq_zero t (mem_univ t)
  refine Prod.ext (funext fun y => ?_) ?_
  · show α t y + ∫ z, ξ t z ∂frameVolume e.toFun = 0
    rw [h8, h9]
    simp
  · show gradient e.isFrame u q (z t) + orbitDirection e.isFrame u (z t) (ξ t) = 0
    rw [h0, h9, orbitDirection_zero, zero_add]

end MonopoleFloer
