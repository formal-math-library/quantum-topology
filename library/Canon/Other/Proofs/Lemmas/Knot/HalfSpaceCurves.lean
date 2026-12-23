import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace.T2
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Curves in half-spaces

Half circles with both ends on the edge of the half-plane, a circle in the interior that touches
the unit half circle, and a circle in the boundary plane of the half-space.
-/

noncomputable section

open scoped Manifold ContDiff Real
open Set

namespace Canon

/-- The half circle of centre `(0, c)` and radius `r`, traversed on `[0, 1]` from the top. -/
def halfPlaneArcVec (c r t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * Real.sin (π * t), c + r * Real.cos (π * t)]

/-- The half circle read in the half-plane. -/
def halfPlaneArc (c r t : ℝ) : EuclideanHalfSpace 2 := (𝓡∂ 2).symm (halfPlaneArcVec c r t)

/-- An arc in the half-space that is tangent to the boundary plane at both ends. -/
def flatArc (t : ℝ) : EuclideanHalfSpace 3 := (𝓡∂ 3).symm !₂[(t * (1 - t)) ^ 2, t, 0]

/-- An arc in the half-plane that leaves and enters the edge transversely and touches it in the
middle. -/
def touchingArc (t : ℝ) : EuclideanHalfSpace 2 :=
  (𝓡∂ 2).symm !₂[t * (1 - t) * (2 * t - 1) ^ 2, t]

/-- The circle of centre `(3/2, 0)` and radius `1/2`, of period one, starting at `(1, 0)`. -/
def halfPlaneLoopVec (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[3 / 2 - Real.cos (2 * π * t) / 2, Real.sin (2 * π * t) / 2]

/-- The circle read in the half-plane. -/
def halfPlaneLoop (t : ℝ) : EuclideanHalfSpace 2 := (𝓡∂ 2).symm (halfPlaneLoopVec t)

/-- The circle `(0, cos, sin)` in the boundary plane of the half-space, of period one. -/
def halfSpaceBoundaryLoop (t : ℝ) : EuclideanHalfSpace 3 :=
  (𝓡∂ 3).symm !₂[0, Real.cos (2 * π * t), Real.sin (2 * π * t)]

theorem coe_symm_euclideanHalfSpace {n : ℕ} [NeZero n] {v : EuclideanSpace ℝ (Fin n)} (h : 0 ≤ v 0) :
    ((𝓡∂ n).symm v : EuclideanHalfSpace n).1 = v :=
  (𝓡∂ n).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact h)

theorem isBoundaryPoint_euclideanHalfSpace_symm {n : ℕ} [NeZero n] {v : EuclideanSpace ℝ (Fin n)}
    (h : 0 ≤ v 0) :
    (𝓡∂ n).IsBoundaryPoint ((𝓡∂ n).symm v : EuclideanHalfSpace n) ↔ v 0 = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  show (0 : ℝ) = ((𝓡∂ n).symm v : EuclideanHalfSpace n).1 0 ↔ _
  rw [coe_symm_euclideanHalfSpace h]
  exact eq_comm

theorem mfderivWithin_euclideanHalfSpace_symm {n : ℕ} [NeZero n] {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ} (hu : UniqueDiffWithinAt ℝ s t)
    (hd : HasDerivAt γ v t) (hs : ∀ u ∈ s, 0 ≤ γ u 0) (ht : 0 ≤ γ t 0) :
    (mfderivWithin 𝓘(ℝ) (𝓡∂ n) (fun u => ((𝓡∂ n).symm (γ u) : EuclideanHalfSpace n)) s t
      (1 : ℝ) : EuclideanSpace ℝ (Fin n)) = v := by
  have hm : HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ n)
      (fun u => ((𝓡∂ n).symm (γ u) : EuclideanHalfSpace n)) s t
      (ContinuousLinearMap.toSpanSingleton ℝ v) := by
    refine ⟨((𝓡∂ n).continuous_symm.continuousAt.comp hd.continuousAt).continuousWithinAt, ?_⟩
    exact (hd.hasFDerivAt.hasFDerivWithinAt.mono inter_subset_left).congr
      (fun u hu => coe_symm_euclideanHalfSpace (hs u hu.1)) (coe_symm_euclideanHalfSpace ht)
  rw [hm.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)]
  exact one_smul ℝ v

theorem hasDerivAt_toLp_two {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun u => (!₂[f u, g u] : EuclideanSpace ℝ (Fin 2))) !₂[f', g'] t := by
  have h : HasDerivAt (fun u => ![f u, g u]) ![f', g'] t :=
    hasDerivAt_pi.2 fun i => by fin_cases i <;> simpa
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t h

theorem halfPlaneArcVec_nonneg (c : ℝ) {r : ℝ} (hr : 0 ≤ r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ halfPlaneArcVec c r t 0 := by
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := π * t) (mul_nonneg Real.pi_nonneg ht.1)
    (mul_le_of_le_one_right Real.pi_nonneg ht.2)
  simpa [halfPlaneArcVec] using mul_nonneg hr this

theorem coe_halfPlaneArc (c : ℝ) {r : ℝ} (hr : 0 ≤ r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (halfPlaneArc c r t).1 = halfPlaneArcVec c r t :=
  coe_symm_euclideanHalfSpace (halfPlaneArcVec_nonneg c hr ht)

theorem halfPlaneArc_smoothOn (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (halfPlaneArc c r) (Icc 0 1) := by
  have hv : ContDiff ℝ ∞ (halfPlaneArcVec c r) := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [halfPlaneArcVec] <;> fun_prop
  exact (ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2)).comp hv.contMDiff.contMDiffOn
    fun t ht => by
      rw [mem_preimage, range_modelWithCornersEuclideanHalfSpace]
      exact halfPlaneArcVec_nonneg c hr ht

theorem halfPlaneArc_velocity_ne_zero (c : ℝ) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (halfPlaneArc c r) (Icc 0 1) t (1 : ℝ) ≠ 0 := by
  have ha : HasDerivAt (fun u => π * u) π t := by simpa using (hasDerivAt_id t).const_mul π
  intro h0
  have hv : (!₂[r * (Real.cos (π * t) * π), r * (-Real.sin (π * t) * π)] :
      EuclideanSpace ℝ (Fin 2)) = 0 :=
    (mfderivWithin_euclideanHalfSpace_symm (uniqueDiffOn_Icc zero_lt_one t ht)
    (hasDerivAt_toLp_two (ha.sin.const_mul r) ((ha.cos.const_mul r).const_add c))
    (fun u hu => halfPlaneArcVec_nonneg c hr.le hu) (halfPlaneArcVec_nonneg c hr.le ht)).symm.trans
    h0
  have h1 : r * (Real.cos (π * t) * π) = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hv
  have h2 : r * (-Real.sin (π * t) * π) = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hv
  simp [hr.ne', Real.pi_ne_zero] at h1 h2
  simpa [h1, h2] using Real.sin_sq_add_cos_sq (π * t)

theorem isBoundaryPoint_halfPlaneArc (c : ℝ) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (𝓡∂ 2).IsBoundaryPoint (halfPlaneArc c r t) ↔ t = 0 ∨ t = 1 := by
  rw [halfPlaneArc, isBoundaryPoint_euclideanHalfSpace_symm (halfPlaneArcVec_nonneg c hr.le ht)]
  simp only [halfPlaneArcVec]
  refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> simp⟩
  by_contra hne
  push Not at hne
  have := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos
    (lt_of_le_of_ne ht.1 (Ne.symm hne.1)))
    (mul_lt_of_lt_one_right Real.pi_pos (lt_of_le_of_ne ht.2 hne.2))
  simp [hr.ne'] at h
  linarith

/-- The first coordinate of the velocity of a half circle at its ends is `± π r`. -/
theorem halfPlaneArc_velocity_end (c : ℝ) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) :
    (show EuclideanSpace ℝ (Fin 2) from
      mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (halfPlaneArc c r) (Icc 0 1) t (1 : ℝ)) 0 ≠ 0 := by
  have hI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  have ha : HasDerivAt (fun u => π * u) π t := by simpa using (hasDerivAt_id t).const_mul π
  have hv : (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (halfPlaneArc c r) (Icc 0 1) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) =
      !₂[r * (Real.cos (π * t) * π), r * (-Real.sin (π * t) * π)] :=
    mfderivWithin_euclideanHalfSpace_symm (uniqueDiffOn_Icc zero_lt_one t hI)
      (hasDerivAt_toLp_two (ha.sin.const_mul r) ((ha.cos.const_mul r).const_add c))
      (fun u hu => halfPlaneArcVec_nonneg c hr.le hu) (halfPlaneArcVec_nonneg c hr.le hI)
  rw [hv]
  rcases ht with rfl | rfl <;> simp [hr.ne', Real.pi_ne_zero]

theorem halfPlaneArc_injOn (c : ℝ) {r : ℝ} (hr : 0 < r) :
    InjOn (halfPlaneArc c r) (Icc 0 1) := fun s hs t ht h => by
  have h' := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) h
  simp only [coe_halfPlaneArc c hr.le hs, coe_halfPlaneArc c hr.le ht] at h'
  simp [halfPlaneArcVec, hr.ne'] at h'
  exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos
    ⟨mul_nonneg Real.pi_nonneg hs.1, mul_le_of_le_one_right Real.pi_nonneg hs.2⟩
    ⟨mul_nonneg Real.pi_nonneg ht.1, mul_le_of_le_one_right Real.pi_nonneg ht.2⟩ h')

/-- The unit half circles centred at heights `0` and `1` cross. -/
theorem halfPlaneArc_cross :
    halfPlaneArc 0 1 (1 / 3) = halfPlaneArc 1 1 (2 / 3) := by
  have e : π * (2 / 3) = π - π / 3 := by ring
  refine congrArg (𝓡∂ 2).symm ?_
  ext i
  fin_cases i
  · simp only [halfPlaneArcVec, e, Real.sin_pi_sub]
    simp [div_eq_mul_inv]
  · simp only [halfPlaneArcVec, e, Real.cos_pi_sub]
    rw [show π * (1 / 3) = π / 3 by ring, Real.cos_pi_div_three]
    simp
    norm_num

theorem flatArc_mfderivWithin {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ) (𝓡∂ 3) flatArc (Icc 0 1) t (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      !₂[2 * (t * (1 - t)) * (1 - 2 * t), 1, 0] := by
  have hx : HasDerivAt (fun u : ℝ => (u * (1 - u)) ^ 2) (2 * (t * (1 - t)) * (1 - 2 * t)) t := by
    have := ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)).pow 2
    refine this.congr_deriv ?_
    simp only [Pi.mul_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    ring
  have h : HasDerivAt (fun u => ![(u * (1 - u)) ^ 2, u, 0])
      ![2 * (t * (1 - t)) * (1 - 2 * t), 1, 0] t :=
    hasDerivAt_pi.2 fun i => by
      fin_cases i
      · simpa using hx
      · simpa using hasDerivAt_id' t
      · simpa using hasDerivAt_const t (0 : ℝ)
  exact mfderivWithin_euclideanHalfSpace_symm (uniqueDiffOn_Icc zero_lt_one t ht)
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt t h) (fun u _ => by simpa using sq_nonneg (u * (1 - u)))
    (by simpa using sq_nonneg (t * (1 - t)))

theorem touchingArc_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ (!₂[t * (1 - t) * (2 * t - 1) ^ 2, t] : EuclideanSpace ℝ (Fin 2)) 0 := by
  simpa using mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg (2 * t - 1))

theorem touchingArc_middle_boundary : (𝓡∂ 2).IsBoundaryPoint (touchingArc (1 / 2)) :=
  (isBoundaryPoint_euclideanHalfSpace_symm (touchingArc_nonneg (by norm_num))).2 (by simp)

theorem halfPlaneLoopVec_pos (t : ℝ) : 0 < halfPlaneLoopVec t 0 := by
  have := Real.cos_le_one (2 * π * t)
  simp [halfPlaneLoopVec]
  linarith

theorem halfPlaneLoop_smooth : ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ halfPlaneLoop := by
  have hv : ContDiff ℝ ∞ halfPlaneLoopVec := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [halfPlaneLoopVec] <;> fun_prop
  exact ContMDiffOn.comp_contMDiff (ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2)) hv.contMDiff
    fun t => by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact (halfPlaneLoopVec_pos t).le

theorem halfPlaneLoop_periodic : Function.Periodic halfPlaneLoop 1 := fun t => by
  simp [halfPlaneLoop, halfPlaneLoopVec, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem halfPlaneLoop_velocity_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ) (𝓡∂ 2) halfPlaneLoop t (1 : ℝ) ≠ 0 := by
  have ha : HasDerivAt (fun u => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  rw [← mfderivWithin_univ]
  intro h0
  have hv : (!₂[-(-Real.sin (2 * π * t) * (2 * π) / 2), Real.cos (2 * π * t) * (2 * π) / 2] :
      EuclideanSpace ℝ (Fin 2)) = 0 :=
    (mfderivWithin_euclideanHalfSpace_symm uniqueDiffWithinAt_univ
    (hasDerivAt_toLp_two ((ha.cos.div_const 2).const_sub (3 / 2)) (ha.sin.div_const 2))
    (fun u _ => (halfPlaneLoopVec_pos u).le) (halfPlaneLoopVec_pos t).le).symm.trans h0
  have h1 : -(-Real.sin (2 * π * t) * (2 * π) / 2) = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hv
  have h2 : Real.cos (2 * π * t) * (2 * π) / 2 = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hv
  simp [Real.pi_ne_zero] at h1 h2
  simpa [h1, h2] using Real.sin_sq_add_cos_sq (2 * π * t)

theorem halfPlaneLoop_interior (t : ℝ) : (𝓡∂ 2).IsInteriorPoint (halfPlaneLoop t) := by
  rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint, halfPlaneLoop,
    isBoundaryPoint_euclideanHalfSpace_symm (halfPlaneLoopVec_pos t).le]
  exact (halfPlaneLoopVec_pos t).ne'

theorem halfPlaneLoop_eq_iff {s t : ℝ} (h : halfPlaneLoop s = halfPlaneLoop t) :
    ∃ k : ℤ, t = s + k := by
  have h' := congrArg (fun x : EuclideanHalfSpace 2 => x.1) h
  simp only [halfPlaneLoop, coe_symm_euclideanHalfSpace (halfPlaneLoopVec_pos _).le] at h'
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h'
  have hs := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h'
  simp [halfPlaneLoopVec] at hc hs
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hs :
    ((2 * π * s : ℝ) : Real.Angle) = ((2 * π * t : ℝ) : Real.Angle))
  refine ⟨-k, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_⟩
  push_cast
  linear_combination -hk

theorem halfSpaceBoundaryLoop_smooth : ContMDiff 𝓘(ℝ) (𝓡∂ 3) ∞ halfSpaceBoundaryLoop := by
  have hv : ContDiff ℝ ∞ fun t : ℝ =>
      (!₂[0, Real.cos (2 * π * t), Real.sin (2 * π * t)] : EuclideanSpace ℝ (Fin 3)) :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
  exact ContMDiffOn.comp_contMDiff (ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 3)) hv.contMDiff
    fun t => by
      rw [range_modelWithCornersEuclideanHalfSpace]
      simp

theorem halfSpaceBoundaryLoop_periodic : Function.Periodic halfSpaceBoundaryLoop 1 := fun t => by
  simp [halfSpaceBoundaryLoop, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem halfSpaceBoundaryLoop_velocity_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ) (𝓡∂ 3) halfSpaceBoundaryLoop t (1 : ℝ) ≠ 0 := by
  have ha : HasDerivAt (fun u => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have hd : HasDerivAt (fun u : ℝ =>
      (!₂[0, Real.cos (2 * π * u), Real.sin (2 * π * u)] : EuclideanSpace ℝ (Fin 3)))
      !₂[0, -Real.sin (2 * π * t) * (2 * π), Real.cos (2 * π * t) * (2 * π)] t := by
    have h : HasDerivAt (fun u => ![0, Real.cos (2 * π * u), Real.sin (2 * π * u)])
        ![0, -Real.sin (2 * π * t) * (2 * π), Real.cos (2 * π * t) * (2 * π)] t :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        · simpa using hasDerivAt_const t (0 : ℝ)
        · simpa using ha.cos
        · simpa using ha.sin
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp_hasDerivAt t h
  rw [← mfderivWithin_univ]
  intro h0
  have hv : (!₂[0, -Real.sin (2 * π * t) * (2 * π), Real.cos (2 * π * t) * (2 * π)] :
      EuclideanSpace ℝ (Fin 3)) = 0 :=
    (mfderivWithin_euclideanHalfSpace_symm uniqueDiffWithinAt_univ hd (fun u _ => by simp)
      (by simp)).symm.trans h0
  have h1 : -Real.sin (2 * π * t) * (2 * π) = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hv
  have h2 : Real.cos (2 * π * t) * (2 * π) = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hv
  simp [Real.pi_ne_zero] at h1 h2
  simpa [h1, h2] using Real.sin_sq_add_cos_sq (2 * π * t)

theorem halfSpaceBoundaryLoop_boundary (t : ℝ) :
    (𝓡∂ 3).IsBoundaryPoint (halfSpaceBoundaryLoop t) :=
  (isBoundaryPoint_euclideanHalfSpace_symm (by simp)).2 (by simp)

theorem halfSpaceBoundaryLoop_eq_iff {s t : ℝ}
    (h : halfSpaceBoundaryLoop s = halfSpaceBoundaryLoop t) : ∃ k : ℤ, t = s + k := by
  have h' := congrArg (fun x : EuclideanHalfSpace 3 => x.1) h
  simp only [halfSpaceBoundaryLoop] at h'
  rw [coe_symm_euclideanHalfSpace (by simp), coe_symm_euclideanHalfSpace (by simp)] at h'
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
  have hs := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'
  simp at hc hs
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hs :
    ((2 * π * s : ℝ) : Real.Angle) = ((2 * π * t : ℝ) : Real.Angle))
  refine ⟨-k, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_⟩
  push_cast
  linear_combination -hk

/-- The circle meets the unit half circle. -/
theorem halfPlaneLoop_meets : halfPlaneLoop 0 = halfPlaneArc 0 1 (1 / 2) := by
  refine congrArg (𝓡∂ 2).symm ?_
  ext i
  have e : π * (1 / 2) = π / 2 := by ring
  fin_cases i
  · simp only [halfPlaneLoopVec, halfPlaneArcVec, e, Real.sin_pi_div_two]
    simp
    norm_num
  · simp only [halfPlaneLoopVec, halfPlaneArcVec, e, Real.cos_pi_div_two]
    simp

end Canon

end
