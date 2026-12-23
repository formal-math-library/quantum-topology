/-
The adjoint of the system of a model along a straight knot, as a system of the same kind.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Commute

/-!
# The adjoint system

The negative of the formal adjoint `-∂_y + ∑ aⱼ ∂ⱼ + B` is the system of the symbols `-aⱼ` and the
term `-B`.  In the unknown `σᵀ v / R` its angular operator is that of the system with the opposite
sign, so a homogeneous solution of degree `d` of it gives one of degree `-2 - d` of the system, and
the range `[-3/2, -1/2]` of degrees is symmetric about `-1`.

## Main definitions

* `KapustinWitten.KnotEstimate.System.adjointSystem`: the adjoint system.

## Main results

* `KapustinWitten.KnotEstimate.System.exists_opThree_eq_zero`: homogeneous solutions.
* `KapustinWitten.KnotEstimate.System.opAdj_eq_neg`: it is the negative of the formal adjoint.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Euler's identity** on the half space. -/
theorem fderiv_self_of_homogeneous {d : ℝ} {w : (Fin 3 → ℝ) → F}
    (hw : ∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, w (c • x) = c ^ d • w x) {x : Fin 3 → ℝ}
    (hx : x ∈ upperThree) (hd : DifferentiableAt ℝ w x) : fderiv ℝ w x x = d • w x := by
  have h1 : HasDerivAt (fun c : ℝ => w (c • x)) (fderiv ℝ w x x) 1 := by
    refine (hd.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) ?_ (one_smul ℝ x).symm)
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h2 : HasDerivAt (fun c : ℝ => c ^ d • w x) (d • w x) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).rpow_const (p := d) (Or.inl one_ne_zero)).smul_const (w x)
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [eventually_gt_nhds one_pos] with c hc
  exact hw c hc x hx

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- A homogeneous solution of degree `d` of the adjoint system that vanishes at the edge gives one
of degree `-2 - d` of the system with the same zeros. -/
theorem exists_opThree_eq_zero {d : ℝ} {u : (Fin 3 → ℝ) → F} (hu : ContDiffOn ℝ ∞ u upperThree)
    (hhom : ∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, u (c • x) = c ^ d • u x)
    (heq : ∀ x ∈ upperThree, S.opThreeAdj u x = 0)
    (hedge : ∃ δ > 0, ∃ C, ∀ x ∈ upperThree, x 0 ^ 2 + x 1 ^ 2 = 1 → x 2 < δ →
      ‖u x‖ ≤ C * Real.sqrt (x 2)) :
    ∃ w : (Fin 3 → ℝ) → F, ContDiffOn ℝ ∞ w upperThree ∧
      (∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, w (c • x) = c ^ (-2 - d) • w x) ∧
      (∀ x ∈ upperThree, S.opThree w x = 0) ∧
      (∃ δ > 0, ∃ C, ∀ x ∈ upperThree, x 0 ^ 2 + x 1 ^ 2 = 1 → x 2 < δ →
        ‖w x‖ ≤ C * Real.sqrt (x 2)) ∧
      ∀ x ∈ upperThree, w x = 0 → u x = 0 := by
  set k : ℝ := -2 - 2 * d with hk
  set w : (Fin 3 → ℝ) → F := fun y => (radius y)⁻¹ • S.radialAdj y (u y) with hw
  set w' : (Fin 3 → ℝ) → F := fun y => radius y ^ k • w y with hw'
  have hR : ContDiffOn ℝ ∞ radius upperThree :=
    (ContDiff.sum fun b _ => (contDiff_apply ℝ ℝ b).pow 2).contDiffOn.sqrt fun y hy => by
      rw [← radius_sq]
      exact pow_ne_zero 2 (radius_pos hy).ne'
  have hwc : ContDiffOn ℝ ∞ w upperThree :=
    (hR.inv fun y hy => (radius_pos hy).ne').smul
      ((ContDiff.sum fun b _ => (contDiff_apply ℝ ℝ b).smul contDiff_const).contDiffOn.clm_apply hu)
  have hw'c : ContDiffOn ℝ ∞ w' upperThree :=
    (hR.rpow_const_of_ne fun y hy => (radius_pos hy).ne').smul hwc
  have hwhom : ∀ c : ℝ, 0 < c → ∀ y ∈ upperThree, w (c • y) = c ^ d • w y := fun c hc y hy => by
    simp only [hw, radius_smul hc.le, S.radialAdj_smul, hhom c hc y hy, smul_apply, map_smul,
      smul_smul]
    congr 1
    field_simp
  have hw'hom : ∀ c : ℝ, 0 < c → ∀ y ∈ upperThree, w' (c • y) = c ^ (-2 - d) • w' y :=
    fun c hc y hy => by
      simp only [hw', radius_smul hc.le, hwhom c hc y hy, smul_smul]
      rw [Real.mul_rpow hc.le (radius_pos hy).le, show -2 - d = k + d by rw [hk]; ring,
        Real.rpow_add hc]
      congr 1
      ring
  have hnorm : ∀ y ∈ upperThree, ‖w' y‖ = radius y ^ k * ‖u y‖ := fun y hy => by
    simp only [hw', hw, norm_smul, norm_radialAdj, norm_inv,
      Real.norm_of_nonneg (radius_pos hy).le,
      Real.norm_of_nonneg (Real.rpow_nonneg (radius_pos hy).le _)]
    field_simp [(radius_pos hy).ne']
  refine ⟨w', hw'c, hw'hom, fun y hy => ?_, ?_, fun y hy h => ?_⟩
  · have hyn := isOpen_upperThree.mem_nhds hy
    have hψ : HasFDerivAt (fun z => radius z ^ k) ((k * radius y ^ (k - 1) / radius y) •
        ∑ b, y b • ContinuousLinearMap.proj (R := ℝ) b) y := by
      refine ((hasFDerivAt_radius hy).rpow_const (p := k)
        (Or.inl (radius_pos hy).ne')).congr_fderiv ?_
      simp only [Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun b _ => congrArg (· • _) (by ring)
    have hTw := S.radius_smul_opThreeAdj hy ((hu.contDiffAt hyn).differentiableAt (by simp))
    rw [heq y hy, smul_zero, euler, fderiv_self_of_homogeneous hwhom hy
      ((hwc.contDiffAt hyn).differentiableAt (by simp))] at hTw
    refine norm_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left (radius_pos hy).ne')
    rw [S.radius_mul_norm_opThree, norm_eq_zero,
      fderiv_self_of_homogeneous hw'hom hy ((hw'c.contDiffAt hyn).differentiableAt (by simp)),
      show S.angular w' y = radius y ^ k • S.angular w y from
        S.angular_smul ((hwc.contDiffAt hyn).differentiableAt (by simp)) hψ,
      show S.angular w y = (d + 1) • w y by linear_combination (norm := module) -hTw]
    simp only [hw', smul_smul]
    module
  · obtain ⟨δ, hδ, C, hC⟩ := hedge
    refine ⟨min δ 1, lt_min hδ one_pos, 2 ^ |k| * |C|, fun y hy h1 h2 => ?_⟩
    have hy0 : 0 < y 2 := hy
    have hR2 := radius_sq y
    simp only [Fin.sum_univ_three] at hR2
    have h2' : y 2 < 1 := h2.trans_le (min_le_right _ _)
    have hR1 : 1 ≤ radius y := by nlinarith [radius_pos hy]
    rw [hnorm y hy, mul_assoc]
    refine mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hR1 (le_abs_self k)).trans
      (Real.rpow_le_rpow (radius_pos hy).le (by nlinarith) (abs_nonneg k)))
      ((hC y hy h1 (h2.trans_le (min_le_left _ _))).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)))
      (norm_nonneg _) (by positivity)
  · have h' := hnorm y hy
    rw [h, norm_zero, zero_eq_mul, norm_eq_zero] at h'
    exact h'.resolve_left (Real.rpow_pos_of_pos (radius_pos hy) k).ne'

/-- The adjoint system has no homogeneous solutions of degree in `[-3/2, -1/2]` that vanish at
the edge. -/
theorem adjoint_noKernel {d : ℝ} (hd : d ∈ Icc (-3 / 2 : ℝ) (-1 / 2)) {u : (Fin 3 → ℝ) → F}
    (hu : ContDiffOn ℝ ∞ u upperThree)
    (hhom : ∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, u (c • x) = c ^ d • u x)
    (heq : ∀ x ∈ upperThree, S.opThreeAdj u x = 0)
    (hedge : ∃ δ > 0, ∃ C, ∀ x ∈ upperThree, x 0 ^ 2 + x 1 ^ 2 = 1 → x 2 < δ →
      ‖u x‖ ≤ C * Real.sqrt (x 2)) {x : Fin 3 → ℝ} (hx : x ∈ upperThree) : u x = 0 := by
  obtain ⟨w, hw, hwhom, hweq, hwedge, h0⟩ := S.exists_opThree_eq_zero hu hhom heq hedge
  refine h0 x hx (S.noKernel (-2 - d) ⟨by linarith [hd.2], by linarith [hd.1]⟩ w hw hwhom
    (fun y hy => ?_) hwedge x hx)
  simpa [opThree, spatial, Fin.sum_univ_three, add_comm, add_left_comm, add_assoc] using hweq y hy

/-- The adjoint system `∂_y - ∑ aⱼ ∂ⱼ - B`. -/
def adjointSystem : System F where
  symbol j := -S.symbol j
  zero x := -S.zero x
  skew j p q := by simp [S.skew]
  clifford i j p := by simpa using S.clifford i j p
  contDiffOn_zero := S.contDiffOn_zero.neg
  zero_smul c hc x hx := by simp [S.zero_smul c hc x hx]
  symm x hx p q := by simp [S.symm x hx]
  anticomm x hx p := by simp [S.anticomm x hx]
  radial x hx p q := by
    have h := S.radial x hx p q
    have h' := S.symm x hx p q
    simp only [neg_apply, map_neg, smul_neg, neg_neg, inner_sub_left, inner_sub_right,
      inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right] at h ⊢
    linear_combination h - 2 * x 2 * h'
  bound := by simpa using S.bound
  edge x₀ h0 hr := by
    obtain ⟨O, A, Γ, Δ, ε, C, hO, hx, hε, hA, hA1, hAa, hΓ, hΔ, hg, hp⟩ := S.edge x₀ h0 hr
    refine ⟨O, -A, Γ, Δ, ε, C, hO, hx, hε, fun p q => by simp [hA],
      fun p => by simpa using hA1 p, fun j p => by simp [hAa], hΓ, hΔ, fun y hy => ?_,
      fun y hy hy0 => ?_⟩
    · obtain ⟨g1, g2, g3, g4, g5⟩ := hg y hy
      exact ⟨g1, g2, g3, fun j p => by simp [g4], g5⟩
    · obtain ⟨hb, hd⟩ := hp y hy hy0
      have e : (fun w => Γ w ∘L (-S.zero w) ∘L Δ w - (w 2)⁻¹ • -A) =
          fun w => -(Γ w ∘L S.zero w ∘L Δ w - (w 2)⁻¹ • A) := funext fun w => by
        ext p
        simp
        abel
      refine ⟨?_, fun j => ?_⟩
      · rw [congrFun e y, norm_neg]
        exact hb
      · rw [e, fderiv_fun_neg, neg_apply, norm_neg]
        exact hd j
  noKernel d hd u hu hhom heq hedge x hx := by
    refine S.adjoint_noKernel hd hu hhom (fun y hy => ?_) hedge hx
    have h := congrArg Neg.neg (heq y hy)
    simpa [opThreeAdj, spatialAdj, Fin.sum_univ_three, add_comm, add_left_comm, add_assoc] using h

/-- The formal adjoint is the negative of the adjoint system. -/
theorem opAdj_eq_neg (u : Coord → F) (z : Coord) : S.opAdj u z = -S.adjointSystem.op u z := by
  simp [opAdj, op, adjointSystem, neg_add_rev, add_comm]

end KapustinWitten.KnotEstimate.System

end
