/-
Changes of coordinates of ℂ × ℂ with bounded derivatives.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.VortexSection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Changes of coordinates with bounded derivatives

A section of a line bundle with a connection is given in other coordinates by the composed function
and the pullback of the one-form. The curvature and the covariant derivatives are natural.

## Main definitions

* `SeibergWitten.VortexPosition.IsChange ψ K`: changes of coordinates with bounded derivatives.

## Main results

* `SeibergWitten.VortexPosition.IsChange.closedBall_subset_image`: images of balls contain balls.
* `SeibergWitten.VortexPosition.connectionCurvature_comp`: the curvature is natural.
-/

open Complex EmbeddedContact Metric Set
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexPosition

/-- The map `ψ` from the ball of radius two to the unit ball is a change of coordinates. Its
derivatives and the inverses of the first ones are bounded by `K`. -/
structure IsChange (ψ : ℂ × ℂ → ℂ × ℂ) (K : ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ ψ (ball 0 2)
  injOn : InjOn ψ (ball 0 2)
  closedBall_subset (p : ℂ × ℂ) (hp : p ∈ ball 0 2) : closedBall (ψ p) (1 / K) ⊆ ball 0 1
  le_norm (p : ℂ × ℂ) (hp : p ∈ ball 0 2) (x : ℂ × ℂ) : ‖x‖ ≤ K * ‖fderiv ℝ ψ p x‖
  norm_iteratedFDeriv_le (p : ℂ × ℂ) (hp : p ∈ ball 0 2) (k : ℕ) (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k ψ p‖ ≤ K

section Natural

variable {ψ : ℂ × ℂ → ℂ × ℂ} {p : ℂ × ℂ}

/-- The derivative of the pullback of a one-form. -/
theorem fderiv_comp_fderiv_apply {B : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hB : DifferentiableAt ℝ B (ψ p))
    (hψ : ContDiffAt ℝ 2 ψ p) (x y : ℂ × ℂ) :
    fderiv ℝ (fun q => (B (ψ q)).comp (fderiv ℝ ψ q)) p x y =
      fderiv ℝ B (ψ p) (fderiv ℝ ψ p x) (fderiv ℝ ψ p y) +
        B (ψ p) (fderiv ℝ (fderiv ℝ ψ) p x y) := by
  have h : HasFDerivAt (fun q => (B (ψ q)).comp (fderiv ℝ ψ q)) _ p :=
    (hB.hasFDerivAt.comp p (hψ.differentiableAt (by simp)).hasFDerivAt).clm_comp
      ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  rw [h.fderiv]
  simp [add_comm]

/-- **The curvature is natural.** -/
theorem connectionCurvature_comp {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hA : DifferentiableAt ℝ A (ψ p))
    (hψ : ContDiffAt ℝ 2 ψ p) (x y : ℂ × ℂ) :
    connectionCurvature (fun q => (A (ψ q)).comp (fderiv ℝ ψ q)) p x y =
      connectionCurvature A (ψ p) (fderiv ℝ ψ p x) (fderiv ℝ ψ p y) := by
  rw [connectionCurvature, fderiv_comp_fderiv_apply hA hψ, fderiv_comp_fderiv_apply hA hψ,
    (hψ.isSymmSndFDerivAt (by simp)).eq y x, connectionCurvature]
  exact add_sub_add_right_eq_sub _ _ _

/-- The covariant derivative is natural. -/
theorem covariantDeriv_comp {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {w : ℂ × ℂ → ℂ}
    (hw : DifferentiableAt ℝ w (ψ p)) (hψ : DifferentiableAt ℝ ψ p) (x : ℂ × ℂ) :
    covariantDeriv (fun q => (A (ψ q)).comp (fderiv ℝ ψ q)) (fun q => w (ψ q)) p x =
      covariantDeriv A w (ψ p) (fderiv ℝ ψ p x) := by
  have h : fderiv ℝ (fun q => w (ψ q)) p = (fderiv ℝ w (ψ p)).comp (fderiv ℝ ψ p) :=
    fderiv_comp p hw hψ
  rw [covariantDeriv, covariantDeriv, h]
  rfl

end Natural

namespace IsChange

variable {ψ : ℂ × ℂ → ℂ × ℂ} {K : ℝ} {p q : ℂ × ℂ}

theorem contDiffAt (h : IsChange ψ K) (hp : p ∈ ball 0 2) : ContDiffAt ℝ ∞ ψ p :=
  h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hp)

theorem norm_fderiv_le (h : IsChange ψ K) (hp : p ∈ ball 0 2) : ‖fderiv ℝ ψ p‖ ≤ K := by
  simpa [norm_iteratedFDeriv_one] using h.norm_iteratedFDeriv_le p hp 1 (by norm_num)

theorem norm_fderiv_apply_le (h : IsChange ψ K) (hp : p ∈ ball 0 2) (x : ℂ × ℂ) :
    ‖fderiv ℝ ψ p x‖ ≤ K * ‖x‖ :=
  (fderiv ℝ ψ p).le_of_opNorm_le (h.norm_fderiv_le hp) x

theorem one_le (h : IsChange ψ K) : 1 ≤ K := by
  have h₀ : (0 : ℂ × ℂ) ∈ ball 0 2 := mem_ball_self two_pos
  have h₁ := h.le_norm 0 h₀ (1, 0)
  have h₂ := h.norm_fderiv_apply_le h₀ (1, 0)
  have h₃ : 0 ≤ K := (norm_nonneg _).trans (h.norm_fderiv_le h₀)
  have h₄ := h₁.trans (mul_le_mul_of_nonneg_left h₂ h₃)
  simp at h₄
  nlinarith

theorem mem_ball (h : IsChange ψ K) (hp : p ∈ ball 0 2) : ψ p ∈ ball 0 1 :=
  h.closedBall_subset p hp (mem_closedBall_self (by have := h.one_le; positivity))

/-- The derivatives are invertible. -/
theorem exists_equiv (h : IsChange ψ K) (hp : p ∈ ball 0 2) :
    ∃ e : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ, fderiv ℝ ψ p = e ∧ ∀ x, ‖e.symm x‖ ≤ K * ‖x‖ := by
  have hi : Function.Injective (fderiv ℝ ψ p) :=
    (injective_iff_map_eq_zero _).2 fun x hx => by simpa [hx] using h.le_norm p hp x
  let e := (LinearEquiv.ofInjectiveEndo (fderiv ℝ ψ p).toLinearMap hi).toContinuousLinearEquiv
  have he : fderiv ℝ ψ p = e := by ext <;> rfl
  refine ⟨e, he, fun x => ?_⟩
  have h₁ := h.le_norm p hp (e.symm x)
  rwa [he, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] at h₁

theorem norm_fderiv_fderiv_le (h : IsChange ψ K) (hp : p ∈ ball 0 2) :
    ‖fderiv ℝ (fderiv ℝ ψ) p‖ ≤ K := by
  have h₁ := h.norm_iteratedFDeriv_le p hp 2 (by norm_num)
  rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h₁

theorem norm_fderiv_sub_le (h : IsChange ψ K) (hp : p ∈ ball 0 2) (hq : q ∈ ball 0 2) :
    ‖fderiv ℝ ψ q - fderiv ℝ ψ p‖ ≤ K * ‖q - p‖ :=
  (convex_ball 0 2).norm_image_sub_le_of_norm_fderiv_le (fun x hx =>
    ((h.contDiffAt hx).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
      (fun x hx => h.norm_fderiv_fderiv_le hx) hp hq

theorem norm_sub_le (h : IsChange ψ K) (hp : p ∈ ball 0 2) (hq : q ∈ ball 0 2) :
    ‖ψ q - ψ p‖ ≤ K * ‖q - p‖ :=
  (convex_ball 0 2).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (h.contDiffAt hx).differentiableAt (by simp))
      (fun x hx => h.norm_fderiv_le hx) hp hq

/-- **Images of small balls contain balls.** -/
theorem closedBall_subset_image (h : IsChange ψ K) {ε : ℝ} (hε : 0 ≤ ε) (hεK : ε ≤ 1 / (2 * K ^ 2))
    (hs : closedBall p ε ⊆ ball 0 2) : closedBall (ψ p) (ε / (2 * K)) ⊆ ψ '' closedBall p ε := by
  have hK := one_pos.trans_le h.one_le
  have hp := hs (mem_closedBall_self hε)
  obtain ⟨e, he, he'⟩ := h.exists_equiv hp
  have ha : ApproximatesLinearOn ψ (e : ℂ × ℂ →L[ℝ] ℂ × ℂ) (closedBall p ε)
      (2 * K)⁻¹.toNNReal := by
    intro x hx y hy
    rw [Real.coe_toNNReal _ (by positivity)]
    refine (convex_closedBall p ε).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => (h.contDiffAt (hs hz)).differentiableAt (by simp)) (fun z hz => ?_) hy hx
    rw [← he]
    refine (h.norm_fderiv_sub_le hp (hs hz)).trans ?_
    calc K * ‖z - p‖ ≤ K * (1 / (2 * K ^ 2)) := by
          gcongr
          exact (mem_closedBall_iff_norm.1 hz).trans hεK
      _ = (2 * K)⁻¹ := by field_simp
  refine (closedBall_subset_closedBall ?_).trans
    (ha.surjOn_closedBall_of_nonlinearRightInverse e.toNonlinearRightInverse hε subset_rfl)
  rw [Real.coe_toNNReal _ (by positivity), div_eq_inv_mul]
  gcongr
  have h₁ : K⁻¹ ≤ ‖e.symm.toContinuousLinearMap‖⁻¹ := inv_anti₀ e.norm_symm_pos
    (ContinuousLinearMap.opNorm_le_bound _ hK.le he')
  have h₂ : (2 * K)⁻¹ = K⁻¹ - (2 * K)⁻¹ := by field_simp; norm_num
  exact h₂.trans_le (sub_le_sub_right h₁ _)

end IsChange

end SeibergWitten.VortexPosition
