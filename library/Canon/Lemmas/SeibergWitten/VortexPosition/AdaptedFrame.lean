/-
Frames of the plane adapted to the axis.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.Basic

/-!
# Adapted frames

A complex linear map of `ℂ × ℂ` is carried by a unitary change of the variables to one that maps
`ℂ × {0}` to itself. The traces of two-forms in the frames given by the two maps agree.

## Main results

* `SeibergWitten.VortexPosition.exists_adapted_frame`: the frame.
* `SeibergWitten.VortexPosition.norm_le_of_adapted`: its bounds.
-/

open Complex EmbeddedContact
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.VortexPosition

/-- The trace of a two-form in two unitary frames, given by the real and imaginary parts of the
coefficients. -/
private theorem trace_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : V →L[ℝ] V →L[ℝ] ℝ) (e₁ e₂ e₃ e₄ : V) {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1)
    {u u' v v' : V} (hu : u = a • e₁ + b • e₂ + c • e₃ + d • e₄)
    (hu' : u' = a • e₂ - b • e₁ + c • e₄ - d • e₃)
    (hv : v = -c • e₁ + d • e₂ + a • e₃ - b • e₄) (hv' : v' = -c • e₂ - d • e₁ + a • e₄ + b • e₃) :
    D u u' - D u' u + (D v v' - D v' v) = D e₁ e₂ - D e₂ e₁ + (D e₃ e₄ - D e₄ e₃) := by
  subst hu hu' hv hv'
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
  linear_combination (D e₁ e₂ - D e₂ e₁ + (D e₃ e₄ - D e₄ e₃)) * h

/-- **A frame adapted to the axis.** A complex linear map is carried by a unitary change of the
variables to one which maps `ℂ × {0}` to itself; traces of curvatures stay the same. -/
theorem exists_adapted_frame {L : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hL : ∀ x, L (I • x) = I • L x) :
    ∃ M : ℂ × ℂ →L[ℂ] ℂ × ℂ, (M (1, 0)).2 = 0 ∧
      (∀ x, ∃ y, L y = M x ∧ ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) ∧
      ∀ A q, connectionCurvature A q (M (1, 0)) (M (I, 0)) +
          connectionCurvature A q (M (0, 1)) (M (0, I)) =
        connectionCurvature A q (L (1, 0)) (L (I, 0)) +
          connectionCurvature A q (L (0, 1)) (L (0, I)) := by
  have hLc (c : ℂ) (x : ℂ × ℂ) : L (c • x) = c • L x := by
    rw [← re_add_im c, add_smul, mul_smul, map_add, add_smul, mul_smul, coe_smul, coe_smul,
      map_smul, map_smul, hL, coe_smul, coe_smul]
  have hLr (x : ℂ × ℂ) : L x = x.1.re • L (1, 0) + x.1.im • L (I, 0) + x.2.re • L (0, 1) +
      x.2.im • L (0, I) := by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, ← map_add]
    refine congrArg L ?_
    ext <;> simp
  obtain ⟨a, b, hab, h0⟩ : ∃ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧
      a * (L (1, 0)).2 + b * (L (0, 1)).2 = 0 := by
    by_cases h : (L (1, 0)).2 = 0
    · exact ⟨1, 0, by simp, by simp [h]⟩
    set α := (L (1, 0)).2
    set β := (L (0, 1)).2
    have h1 : 0 < ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
      have := norm_pos_iff.2 h
      positivity
    set n := √(‖α‖ ^ 2 + ‖β‖ ^ 2)
    have hn : 0 < n := Real.sqrt_pos.2 h1
    have hn2 : n ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := Real.sq_sqrt h1.le
    refine ⟨β / n, -α / n, ?_, by ring⟩
    rw [norm_div, norm_div, norm_neg, norm_real, Real.norm_of_nonneg hn.le, div_pow, div_pow,
      ← add_div, add_comm, ← hn2, div_self (by positivity)]
  let M := (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (L (a, b)) +
    (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (L (-conj b, conj a))
  have hM (x : ℂ × ℂ) : M x = L (x.1 • (a, b) + x.2 • (-conj b, conj a)) := by
    rw [map_add, hLc, hLc]
    rfl
  refine ⟨M, ?_, fun x => ⟨_, (hM x).symm, ?_⟩, fun A q => ?_⟩
  · rw [hM, one_smul, zero_smul, add_zero, show ((a, b) : ℂ × ℂ) = a • (1, 0) + b • (0, 1) by
      ext <;> simp, map_add, hLc, hLc]
    exact h0
  · simp only [← normSq_eq_norm_sq, normSq_apply] at hab ⊢
    simp
    linear_combination (x.1.re ^ 2 + x.1.im ^ 2 + x.2.re ^ 2 + x.2.im ^ 2) * hab
  · refine trace_eq (fderiv ℝ A q) _ _ _ _ (a := a.re) (b := a.im) (c := b.re) (d := b.im) ?_ ?_ ?_
      ?_ ?_
    · simp only [← normSq_eq_norm_sq, normSq_apply] at hab
      linear_combination hab
    all_goals
      rw [hM, hLr]
      simp
    all_goals module

/-- The bounds of a map with the values of `L` at vectors of the same length. -/
theorem norm_le_of_adapted {L : ℂ × ℂ →L[ℝ] ℂ × ℂ} {K : ℝ}
    (hL : ∀ x, ‖x‖ ≤ K * ‖L x‖ ∧ ‖L x‖ ≤ K * ‖x‖) {M : ℂ × ℂ →L[ℂ] ℂ × ℂ} (h1 : (M (1, 0)).2 = 0)
    (hM : ∀ x, ∃ y, L y = M x ∧ ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) (x : ℂ × ℂ) :
    ‖M x‖ ≤ 2 * K * ‖x‖ ∧ ‖x.2‖ ≤ 2 * K * ‖(M x).2‖ := by
  have hK : 0 ≤ K := by
    have h := (norm_nonneg _).trans (hL (1, 0)).2
    rwa [show ‖((1, 0) : ℂ × ℂ)‖ = 1 by simp [Prod.norm_def], mul_one] at h
  have hle {x y : ℂ × ℂ} (h : ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) : ‖y‖ ≤ 2 * ‖x‖ := by
    have h2 := norm_fst_le x
    have h3 := norm_snd_le x
    refine max_le ?_ ?_ <;> refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2 <;>
      nlinarith [norm_nonneg x.1, norm_nonneg x.2, sq_nonneg ‖y.1‖, sq_nonneg ‖y.2‖]
  have hM' (x : ℂ × ℂ) : ‖M x‖ ≤ 2 * K * ‖x‖ ∧ ‖x‖ ≤ 2 * K * ‖M x‖ := by
    obtain ⟨y, hy, hyx⟩ := hM x
    have h2 := hle hyx
    have h3 := hle hyx.symm
    rw [← hy]
    constructor
    · nlinarith [(hL y).2]
    · nlinarith [(hL y).1]
  refine ⟨(hM' x).1, ?_⟩
  have hl : (M (1, 0)).1 ≠ 0 := fun h => by
    have h2 := (hM' (1, 0)).2
    rw [show M (1, 0) = 0 from Prod.ext h h1, norm_zero, mul_zero] at h2
    exact absurd (Prod.ext_iff.1 (norm_le_zero_iff.1 h2)).1 one_ne_zero
  have hMx (a b : ℂ) : M (a, b) = a • M (1, 0) + M (0, b) := by
    rw [← map_smul, ← map_add]
    simp
  set a := -(M (0, x.2)).1 / (M (1, 0)).1
  have h2 : M (a, x.2) = (0, (M x).2) := by
    rw [← Prod.mk.eta (p := x), hMx, hMx x.1]
    refine Prod.ext ?_ ?_
    · simp [a, div_mul_cancel₀ _ hl]
    · simp [h1]
  have h3 := (hM' (a, x.2)).2
  rw [h2] at h3
  refine (norm_snd_le (a, x.2)).trans (h3.trans_eq ?_)
  simp [Prod.norm_def]

end SeibergWitten.VortexPosition
