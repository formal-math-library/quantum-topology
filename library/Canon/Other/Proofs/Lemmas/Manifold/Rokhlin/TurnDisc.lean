import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.PlaneTurn
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.StraightSimplex

/-!
# A triangle round the origin

The turns along an edge depend only on the direction of the function, and conjugation reverses
them. A triangle round the origin, pushed radially onto a disc, turns once along its boundary,
which it sends to the circle of the radius of the disc.

## Main results

* `Canon.planeTurns_congr`, `Canon.planeTurns_conj`;
* `Canon.planeCocycle_originTriangle`, `Canon.norm_discClamp_le`
-/

noncomputable section

open Set
open Real (pi_pos cos_pi_div_four sin_pi_div_four)
open scoped Real ComplexConjugate

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Along an edge without zeros there is a logarithm. -/
theorem exists_log_along {a : C(X, ℂ)} {e : SingularSimplex X 1} (h : ∀ t, a (e t) ≠ 0) :
    ∃ L : C(stdSimplex ℝ (Fin 2), ℂ), ∀ t, Complex.exp (L t) = a (e t) :=
  let b : C(stdSimplex ℝ (Fin 2), {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨a (e t), h t⟩, (a.comp e).continuous.subtype_mk _⟩
  ⟨simplexLog b (ContinuousMap.id _), fun t => exp_simplexLog b _ t⟩

/-- The turns are those of any function with the same directions. -/
theorem planeTurns_congr {a : C(X, ℂ)} {b : C(Y, ℂ)} {e : SingularSimplex X 1}
    {e' : SingularSimplex Y 1} (h : ∀ t, a (e t) ≠ 0)
    (h' : ∀ t, ∃ r : ℝ, 0 < r ∧ b (e' t) = r • a (e t)) : planeTurns b e' = planeTurns a e := by
  obtain ⟨L, hL⟩ := exists_log_along h
  have hb : ∀ t, b (e' t) ≠ 0 := fun t => by
    obtain ⟨r, hr, hrt⟩ := h' t
    rw [hrt]
    exact smul_ne_zero hr.ne' (h t)
  let L' : C(stdSimplex ℝ (Fin 2), ℂ) :=
    ⟨fun t => L t + (Real.log (‖b (e' t)‖ / ‖a (e t)‖) : ℂ),
      L.continuous.add (Complex.continuous_ofReal.comp (Continuous.log
        ((b.comp e').continuous.norm.div₀ (a.comp e).continuous.norm fun t => norm_ne_zero_iff.2
          (h t))
        fun t => div_ne_zero (norm_ne_zero_iff.2 (hb t)) (norm_ne_zero_iff.2 (h t))))⟩
  rw [planeTurns_eq L hL, planeTurns_eq L' fun t => ?_]
  · simp [L']
  · obtain ⟨r, hr, hrt⟩ := h' t
    show Complex.exp (L t + (Real.log (‖b (e' t)‖ / ‖a (e t)‖) : ℂ)) = _
    rw [hrt, norm_smul, Real.norm_of_nonneg hr.le, mul_div_assoc,
      div_self (norm_ne_zero_iff.2 (h t)), mul_one, Complex.exp_add, hL, ← Complex.ofReal_exp,
      Real.exp_log hr, Complex.real_smul, mul_comm]

/-- Conjugation, followed by a fixed rotation, reverses the turns. -/
theorem planeTurns_conj {a : C(X, ℂ)} {b : C(Y, ℂ)} {e : SingularSimplex X 1}
    {e' : SingularSimplex Y 1} {ζ : ℂ} (hζ : ζ ≠ 0) (h : ∀ t, a (e t) ≠ 0)
    (h' : ∀ t, b (e' t) = ζ * conj (a (e t))) : planeTurns b e' = -planeTurns a e := by
  obtain ⟨L, hL⟩ := exists_log_along h
  let L' : C(stdSimplex ℝ (Fin 2), ℂ) :=
    ⟨fun t => Complex.log ζ + conj (L t),
      continuous_const.add (Complex.continuous_conj.comp L.continuous)⟩
  rw [planeTurns_eq L hL, planeTurns_eq L' fun t => ?_]
  · simp [L']
    ring
  · show Complex.exp (Complex.log ζ + conj (L t)) = _
    rw [h', Complex.exp_add, Complex.exp_log hζ, Complex.exp_conj, hL]

/-- A triangle round the origin, counterclockwise. -/
def originTriangle : SingularSimplex ℂ 2 :=
  straightSimplex ![1 - Complex.I, 2 * Complex.I, -1 - Complex.I]

theorem originTriangle_face (i : Fin 3) (t : stdSimplex ℝ (Fin 2)) :
    originTriangle.face i t =
      t 0 • ![1 - Complex.I, 2 * Complex.I, -1 - Complex.I] (i.succAbove 0) +
        t 1 • ![1 - Complex.I, 2 * Complex.I, -1 - Complex.I] (i.succAbove 1) := by
  show straightSimplex _ (stdSimplex.map i.succAbove t) = _
  rw [← straightSimplex_comp, straightSimplex_apply, Fin.sum_univ_two]
  rfl

/-- The boundary of the triangle keeps a distance of at least a half from the origin. -/
theorem half_le_norm_originTriangle_face (i : Fin 3) (t : stdSimplex ℝ (Fin 2)) :
    1 / 2 ≤ ‖originTriangle.face i t‖ := by
  have h1 := Complex.abs_re_le_norm (originTriangle.face i t)
  have h2 := Complex.abs_im_le_norm (originTriangle.face i t)
  have hs := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_two] at hs
  have h0 := t.2.1 0
  have h0' := t.2.1 1
  rw [abs_le] at h1 h2
  rw [originTriangle_face] at h1 h2 ⊢
  fin_cases i <;> simp [Fin.succAbove] at * <;> linarith

/-- The arguments of the corners used for the triangle. -/
private theorem arg_one_add_I :
    Complex.arg (1 + Complex.I) = π / 4 ∧ Complex.arg (1 - Complex.I) = -(π / 4) := by
  have h : Complex.arg (((√2 : ℝ) : ℂ) *
      (Complex.cos (π / 4 : ℝ) + Complex.sin (π / 4 : ℝ) * Complex.I)) = π / 4 :=
    Complex.arg_mul_cos_add_sin_mul_I (by positivity) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have e : ((√2 : ℝ) : ℂ) * (Complex.cos (π / 4 : ℝ) + Complex.sin (π / 4 : ℝ) * Complex.I) =
      1 + Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_pi_div_four, sin_pi_div_four]
    apply Complex.ext <;> simp <;> field_simp <;> norm_num
  rw [e] at h
  refine ⟨h, ?_⟩
  rw [show 1 - Complex.I = conj (1 + Complex.I) by simp [sub_eq_add_neg], Complex.arg_conj, h,
    if_neg (by linarith [pi_pos])]

/-- The turns of the triangle round the origin add to one. -/
theorem planeCocycle_originTriangle : planeCocycle (ContinuousMap.id ℂ) originTriangle = 1 := by
  have hs : ∀ t : stdSimplex ℝ (Fin 2), 0 ≤ t 0 ∧ 0 ≤ t 1 ∧ t 0 + t 1 = 1 := fun t => by
    have h := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_two] at h
    exact ⟨t.2.1 0, t.2.1 1, h⟩
  have h2 : planeTurns (ContinuousMap.id ℂ) (originTriangle.face 2) = 3 / 8 := by
    rw [planeTurns_eq_arg one_ne_zero fun t => ?_]
    · simp [originTriangle_face, simplexVertex, Fin.succAbove]
      rw [arg_one_add_I.2, show (2 : ℂ) * Complex.I = ((2 : ℝ) : ℂ) * Complex.I by simp,
        Complex.arg_real_mul _ two_pos, Complex.arg_I]
      field_simp
      norm_num
    · obtain ⟨h0, h1, h⟩ := hs t
      rw [Complex.mem_slitPlane_iff]
      rcases h0.lt_or_eq with h' | h'
      · left; simp [originTriangle_face, Fin.succAbove]; linarith
      · right; simp [originTriangle_face, Fin.succAbove, ← h']; linarith
  have h0 : planeTurns (ContinuousMap.id ℂ) (originTriangle.face 0) = 3 / 8 := by
    rw [planeTurns_eq_arg (ζ := -1) (by norm_num) fun t => ?_]
    · simp [originTriangle_face, simplexVertex, Fin.succAbove]
      rw [add_comm Complex.I, arg_one_add_I.1, show -((2 : ℂ) * Complex.I) =
        ((2 : ℝ) : ℂ) * -Complex.I by simp, Complex.arg_real_mul _ two_pos, Complex.arg_neg_I]
      field_simp
      norm_num
    · obtain ⟨h0, h1, h⟩ := hs t
      rw [Complex.mem_slitPlane_iff]
      rcases h1.lt_or_eq with h' | h'
      · left; simp [originTriangle_face, Fin.succAbove]; linarith
      · right; simp [originTriangle_face, Fin.succAbove, ← h']; linarith
  have h1 : planeTurns (ContinuousMap.id ℂ) (originTriangle.face 1) = -(1 / 4) := by
    rw [planeTurns_eq_arg Complex.I_ne_zero fun t => ?_]
    · simp [originTriangle_face, simplexVertex, Fin.succAbove]
      rw [show Complex.I * (-1 - Complex.I) = 1 - Complex.I by
          apply Complex.ext <;> simp, show Complex.I * (1 - Complex.I) = 1 + Complex.I by
          apply Complex.ext <;> simp, arg_one_add_I.1, arg_one_add_I.2]
      field_simp
      norm_num
    · obtain ⟨h0, h1, h⟩ := hs t
      rw [Complex.mem_slitPlane_iff]
      left; simp [originTriangle_face, Fin.succAbove]; linarith
  rw [planeCocycle, h0, h1, h2]
  norm_num

/-- The plane pushed radially onto the disc of radius `ρ`, the outside of the disc of radius one
half onto its boundary. -/
def discClamp (ρ : ℝ) : C(ℂ, ℂ) :=
  ⟨fun z => (ρ / max ‖z‖ (1 / 2)) • z,
    (continuous_const.div₀ (continuous_norm.max continuous_const)
      fun _ => (lt_max_of_lt_right one_half_pos).ne').smul continuous_id⟩

theorem norm_discClamp_le {ρ : ℝ} (hρ : 0 ≤ ρ) (z : ℂ) : ‖discClamp ρ z‖ ≤ ρ := by
  have h : 0 < max ‖z‖ (1 / 2 : ℝ) := lt_max_of_lt_right one_half_pos
  show ‖(ρ / max ‖z‖ (1 / 2)) • z‖ ≤ ρ
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ h.le), div_mul_eq_mul_div, div_le_iff₀ h]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) hρ

theorem norm_discClamp_eq {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) :
    ‖discClamp ρ z‖ = ρ := by
  show ‖(ρ / max ‖z‖ (1 / 2)) • z‖ = ρ
  rw [max_eq_left hz, norm_smul, Real.norm_of_nonneg (div_nonneg hρ (norm_nonneg z)),
    div_mul_cancel₀ _ (by linarith)]

theorem exists_pos_discClamp_eq {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    ∃ r : ℝ, 0 < r ∧ discClamp ρ z = r • z :=
  ⟨_, div_pos hρ (lt_max_of_lt_right one_half_pos), rfl⟩

end Canon

end
