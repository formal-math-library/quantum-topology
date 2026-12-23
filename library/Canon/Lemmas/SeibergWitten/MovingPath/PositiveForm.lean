/-
Two-forms that are positive on the planes that are complex for a field.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.SlowForm

/-!
# Positive two-forms

On the product of the line with a three-manifold a field `w` gives an almost complex structure. It
takes the vector `a` of the three-manifold to `(-(w ⬝ᵥ a), w ⨯₃ a)`. So a two-form is positive on
complex planes if its values on these pairs of vectors are positive.

## Main results

* `SeibergWitten.MovingPath.isPositiveAt_iff`: two-forms that are not negative on complex planes.
* `SeibergWitten.MovingPath.isStrictlyPositiveAt_iff`: two-forms that are positive there.
-/

noncomputable section

namespace SeibergWitten.MovingPath

variable {w η ζ : Fin 3 → ℝ}

private theorem dotProduct_self_pos {a : Fin 3 → ℝ} (ha : a ≠ 0) : 0 < a ⬝ᵥ a :=
  (Finset.sum_nonneg fun _ _ => mul_self_nonneg _).lt_of_ne fun h =>
    ha (dotProduct_self_eq_zero.1 h.symm)

/-- The product of the components of two vectors along a third one. -/
private theorem mul_dotProduct_le (w D a : Fin 3 → ℝ) :
    (w ⬝ᵥ D - √(D ⬝ᵥ D) * √(w ⬝ᵥ w)) * (a ⬝ᵥ a) ≤ 2 * ((w ⬝ᵥ a) * (D ⬝ᵥ a)) := by
  have h0 : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  set x := (a ⬝ᵥ a) • w - (2 * (w ⬝ᵥ a)) • a with hx
  have h1 : D ⬝ᵥ x ≤ √(D ⬝ᵥ D) * √(x ⬝ᵥ x) := by
    simpa only [dotProduct, sq] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ D x
  have h2 : x ⬝ᵥ x = (a ⬝ᵥ a) ^ 2 * (w ⬝ᵥ w) := by
    simp only [hx, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm a w]
    ring
  rw [h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0, hx, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm D w] at h1
  linarith

/-- The least product of the components of two vectors along a third one. -/
private theorem exists_mul_dotProduct_eq (w D : Fin 3 → ℝ) : ∃ a, a ≠ 0 ∧
    2 * ((w ⬝ᵥ a) * (D ⬝ᵥ a)) = (w ⬝ᵥ D - √(D ⬝ᵥ D) * √(w ⬝ᵥ w)) * (a ⬝ᵥ a) := by
  have hw : √(w ⬝ᵥ w) ^ 2 = w ⬝ᵥ w := Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have hD : √(D ⬝ᵥ D) ^ 2 = D ⬝ᵥ D := Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  set p := √(w ⬝ᵥ w)
  set q := √(D ⬝ᵥ D)
  by_cases h : p • D - q • w = 0
  · obtain ⟨a, ha, hwa⟩ : ∃ a : Fin 3 → ℝ, a ≠ 0 ∧ w ⬝ᵥ a = 0 := by
      by_cases h0 : w 0 = 0
      · exact ⟨Pi.single 0 1, by simp, by simp [h0]⟩
      · exact ⟨![-w 1, w 0, 0], fun h1 => h0 (congrFun h1 1), by
          simp [dotProduct, Fin.sum_univ_three]; ring⟩
    refine ⟨a, ha, ?_⟩
    have h1 : p * (w ⬝ᵥ D) = q * p ^ 2 := by
      rw [hw, ← smul_eq_mul, ← dotProduct_smul, sub_eq_zero.1 h, dotProduct_smul, smul_eq_mul]
    have h2 : w ⬝ᵥ D = q * p := by
      by_cases hp : p = 0
      · rw [hp, zero_pow two_ne_zero, eq_comm, dotProduct_self_eq_zero] at hw
        rw [hw, hp, zero_dotProduct, mul_zero]
      · refine mul_left_cancel₀ hp (h1.trans ?_)
        ring
    rw [hwa, h2]
    ring
  · refine ⟨_, h, ?_⟩
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm D w, ← hw, ← hD]
    ring

private theorem add_dotProduct_eq : (η + ζ) ⬝ᵥ w = w ⬝ᵥ (η - ζ) + 2 * (ζ ⬝ᵥ w) := by
  rw [add_dotProduct, dotProduct_sub, dotProduct_comm w, dotProduct_comm w]
  ring

/-- **Two-forms that are not negative on complex planes.** -/
theorem isPositiveAt_iff : IsPositiveAt w η ζ ↔
    ∀ a, 0 ≤ (w ⬝ᵥ a) * ((η - ζ) ⬝ᵥ a) + (ζ ⬝ᵥ w) * (a ⬝ᵥ a) := by
  rw [IsPositiveAt, add_dotProduct_eq]
  refine ⟨fun h a => ?_, fun h => ?_⟩
  · have h1 := mul_dotProduct_le w (η - ζ) a
    have h2 : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    nlinarith
  · obtain ⟨a, ha, h1⟩ := exists_mul_dotProduct_eq w (η - ζ)
    have h2 := dotProduct_self_pos ha
    have h3 := h a
    by_contra! h4
    nlinarith

/-- **Two-forms that are positive on complex planes.** -/
theorem isStrictlyPositiveAt_iff : IsStrictlyPositiveAt w η ζ ↔
    ∀ a, a ≠ 0 → 0 < (w ⬝ᵥ a) * ((η - ζ) ⬝ᵥ a) + (ζ ⬝ᵥ w) * (a ⬝ᵥ a) := by
  rw [IsStrictlyPositiveAt, add_dotProduct_eq]
  refine ⟨fun h a ha => ?_, fun h => ?_⟩
  · have h1 := mul_dotProduct_le w (η - ζ) a
    have h2 := dotProduct_self_pos ha
    nlinarith
  · obtain ⟨a, ha, h1⟩ := exists_mul_dotProduct_eq w (η - ζ)
    have h2 := dotProduct_self_pos ha
    have h3 := h a ha
    by_contra! h4
    nlinarith

end SeibergWitten.MovingPath
