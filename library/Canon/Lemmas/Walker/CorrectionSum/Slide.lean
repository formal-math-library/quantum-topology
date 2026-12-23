/-
Sliding the characters of one line on a torus to two others.
-/
import Canon.Lemmas.Walker.CorrectionSum.Turn

/-!
# Sliding characters along a one-parameter subgroup

Two characters `α`, `β` of a commutative group `A` map it to the torus.  Along a one-parameter
subgroup `E` of `A` on which both turn forwards, every element of `A` over the line `α β = 1` slides
to one over `β = 1` or to one over `α = -1`, whichever is nearer in the fundamental triangle.

## Main definitions

* `ComparisonTheorems.Walker.SlideData α β E p q ε`: the one-parameter subgroup `E`, its rates `p` and `q`
  and an element `ε` of order two that moves the line `α = -1` to `α = 1`.

## Main results

* `ComparisonTheorems.Walker.SlideData.bijOn_right`, `ComparisonTheorems.Walker.SlideData.bijOn_left`: sliding
  cuts the elements over `α β = 1` into two parts, in bijection with those over `β = 1` and over
  `α = 1`.
-/

open Real Set

noncomputable section

namespace ComparisonTheorems.Walker

variable {A : Type*} [CommGroup A]

/-- Characters `α`, `β` of a commutative group and a one-parameter subgroup `E` along which `α` and
`β` turn at positive rates `p` and `q`, with an element `ε` of order two at which `α` is `-1`. -/
structure SlideData (α β : A →* Circle) (E : ℝ → A) (p q : ℝ) (ε : A) : Prop where
  /-- `E` is a homomorphism from the real numbers. -/
  add : ∀ s t, E (s + t) = E s * E t
  /-- `α` turns along `E` at the rate `p`. -/
  left : ∀ t, α (E t) = Circle.exp (2 * π * (p * t))
  /-- `β` turns along `E` at the rate `q`. -/
  right : ∀ t, β (E t) = Circle.exp (2 * π * (q * t))
  /-- The rate of `α` is positive. -/
  left_pos : 0 < p
  /-- The rate of `β` is positive. -/
  right_pos : 0 < q
  /-- The square of `ε` is trivial. -/
  sq : ε * ε = 1
  /-- `α` is `-1` at `ε`. -/
  left_eps : α ε = -1

namespace SlideData

variable {α β : A →* Circle} {E : ℝ → A} {p q : ℝ} {ε : A} (h : SlideData α β E p q ε)
include h

/-- A one-parameter subgroup starts at `1`. -/
theorem zero : E 0 = 1 := by simpa using h.add 0 0

/-- A one-parameter subgroup takes opposite numbers to inverse elements. -/
theorem neg (t : ℝ) : E (-t) = (E t)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← h.add, neg_add_cancel, h.zero]

/-- The value of `α` at a moved element. -/
theorem left_mul (χ : A) (t : ℝ) :
    α (χ * E t) = Circle.exp (2 * π * (turn (α χ) + p * t)) := by
  rw [map_mul, h.left, mul_add, Circle.exp_add, exp_turn]

/-- The turn of `α` at an element over `α β = 1` moved to `β = 1`. -/
theorem turn_slide_right {χ : A}
    (hχ : turn (α χ) ∈ Ioc (-(q / (2 * (p + q)))) (q / (2 * (p + q)))) :
    turn (α (χ * E (turn (α χ) / q))) = turn (α χ) * ((p + q) / q) := by
  have hp := h.left_pos
  have hq := h.right_pos
  rw [h.left_mul, show turn (α χ) + p * (turn (α χ) / q) = turn (α χ) * ((p + q) / q) by
    field_simp; ring, turn_exp]
  · refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right hχ.1 (by positivity : 0 < (p + q) / q))
    field_simp
  · refine (mul_le_mul_of_nonneg_right hχ.2 (by positivity : 0 ≤ (p + q) / q)).trans_eq ?_
    field_simp

/-- Sliding from the line `α β = 1` to the line `β = 1`. -/
theorem bijOn_right :
    BijOn (fun χ => χ * E (turn (α χ) / q))
      {χ | α χ * β χ = 1 ∧ turn (α χ) ∈ Ioc (-(q / (2 * (p + q)))) (q / (2 * (p + q)))}
      {χ | β χ = 1} := by
  have hp := h.left_pos
  have hq := h.right_pos
  have hpq : 0 < p + q := by positivity
  have key' : ∀ ψ, turn (α (ψ * E (-(turn (α ψ) / (p + q))))) = turn (α ψ) * (q / (p + q)) :=
    fun ψ => by
      have h1 := neg_half_lt_turn (α ψ)
      have h2 := turn_le_half (α ψ)
      have h3 : q / (p + q) ≤ 1 := (div_le_one hpq).2 (by linarith)
      have h4 : 0 < q / (p + q) := by positivity
      have h5 : turn (α ψ) + p * (-(turn (α ψ) / (p + q))) = turn (α ψ) * (q / (p + q)) := by
        field_simp
        ring
      rw [h.left_mul, h5, turn_exp] <;> nlinarith
  refine InvOn.bijOn (f' := fun ψ => ψ * E (-(turn (α ψ) / (p + q)))) ⟨?_, ?_⟩ ?_ ?_
  · rintro χ ⟨-, h2⟩
    simp only
    rw [h.turn_slide_right h2, mul_assoc, ← h.add,
      show turn (α χ) / q + -(turn (α χ) * ((p + q) / q) / (p + q)) = 0 by field_simp; ring,
      h.zero, mul_one]
  · intro ψ _
    simp only
    rw [key' ψ, mul_assoc, ← h.add,
      show -(turn (α ψ) / (p + q)) + turn (α ψ) * (q / (p + q)) / q = 0 by field_simp; ring,
      h.zero, mul_one]
  · rintro χ ⟨h1, -⟩
    show β (χ * E _) = 1
    rw [map_mul, h.right, mul_div_cancel₀ _ hq.ne', exp_turn, mul_comm, h1]
  · intro ψ (h1 : β ψ = 1)
    refine ⟨?_, ?_⟩
    · show α (ψ * E _) * β (ψ * E _) = 1
      rw [h.left_mul, map_mul β, h1, one_mul, h.right, ← Circle.exp_add, ← Circle.exp_zero]
      congr 1
      field_simp
      ring
    · have h2 := neg_half_lt_turn (α ψ)
      have h3 := turn_le_half (α ψ)
      have h4 : 0 < q / (p + q) := by positivity
      have h5 : q / (2 * (p + q)) = 1 / 2 * (q / (p + q)) := by field_simp
      rw [key' ψ, h5]
      constructor <;> nlinarith

omit h in
/-- The elements over `α β = 1` that do not move to `β = 1` are those whose `α` is near `-1`. -/
theorem notMem_Ioc_iff (hp : 0 < p) (hq : 0 < q) (χ : A) :
    turn (α χ) ∉ Ioc (-(q / (2 * (p + q)))) (q / (2 * (p + q))) ↔
      turn (-α χ) ∈ Ioc (-(p / (2 * (p + q)))) (p / (2 * (p + q))) := by
  have h1 := neg_half_lt_turn (α χ)
  have h2 := turn_le_half (α χ)
  have h3 : 0 < q / (2 * (p + q)) := by positivity
  have h4 : p / (2 * (p + q)) = 1 / 2 - q / (2 * (p + q)) := by field_simp; ring
  rw [turn_neg, h4, mem_Ioc, mem_Ioc, not_and_or, not_lt, not_le]
  have h5 : 0 < 1 / 2 - q / (2 * (p + q)) := by rw [← h4]; positivity
  split_ifs with h0
  · constructor
    · rintro (h | h) <;> constructor <;> linarith
    · rintro ⟨h, -⟩; right; linarith
  · constructor
    · rintro (h | h) <;> constructor <;> linarith
    · rintro ⟨-, h⟩; left; linarith

/-- The turn of `β` at an element over `α β = 1` moved to `α = -1`. -/
theorem turn_slide_left {χ : A} (h1 : α χ * β χ = 1)
    (h2 : turn (-α χ) ∈ Ioc (-(p / (2 * (p + q)))) (p / (2 * (p + q)))) :
    turn (-β (χ * E (-(turn (-α χ) / p)) * ε * ε))⁻¹ = turn (-α χ) * ((p + q) / p) := by
  have hp := h.left_pos
  have hq := h.right_pos
  have h3 : ∀ t, (-β (χ * E t))⁻¹ = Circle.exp (2 * π * (turn (-α χ) - q * t)) := fun t => by
    rw [map_mul, h.right, mul_sub, Circle.exp_sub, exp_turn, eq_inv_of_mul_eq_one_left h1,
      ← neg_mul, mul_inv, inv_neg, div_eq_mul_inv]
  rw [mul_assoc _ ε, h.sq, mul_one, h3,
    show turn (-α χ) - q * -(turn (-α χ) / p) = turn (-α χ) * ((p + q) / p) by
      field_simp; ring, turn_exp]
  · refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right h2.1 (by positivity : 0 < (p + q) / p))
    field_simp
  · refine (mul_le_mul_of_nonneg_right h2.2 (by positivity : 0 ≤ (p + q) / p)).trans_eq ?_
    field_simp

/-- Sliding from the line `α β = 1` to the line `α = -1`, moved back to `α = 1` by `ε`. -/
theorem bijOn_left :
    BijOn (fun χ => χ * E (-(turn (-α χ) / p)) * ε)
      {χ | α χ * β χ = 1 ∧ turn (α χ) ∉ Ioc (-(q / (2 * (p + q)))) (q / (2 * (p + q)))}
      {χ | α χ = 1} := by
  have hp := h.left_pos
  have hq := h.right_pos
  have hpq : 0 < p + q := by positivity
  have hε : β ε * β ε = 1 := by rw [← map_mul, h.sq, map_one]
  simp only [notMem_Ioc_iff hp hq]
  have hleft : ∀ ψ, α ψ = 1 → ∀ t, -α (ψ * ε * E t) = Circle.exp (2 * π * (p * t)) :=
    fun ψ h1 t => by
      rw [map_mul, map_mul, h1, one_mul, h.left_eps, h.left, neg_one_mul, neg_neg]
  have hu : ∀ z : Circle, turn z * (p / (p + q)) ∈
      Ioc (-(p / (2 * (p + q)))) (p / (2 * (p + q))) := fun z => by
    have h2 := neg_half_lt_turn z
    have h3 := turn_le_half z
    have h4 : 0 < p / (p + q) := by positivity
    have h5 : p / (2 * (p + q)) = 1 / 2 * (p / (p + q)) := by field_simp
    rw [h5]
    constructor <;> nlinarith
  have key' : ∀ ψ, α ψ = 1 → turn (-α (ψ * ε * E (turn (-β (ψ * ε))⁻¹ / (p + q)))) =
      turn (-β (ψ * ε))⁻¹ * (p / (p + q)) := fun ψ h1 => by
    have h3 : p / (2 * (p + q)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    obtain ⟨h4, h5⟩ := hu (-β (ψ * ε))⁻¹
    rw [hleft ψ h1, mul_div_left_comm, turn_exp (by linarith) (by linarith)]
  refine InvOn.bijOn
    (f' := fun ψ => ψ * ε * E (turn (-β (ψ * ε))⁻¹ / (p + q))) ⟨?_, ?_⟩ ?_ ?_
  · rintro χ ⟨h1, h2⟩
    simp only
    rw [h.turn_slide_left h1 h2, mul_assoc (χ * _) ε ε, h.sq, mul_one, mul_assoc, ← h.add,
      show -(turn (-α χ) / p) + turn (-α χ) * ((p + q) / p) / (p + q) = 0 by field_simp; ring,
      h.zero, mul_one]
  · intro ψ (h1 : α ψ = 1)
    simp only
    rw [key' ψ h1, mul_assoc (ψ * ε) (E _) (E _), ← h.add,
      show turn (-β (ψ * ε))⁻¹ / (p + q) + -(turn (-β (ψ * ε))⁻¹ * (p / (p + q)) / p) = 0 by
        field_simp; ring, h.zero, mul_one, mul_assoc, h.sq, mul_one]
  · rintro χ ⟨h1, -⟩
    show α (χ * E _ * ε) = 1
    rw [map_mul, map_mul, h.left_eps, h.left, mul_neg_one, ← neg_mul,
      show p * -(turn (-α χ) / p) = -turn (-α χ) by field_simp, mul_neg, Circle.exp_neg, exp_turn,
      mul_inv_cancel]
  · intro ψ (h1 : α ψ = 1)
    refine ⟨?_, by rw [key' ψ h1]; exact hu _⟩
    show α (ψ * ε * E _) * β (ψ * ε * E _) = 1
    rw [← neg_mul_neg, hleft ψ h1, map_mul β (ψ * ε), ← neg_mul, h.right]
    generalize -β (ψ * ε) = z
    have hz : z = Circle.exp (2 * π * -turn z⁻¹) := by
      rw [mul_neg, Circle.exp_neg, exp_turn, inv_inv]
    nth_rw 2 [hz]
    rw [← Circle.exp_add, ← Circle.exp_add, ← Circle.exp_zero]
    congr 1
    field_simp
    ring

end SlideData

end ComparisonTheorems.Walker

end
