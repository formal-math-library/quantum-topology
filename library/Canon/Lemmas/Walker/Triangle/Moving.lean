/-
Characters that slide with a moving arc in the fundamental triangle.
-/
import Canon.Lemmas.Walker.CorrectionSum.Slide
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sliding characters with a moving arc

Two characters `α`, `β` of a commutative group map it to the torus, and along a one-parameter
subgroup both turn forwards.  An arc in the torus runs from one fixed point of the inversion to
another, with `α` running forwards and `β` backwards.  When the arc moves, starting with the line
`α β = 1`, the elements over this line slide along the one-parameter subgroup and stay over the arc.

## Main definitions

* `ComparisonTheorems.Walker.MovingArc a b`: the arcs of the points with the turns `a t θ` and `-b t θ`.

## Main results

* `ComparisonTheorems.Walker.MovingArc.exists_slide`: the elements over the line slide with the arc.
-/

open Real Set

noncomputable section

namespace ComparisonTheorems.Walker

variable {T : Type*} [TopologicalSpace T]

/-- A family of increasing bijections of an interval that depends continuously on a parameter takes
a given value at a point that depends continuously on the parameter. -/
theorem exists_continuous_apply_eq {F : T → ℝ → ℝ} {l r x : ℝ} (hlr : l ≤ r)
    (hT : ∀ θ ∈ Icc l r, Continuous fun t => F t θ) (hF : ∀ t, ContinuousOn (F t) (Icc l r))
    (hmono : ∀ t, StrictMonoOn (F t) (Icc l r)) (hx : ∀ t, x ∈ Icc (F t l) (F t r)) :
    ∃ θ : C(T, ℝ), ∀ t, θ t ∈ Icc l r ∧ F t (θ t) = x := by
  choose θ hθ hθx using fun t => intermediate_value_Icc hlr (hF t) (hx t)
  refine ⟨⟨θ, OrderTopology.continuous_iff.2 fun c => ?_⟩, fun t => ⟨hθ t, hθx t⟩⟩
  rcases lt_or_ge c l with hl | hl
  · have h1 : θ ⁻¹' Ioi c = univ := eq_univ_of_forall fun t => hl.trans_le (hθ t).1
    have h2 : θ ⁻¹' Iio c = ∅ := eq_empty_of_forall_notMem fun t => (hl.trans_le (hθ t).1).not_gt
    exact ⟨h1 ▸ isOpen_univ, h2 ▸ isOpen_empty⟩
  rcases lt_or_ge r c with hr | hr
  · have h1 : θ ⁻¹' Ioi c = ∅ := eq_empty_of_forall_notMem fun t => ((hθ t).2.trans_lt hr).not_gt
    have h2 : θ ⁻¹' Iio c = univ := eq_univ_of_forall fun t => (hθ t).2.trans_lt hr
    exact ⟨h1 ▸ isOpen_empty, h2 ▸ isOpen_univ⟩
  have h1 : θ ⁻¹' Ioi c = {t | F t c < x} := ext fun t => by
    rw [mem_preimage, mem_Ioi, mem_ofPred_eq, ← hθx t, (hmono t).lt_iff_lt ⟨hl, hr⟩ (hθ t)]
  have h2 : θ ⁻¹' Iio c = {t | x < F t c} := ext fun t => by
    rw [mem_preimage, mem_Iio, mem_ofPred_eq, ← hθx t, (hmono t).lt_iff_lt (hθ t) ⟨hl, hr⟩]
  rw [h1, h2]
  exact ⟨isOpen_lt (hT c ⟨hl, hr⟩) continuous_const, isOpen_lt continuous_const (hT c ⟨hl, hr⟩)⟩

/-- A moving arc of points of the torus with the turns `a t θ` and `-b t θ`, for `-1/2 ≤ θ ≤ 1/2`.
It is symmetric, runs from the corner `(-1/2, 1/2)` to `(1/2, -1/2)`, and avoids the other corners
of the fundamental triangle. -/
structure MovingArc (a b : T → ℝ → ℝ) : Prop where
  /-- The first turn is continuous in time and position. -/
  continuousOn_fst : ContinuousOn (fun x : T × ℝ => a x.1 x.2) (univ ×ˢ Icc (-(1 / 2)) (1 / 2))
  /-- The second turn is continuous in time and position. -/
  continuousOn_snd : ContinuousOn (fun x : T × ℝ => b x.1 x.2) (univ ×ˢ Icc (-(1 / 2)) (1 / 2))
  /-- The first turn does not decrease along the arc. -/
  monotoneOn_fst : ∀ t, MonotoneOn (a t) (Icc (-(1 / 2)) (1 / 2))
  /-- The second turn does not decrease along the arc. -/
  monotoneOn_snd : ∀ t, MonotoneOn (b t) (Icc (-(1 / 2)) (1 / 2))
  /-- The arc has no double points. -/
  injOn : ∀ t, InjOn (fun θ => (a t θ, b t θ)) (Icc (-(1 / 2)) (1 / 2))
  /-- The first turn is odd. -/
  neg_fst : ∀ t θ, a t (-θ) = -a t θ
  /-- The second turn is odd. -/
  neg_snd : ∀ t θ, b t (-θ) = -b t θ
  /-- The first turn is `1/2` at the end of the arc. -/
  half_fst : ∀ t, a t (1 / 2) = 1 / 2
  /-- The second turn is `1/2` at the end of the arc. -/
  half_snd : ∀ t, b t (1 / 2) = 1 / 2
  /-- The arc does not pass the corner at which the first turn is `1/2` and the second one `0`. -/
  pos_snd : ∀ t θ, a t θ = 1 / 2 → 0 < b t θ
  /-- The arc does not pass the corner at which the second turn is `1/2` and the first one `0`. -/
  pos_fst : ∀ t θ, b t θ = 1 / 2 → 0 < a t θ

namespace MovingArc

variable {a b : T → ℝ → ℝ} (h : MovingArc a b)
include h

/-- A combination of the two turns with positive coefficients increases along the arc. -/
theorem strictMonoOn {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (t : T) :
    StrictMonoOn (fun θ => q * a t θ + p * b t θ) (Icc (-(1 / 2)) (1 / 2)) := by
  intro θ hθ η hη hlt
  have h1 := h.monotoneOn_fst t hθ hη hlt.le
  have h2 := h.monotoneOn_snd t hθ hη hlt.le
  rcases h1.lt_or_eq with h3 | h3
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h3 hq) (mul_le_mul_of_nonneg_left h2 hp.le)
  · have h4 : b t θ ≠ b t η := fun h4 => hlt.ne (h.injOn t hθ hη (Prod.ext h3 h4))
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1 hq.le)
      (mul_lt_mul_of_pos_left (h2.lt_of_ne h4) hp)

/-- The start of the arc. -/
theorem neg_half (t : T) : a t (-(1 / 2)) = -(1 / 2) ∧ b t (-(1 / 2)) = -(1 / 2) :=
  ⟨by rw [h.neg_fst, h.half_fst], by rw [h.neg_snd, h.half_snd]⟩

/-- Every line of positive slope through a point of the antidiagonal meets the arc once, at a point
that depends continuously on the parameter. -/
theorem exists_apply_eq {p q x : ℝ} (hp : 0 < p) (hq : 0 < q) (hx : x ∈ Icc (-(1 / 2)) (1 / 2)) :
    ∃ θ : C(T, ℝ), ∀ t, θ t ∈ Icc (-(1 / 2)) (1 / 2) ∧
      q * a t (θ t) + p * b t (θ t) = (p + q) * x := by
  have hc := (h.continuousOn_fst.const_mul q).add (h.continuousOn_snd.const_mul p)
  refine exists_continuous_apply_eq (F := fun t θ => q * a t θ + p * b t θ) (by norm_num)
    (fun θ hθ => hc.comp_continuous (f := fun t => (t, θ)) (by fun_prop) fun t => ⟨mem_univ t, hθ⟩)
    (fun t => hc.comp (f := fun θ => (t, θ)) (by fun_prop) fun θ hθ => ⟨mem_univ t, hθ⟩)
    (h.strictMonoOn hp hq) fun t => ?_
  rw [(h.neg_half t).1, (h.neg_half t).2, h.half_fst, h.half_snd]
  constructor <;> nlinarith [hx.1, hx.2]

/-- The turns along the arc are at most one half. -/
theorem mem_Icc {t : T} {θ : ℝ} (hθ : θ ∈ Icc (-(1 / 2)) (1 / 2)) :
    a t θ ∈ Icc (-(1 / 2)) (1 / 2) ∧ b t θ ∈ Icc (-(1 / 2)) (1 / 2) := by
  have hl : (-(1 / 2) : ℝ) ∈ Icc (-(1 / 2)) (1 / 2) := by constructor <;> norm_num
  have hr : (1 / 2 : ℝ) ∈ Icc (-(1 / 2)) (1 / 2) := by constructor <;> norm_num
  exact ⟨⟨(h.neg_half t).1 ▸ h.monotoneOn_fst t hl hθ hθ.1,
    h.half_fst t ▸ h.monotoneOn_fst t hθ hr hθ.2⟩, (h.neg_half t).2 ▸ h.monotoneOn_snd t hl hθ hθ.1,
    h.half_snd t ▸ h.monotoneOn_snd t hθ hr hθ.2⟩

omit h in
/-- Two turns of the same point of the circle are equal, unless they are those of `-1`. -/
theorem eq_or_of_exp_two_pi_eq {x y : ℝ} (hx : x ∈ Icc (-(1 / 2)) (1 / 2))
    (hy : y ∈ Icc (-(1 / 2)) (1 / 2)) (h : Circle.exp (2 * π * x) = Circle.exp (2 * π * y)) :
    x = y ∨ x = 1 / 2 ∧ y = -(1 / 2) ∨ x = -(1 / 2) ∧ y = 1 / 2 := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 : x = y + m := by
    have := pi_pos
    exact mul_left_cancel₀ (two_pi_pos.ne') (by linear_combination hm)
  have h2 : (-2 : ℝ) < m := by linarith [hx.1, hy.2]
  have h3 : (m : ℝ) < 2 := by linarith [hx.2, hy.1]
  have h4 : -2 < m := by exact_mod_cast h2
  have h5 : m < 2 := by exact_mod_cast h3
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  · right; right
    push_cast at h1
    constructor <;> linarith [hx.1, hy.2]
  · left; simpa using h1
  · right; left
    push_cast at h1
    constructor <;> linarith [hx.2, hy.1]

/-- Two points of the arc agree on the torus only if they are equal or the two ends. -/
theorem eq_or_of_exp_eq {t : T} {θ η : ℝ} (hθ : θ ∈ Icc (-(1 / 2)) (1 / 2))
    (hη : η ∈ Icc (-(1 / 2)) (1 / 2))
    (h1 : Circle.exp (2 * π * a t θ) = Circle.exp (2 * π * a t η))
    (h2 : Circle.exp (2 * π * -b t θ) = Circle.exp (2 * π * -b t η)) :
    a t θ = a t η ∧ b t θ = b t η ∨ a t θ = -(1 / 2) ∧ b t θ = -(1 / 2) ∨
      a t η = -(1 / 2) ∧ b t η = -(1 / 2) := by
  obtain ⟨a1, b1⟩ := h.mem_Icc (t := t) hθ
  obtain ⟨a2, b2⟩ := h.mem_Icc (t := t) hη
  have hneg : ∀ {x : ℝ}, x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) → -x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) :=
    fun hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have p1 := h.pos_snd t
  have p2 := h.pos_fst t
  have n1 : ∀ ζ, a t ζ = -(1 / 2) → b t ζ < 0 := fun ζ hζ => by
    have := p1 (-ζ) (by rw [h.neg_fst, hζ, neg_neg])
    rw [h.neg_snd] at this
    linarith
  have n2 : ∀ ζ, b t ζ = -(1 / 2) → a t ζ < 0 := fun ζ hζ => by
    have := p2 (-ζ) (by rw [h.neg_snd, hζ, neg_neg])
    rw [h.neg_fst] at this
    linarith
  rcases eq_or_of_exp_two_pi_eq a1 a2 h1 with e1 | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rcases eq_or_of_exp_two_pi_eq (hneg b1) (hneg b2) h2 with e3 | ⟨e3, e4⟩ | ⟨e3, e4⟩
    · exact .inl ⟨e1, neg_injective e3⟩
    · linarith [n2 θ (by linarith), p2 η (by linarith)]
    · linarith [p2 θ (by linarith), n2 η (by linarith)]
  · have i1 := p1 θ e1
    have i2 := n1 η e2
    rcases eq_or_of_exp_two_pi_eq (hneg b1) (hneg b2) h2 with e3 | ⟨e3, e4⟩ | ⟨e3, e4⟩
    · linarith
    · linarith
    · exact .inr (.inr ⟨e2, by linarith⟩)
  · have i1 := n1 θ e1
    have i2 := p1 η e2
    rcases eq_or_of_exp_two_pi_eq (hneg b1) (hneg b2) h2 with e3 | ⟨e3, e4⟩ | ⟨e3, e4⟩
    · linarith
    · exact .inr (.inl ⟨e1, by linarith⟩)
    · linarith

/-- **Sliding with the arc.**  The elements over the line `α β = 1` slide along the one-parameter
subgroup to those over the arc. -/
theorem exists_slide {A : Type*} [CommGroup A] {α β : A →* Circle} {E : ℝ → A} {p q : ℝ} {ε : A}
    (hS : SlideData α β E p q ε) : ∃ θ τ : A → C(T, ℝ),
      (∀ χ t, θ χ t ∈ Icc (-(1 / 2)) (1 / 2) ∧ a t (θ χ t) = turn (α χ) + p * τ χ t ∧
        b t (θ χ t) = turn (α χ) - q * τ χ t) ∧
      ∀ t, BijOn (fun χ => χ * E (τ χ t)) {χ | α χ * β χ = 1}
        {χ | ∃ θ ∈ Icc (-(1 / 2)) (1 / 2), α χ = Circle.exp (2 * π * a t θ) ∧
          β χ = Circle.exp (2 * π * -b t θ)} := by
  have hp := hS.left_pos
  have hq := hS.right_pos
  have hx : ∀ z : Circle, turn z ∈ Icc (-(1 / 2)) (1 / 2) := fun z =>
    ⟨(neg_half_lt_turn z).le, turn_le_half z⟩
  choose θ hθ using fun χ => h.exists_apply_eq hp hq (hx (α χ))
  have hc : ∀ χ, Continuous fun t => (a t (θ χ t) - turn (α χ)) / p := fun χ =>
    ((h.continuousOn_fst.comp_continuous (f := fun t => (t, θ χ t)) (by fun_prop)
      fun t => ⟨mem_univ t, (hθ χ t).1⟩).sub continuous_const).div_const p
  have ha : ∀ χ t, a t (θ χ t) = turn (α χ) + p * ((a t (θ χ t) - turn (α χ)) / p) := fun χ t => by
    field_simp
    ring
  have hb : ∀ χ t, b t (θ χ t) = turn (α χ) - q * ((a t (θ χ t) - turn (α χ)) / p) := fun χ t => by
    have := (hθ χ t).2
    field_simp
    linarith
  have hα : ∀ χ t, α (χ * E ((a t (θ χ t) - turn (α χ)) / p)) =
      Circle.exp (2 * π * a t (θ χ t)) := fun χ t => by rw [hS.left_mul, ← ha]
  have hβ : ∀ χ t, α χ * β χ = 1 → β (χ * E ((a t (θ χ t) - turn (α χ)) / p)) =
      Circle.exp (2 * π * -b t (θ χ t)) := fun χ t hχ => by
    have h1 : β χ = Circle.exp (2 * π * -turn (α χ)) := by
      rw [mul_neg, Circle.exp_neg, exp_turn, eq_inv_of_mul_eq_one_right hχ]
    rw [map_mul, hS.right, h1, hb, ← Circle.exp_add]
    congr 1
    ring
  have hpq : 0 < p + q := by positivity
  refine ⟨θ, fun χ => ⟨_, hc χ⟩, fun χ t => ⟨(hθ χ t).1, ha χ t, hb χ t⟩, fun t => ⟨?_, ?_, ?_⟩⟩
  · exact fun χ hχ => ⟨θ χ t, (hθ χ t).1, hα χ t, hβ χ t hχ⟩
  · intro χ hχ ψ hψ e
    have hl : ∀ ζ, ¬(a t (θ ζ t) = -(1 / 2) ∧ b t (θ ζ t) = -(1 / 2)) := fun ζ ⟨e1, e2⟩ => by
      have e3 := (hθ ζ t).2
      rw [e1, e2] at e3
      have e4 : turn (α ζ) = -(1 / 2) := mul_left_cancel₀ hpq.ne' (by linarith)
      exact (neg_half_lt_turn (α ζ)).ne' e4
    have e1 := congrArg α e
    have e2 := congrArg β e
    simp only [ContinuousMap.coe_mk] at e1 e2 e
    rw [hα, hα] at e1
    rw [hβ χ t hχ, hβ ψ t hψ] at e2
    rcases h.eq_or_of_exp_eq (hθ χ t).1 (hθ ψ t).1 e1 e2 with ⟨e3, e4⟩ | e3 | e3
    · have e5 : turn (α χ) = turn (α ψ) := mul_left_cancel₀ hpq.ne' (by
        rw [← (hθ χ t).2, ← (hθ ψ t).2, e3, e4])
      rw [e3, e5] at e
      exact mul_right_cancel e
    · exact (hl χ e3).elim
    · exact (hl ψ e3).elim
  · rintro χ ⟨η, hη, h1, h2⟩
    obtain ⟨x, e1⟩ : ∃ x, (p + q) * x = q * a t η + p * b t η := ⟨_, mul_div_cancel₀ _ hpq.ne'⟩
    obtain ⟨ha', hb'⟩ := h.mem_Icc (t := t) hη
    have hx1 : x ∈ Icc (-(1 / 2)) (1 / 2) := by
      constructor <;> nlinarith [ha'.1, ha'.2, hb'.1, hb'.2]
    set ψ := χ * E (-((a t η - x) / p)) with hψ
    have e2 : α ψ = Circle.exp (2 * π * x) := by
      rw [hψ, map_mul, h1, hS.left, ← Circle.exp_add]
      congr 1
      field_simp
      ring
    have e3 : β ψ = Circle.exp (2 * π * -x) := by
      have : -b t η + q * -((a t η - x) / p) = -x := by
        field_simp
        linarith
      rw [hψ, map_mul, h2, hS.right, ← Circle.exp_add, ← this]
      congr 1
      ring
    have e4 : α ψ * β ψ = 1 := by
      rw [e2, e3, ← Circle.exp_add, ← Circle.exp_zero]
      congr 1
      ring
    refine ⟨ψ, e4, ?_⟩
    have e5 : (a t (θ ψ t) - turn (α ψ)) / p = (a t η - x) / p := by
      have e6 := (hθ ψ t).2
      obtain ⟨ha2, hb2⟩ := h.mem_Icc (t := t) (hθ ψ t).1
      rcases hx1.1.eq_or_lt with hx2 | hx2
      · have e7 : turn (α ψ) = 1 / 2 := by
          rw [e2, ← hx2, mul_neg, Circle.exp_neg, show 2 * π * (1 / 2) = π by ring, exp_pi, inv_neg,
            inv_one, turn_neg_one]
        rw [e7] at e6 ⊢
        have e8 : a t η = x := by nlinarith [ha'.1, hb'.1]
        have e9 : a t (θ ψ t) = 1 / 2 := by nlinarith [ha2.2, hb2.2]
        rw [e8, e9, sub_self, sub_self]
      · have e7 : turn (α ψ) = x := by rw [e2, turn_exp hx2 hx1.2]
        rw [e7, e1] at e6
        rw [e7, (h.strictMonoOn hp hq t).injOn (hθ ψ t).1 hη e6]
    show ψ * E ((a t (θ ψ t) - turn (α ψ)) / p) = χ
    rw [e5, hψ, mul_assoc, ← hS.add, neg_add_cancel, hS.zero, mul_one]

end MovingArc

end ComparisonTheorems.Walker
