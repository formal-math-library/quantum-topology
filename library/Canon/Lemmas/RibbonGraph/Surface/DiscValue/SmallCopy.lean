/-
A boundary with a small copy of another one beside it, for the value of skein relations over the
square.
-/
import Canon.Lemmas.RibbonGraph.Surface.LevelStack
import Canon.Lemmas.RibbonGraph.Surface.Boundary
import Canon.Lemmas.RibbonGraph.StackLaws

/-!
# Small copies of boundaries

A boundary over the square and a small copy of another one, shrunk twice as much in the second
direction as in the first and placed away from its points, form a boundary. Its segments are
those of the boundary and the shrunk columns over the other one.

## Main statements

* `RibbonGraphB.Boundary.exists_union_smallCopy`
-/

open CategoryTheory Set TopologicalSpace
open scoped Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C]

/-- The union of a boundary with a small copy of another one, away from its points. -/
theorem Boundary.exists_union_smallCopy (Q X : Boundary C) {c : ℝ × ℝ} {σ : ℝ} (hσ : 0 < σ)
    (h1 : c.1 ∈ Icc σ (1 - σ)) (h2 : c.2 ∈ Icc (σ / 2) (1 - σ / 2))
    (hQ : ∀ a ∈ Q.pts, ¬(|a.1.1 - c.1| < σ ∧ |a.1.2 - c.2| < σ / 2)) :
    ∃ A : Boundary C,
      A.pts = Q.pts ∪ (fun a => ((c.1 + 2 * σ * (a.1.1 - 1 / 2), c.2 + σ * (a.1.2 - 1 / 2)),
        (2 * σ * a.2.1.1, σ * a.2.1.2), a.2.2)) '' X.pts ∧
      ∀ z, z ∈ (A.toSurface.segments (Icc 0 1)).1 ↔ z ∈ (Q.toSurface.segments (Icc 0 1)).1 ∨
        z.1.2 ∈ Icc (0 : ℝ) 1 ∧ ∃ d ∈ X.column,
          (((c.1 + 2 * σ * (d.1.1 - 1 / 2), c.2 + σ * (d.1.2.1 - 1 / 2)), z.1.2),
            (2 * σ * d.2.1.1, σ * d.2.1.2.1, σ * d.2.1.2.2),
            (2 * σ * d.2.2.1.1, σ * d.2.2.1.2.1, σ * d.2.2.1.2.2), d.2.2.2) = z := by
  set f := fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool =>
    ((c.1 + 2 * σ * (a.1.1 - 1 / 2), c.2 + σ * (a.1.2 - 1 / 2)),
      (2 * σ * a.2.1.1, σ * a.2.1.2), a.2.2) with hf
  have hbox : ∀ a ∈ X.pts, |(f a).1.1 - c.1| < σ ∧ |(f a).1.2 - c.2| < σ / 2 := fun a ha => by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := X.mem_openSquare a ha
    simp only [hf, add_sub_cancel_left, abs_lt]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  have hne : ∀ a ∈ Q.pts, ∀ b ∈ X.pts, a.1 ≠ (f b).1 := fun a ha b hb e => hQ a ha (e ▸ hbox b hb)
  refine ⟨{ pts := Q.pts ∪ f '' X.pts
            finite := Q.finite.union (X.finite.image f)
            mem_openSquare := ?_
            framing_ne_zero := ?_
            position_injective := ?_ }, rfl, fun z => ?_⟩
  · rintro _ (ha | ⟨a, ha, rfl⟩)
    · exact Q.mem_openSquare _ ha
    · obtain ⟨e1, e2⟩ := hbox a ha
      rw [abs_lt] at e1 e2
      exact ⟨⟨by linarith [h1.1, e1.1], by linarith [h1.2, e1.2]⟩,
        by linarith [h2.1, e2.1], by linarith [h2.2, e2.2]⟩
  · rintro _ (ha | ⟨a, ha, rfl⟩)
    · exact Q.framing_ne_zero _ ha
    · intro e
      simp only [hf, Prod.mk_eq_zero, mul_eq_zero, hσ.ne', false_or, two_ne_zero] at e
      exact X.framing_ne_zero a ha (Prod.ext e.1 e.2)
  · rintro _ (ha | ⟨a, ha, rfl⟩) _ (hb | ⟨b, hb, rfl⟩) e
    · exact Q.position_injective _ ha _ hb e
    · exact absurd e (hne _ ha b hb)
    · exact absurd e.symm (hne _ hb a ha)
    · have e' := e
      simp only [hf, Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, sub_left_inj, hσ.ne',
        or_false, (mul_pos two_pos hσ).ne'] at e'
      rw [X.position_injective a ha b hb (Prod.ext e'.1 e'.2)]
  · constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, τ, hτ, x, hx, y, hy, w, rfl⟩
      rcases ha with ha | ⟨a, ha, rfl⟩
      · exact Or.inl ⟨_, ⟨a, ha, rfl⟩, τ, hτ, x, hx, y, hy, w, rfl⟩
      · refine Or.inr ⟨hτ, ((a.1.1, a.1.2, τ), (0, 0, x / σ * outward a.2.2.2),
          (y * a.2.1.1, y * a.2.1.2, w / σ), a.2.2.1),
          ⟨a, ha, x / σ, div_pos hx hσ, y, hy, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
        simp only [hf, Prod.mk.injEq, mul_zero, true_and, and_true]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
    · rintro (⟨_, ⟨a, ha, rfl⟩, hrest⟩ | ⟨hτ, d, ⟨a, ha, x, hx, y, hy, e1, e2, e3, e4, e5, e6, e7,
        e8⟩, hz⟩)
      · exact ⟨_, ⟨a, Or.inl ha, rfl⟩, hrest⟩
      · refine ⟨_, ⟨f a, Or.inr ⟨a, ha, rfl⟩, rfl⟩, z.1.2, hτ, σ * x, mul_pos hσ hx, y, hy,
          σ * d.2.2.1.2.2, ?_⟩
        conv_lhs => rw [← hz]
        simp only [hf, e1, e2, e3, e4, e5, e6, e7, e8, Prod.mk.injEq, mul_zero, true_and,
          and_true]
        refine ⟨?_, ?_, ?_⟩ <;> ring

end RibbonGraphB

end
