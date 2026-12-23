/-
The left-right reflection of a crossingless pairing is crossingless.
-/
import Canon.Lemmas.TemperleyLieb.Ops

/-!
# Planarity of the left-right reflection

Reversing the order of the points on the bottom edge and on the top edge of a strip reverses the
order of the points along the boundary, up to a rotation (`boundaryPos_map_rev`). Hence the
reflection of a crossingless pairing is crossingless (`IsDiagram.mirror`).
-/

namespace TemperleyLiebB

variable {m n : ℕ}

/-- The positions along the boundary of a point and of its left-right reflection: they add up
to `m - 1` for a bottom point and to `2 * m + n - 1` for a top point. -/
theorem boundaryPos_map_rev (x : Fin m ⊕ Fin n) :
    (boundaryPos x < m ∧ boundaryPos (Sum.map Fin.rev Fin.rev x) + boundaryPos x + 1 = m) ∨
      (m ≤ boundaryPos x ∧
        boundaryPos (Sum.map Fin.rev Fin.rev x) + boundaryPos x + 1 = 2 * m + n) := by
  rcases x with i | j
  · left
    simp only [Sum.map_inl, boundaryPos, Fin.val_rev]
    omega
  · right
    simp only [Sum.map_inr, boundaryPos, Fin.val_rev]
    omega

/-- The left-right reflection of a crossingless pairing is crossingless. -/
theorem IsDiagram.mirror {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsDiagram f) :
    IsDiagram fun x => Sum.map Fin.rev Fin.rev (f (Sum.map Fin.rev Fin.rev x)) := by
  obtain ⟨h1, h2, h3⟩ := hf
  have hr : ∀ x : Fin m ⊕ Fin n, Sum.map Fin.rev Fin.rev (Sum.map Fin.rev Fin.rev x) = x := by
    rintro (i | j) <;> simp
  refine ⟨fun x => ?_, fun x hx => ?_, fun x y hxy hyx hxx => ?_⟩
  · simp only [hr, h1]
  · exact h2 (Sum.map Fin.rev Fin.rev x) (by rw [← hr (f _)]; exact congrArg _ hx)
  · beta_reduce at hyx hxx
    -- the four points before reflection
    set x₀ := Sum.map Fin.rev Fin.rev x with hx₀
    set y₀ := Sum.map Fin.rev Fin.rev y with hy₀
    have p1 := boundaryPos_map_rev x₀
    have p2 := boundaryPos_map_rev y₀
    have p3 := boundaryPos_map_rev (f x₀)
    have p4 := boundaryPos_map_rev (f y₀)
    rw [hx₀, hr] at p1
    rw [hy₀, hr] at p2
    rw [← hx₀] at p1
    rw [← hy₀] at p2
    have q2 := h3 y₀ x₀
    have q3 := h3 (f x₀) y₀
    have q4 := h3 x₀ (f y₀)
    have q8 := h3 (f y₀) (f x₀)
    rw [h1] at q3 q8
    rw [h1] at q4 q8
    have b1 := boundaryPos_lt x₀
    have b2 := boundaryPos_lt y₀
    have b3 := boundaryPos_lt (f x₀)
    have b4 := boundaryPos_lt (f y₀)
    rcases p1 with ⟨l1, e1⟩ | ⟨l1, e1⟩ <;> rcases p2 with ⟨l2, e2⟩ | ⟨l2, e2⟩ <;>
    rcases p3 with ⟨l3, e3⟩ | ⟨l3, e3⟩ <;> rcases p4 with ⟨l4, e4⟩ | ⟨l4, e4⟩ <;>
    first
      | omega
      | exact q8 (by omega) (by omega) (by omega)
      | exact q4 (by omega) (by omega) (by omega)
      | exact q2 (by omega) (by omega) (by omega)
      | exact q3 (by omega) (by omega) (by omega)

end TemperleyLiebB
