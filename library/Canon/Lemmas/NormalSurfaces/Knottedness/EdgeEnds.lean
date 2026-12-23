/-
The ends of the edges of a complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.DiscLinks
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeClasses

/-!
# The two ends of an edge

The darts with their tails at one end of an edge make one class of `endSetoid`. Reversing carries
one end to the other, every edge has just these two classes, and they differ.

## Main results

* `PatternedComplex.endSetoid_or_flip`: an edge has at most two ends.
* `PatternedComplex.not_endSetoid_flip_self`: they differ.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- Reversing carries one end to the other. -/
theorem endSetoid_flip {x y : Fin C.size} (h : C.endSetoid x y) :
    C.endSetoid (C.flip x) (C.flip y) := by
  induction h with
  | rel x y h =>
    obtain ⟨hk, rfl⟩ := h
    refine Relation.EqvGen.symm _ _ (.rel _ _ ⟨?_, ?_⟩)
    · rw [C.flip_flip, C.kind_glue, hk]
    · rw [C.flip_flip, C.glue_glue]
  | refl => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- Two ends of one edge are on it. -/
theorem circleSetoid_of_endSetoid {x y : Fin C.size} (h : C.endSetoid x y) :
    circleSetoid C.flip C.glue x y :=
  Setoid.eqvGen_le (s := circleSetoid C.flip C.glue) (fun a b e => by
    rw [e.2]
    exact Setoid.trans' _ (circleSetoid_right _ _ a) (circleSetoid_left _ _ _)) h

/-- **An edge has at most two ends.** -/
theorem endSetoid_or_flip {x y : Fin C.size} (h : circleSetoid C.flip C.glue x y) :
    C.endSetoid x y ∨ C.endSetoid (C.flip x) y := by
  have key : ∀ a b : Fin C.size, circleSetoid C.flip C.glue a b →
      (C.endSetoid a b ∨ C.endSetoid (C.flip a) b) ∧
        (C.endSetoid b a ∨ C.endSetoid (C.flip b) a) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact ⟨.inr (Setoid.refl' _ _), .inr (by rw [C.flip_flip])⟩
      · by_cases hk : C.kind a = .glued
        · refine ⟨.inr (Setoid.symm' _ (.rel _ _ ⟨(C.kind_glue a).trans hk, by rw [C.glue_glue]⟩)),
            .inr (Setoid.symm' _ (.rel _ _ ⟨hk, rfl⟩))⟩
        · rw [C.glue_eq_self hk]
          exact ⟨.inl (Setoid.refl' _ _), .inl (Setoid.refl' _ _)⟩
    | refl => exact ⟨.inl (Setoid.refl' _ _), .inl (Setoid.refl' _ _)⟩
    | symm _ _ _ ih => exact ih.symm
    | trans a b c _ _ ih ih' =>
      have step : ∀ u v w, (C.endSetoid u v ∨ C.endSetoid (C.flip u) v) →
          (C.endSetoid v w ∨ C.endSetoid (C.flip v) w) →
          C.endSetoid u w ∨ C.endSetoid (C.flip u) w := by
        rintro u v w (h₁ | h₁) (h₂ | h₂)
        · exact .inl (Setoid.trans' _ h₁ h₂)
        · exact .inr (Setoid.trans' _ (endSetoid_flip h₁) h₂)
        · exact .inr (Setoid.trans' _ h₁ h₂)
        · refine .inl (Setoid.trans' _ ?_ h₂)
          have := endSetoid_flip h₁
          rwa [C.flip_flip] at this
      exact ⟨step a b c ih.1 ih'.1, step c b a ih'.2 ih.2⟩
  exact (key x y h).1

/-- The two ends of an edge differ. -/
theorem not_endSetoid_flip_self (x : Fin C.size) : ¬ C.endSetoid x (C.flip x) := by
  obtain ⟨ε, hf, hg⟩ := exists_alternating C.flip_flip C.flip_ne C.glue_glue
  intro h
  have : ε x = ε (C.flip x) :=
    Setoid.eqvGen_le (s := Setoid.ker ε) (fun a b e => by
      show ε a = ε b
      rw [e.2, hf, hg a ((C.glue_ne_iff a).2 e.1), Bool.not_not]) h
  rw [hf] at this
  cases hx : ε x <;> simp [hx] at this

end NormalSurfaces.Knottedness.PatternedComplex
