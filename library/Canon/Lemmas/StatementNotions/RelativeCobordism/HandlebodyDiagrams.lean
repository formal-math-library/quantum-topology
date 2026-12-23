/-
The diagrams of 2-handlebodies.
-/
import Canon.Lemmas.FurtherTheory.Kirby.FixedAdmissible

/-!
# The diagrams of 2-handlebodies

A diagram of a Kirby tangle is the diagram of a 2-handlebody just when it is admissible.  A minimum
and a maximum are such diagrams.

## Main results

* `StatementNotions.exists_tangle_eq_iff`.
-/

open Kirby Kirby.KirbyTangleCat
open FurtherTheory.KirbyArcs

namespace StatementNotions

/-- **The diagrams of 2-handlebodies are the admissible ones.** -/
theorem exists_tangle_eq_iff {s t : ℕ} {D : KirbyDiagram (2 * s) (2 * t)} :
    (∃ f : HandlebodyCat.mk s ⟶ HandlebodyCat.mk t, HandlebodyCat.tangle f = homMk D) ↔
      IsAdmissible D := by
  refine ⟨fun ⟨f, hf⟩ => isAdmissible_of_tangle f hf.symm, fun hD => ?_⟩
  obtain ⟨h₁, h₂⟩ := fixed_of_isAdmissible hD
  exact ⟨HandlebodyCat.ofTangle (homMk D) (by rw [h₂, h₁]), rfl⟩

/-- A maximum is the diagram of a 2-handlebody. -/
theorem exists_tangle_cap : ∃ f : HandlebodyCat.mk 1 ⟶ HandlebodyCat.mk 0,
    HandlebodyCat.tangle f = homMk KirbyDiagram.cap :=
  (exists_tangle_eq_iff (s := 1) (t := 0)).2 <| isAdmissible_iff_paired.2 fun x y =>
    ⟨fun ⟨hy, c, hx⟩ => ⟨⟨[], c, hx, rfl⟩, hy⟩, fun ⟨⟨x', c, hx, e⟩, hy⟩ =>
      ⟨hy, c, by rw [hx, show x' = [] from e]; rfl⟩⟩

/-- A minimum is the diagram of a 2-handlebody. -/
theorem exists_tangle_cup : ∃ f : HandlebodyCat.mk 0 ⟶ HandlebodyCat.mk 1,
    HandlebodyCat.tangle f = homMk KirbyDiagram.cup :=
  (exists_tangle_eq_iff (s := 0) (t := 1)).2 <| isAdmissible_iff_paired.2 fun x y =>
    ⟨fun ⟨hx, c, hy⟩ => ⟨hx, [], c, hy, rfl⟩, fun ⟨hx, y', c, hy, e⟩ =>
      ⟨hx, c, by rw [hy, show y' = [] from e]; rfl⟩⟩

end StatementNotions
