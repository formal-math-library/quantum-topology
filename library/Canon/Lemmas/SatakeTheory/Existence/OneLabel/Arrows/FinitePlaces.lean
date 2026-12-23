import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.PlacedNodes

/-!
# Finitely many operations between placed steps

There are finitely many sequences of places, at most one operator between two of them, and finitely
many operations between placed steps.

## Main results

* `SatakeTheory.PlacedSteps.subsingleton_hom`
-/

noncomputable section

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory.PlacedSteps

variable {n : ℕ}

/-- There is at most one operator between two sequences of places. -/
instance subsingleton_hom {c d : PlacedSteps.{w} n} : Subsingleton (c ⟶ d) where
  allEq f g := by
    have h (a : Fin c.size) (b : Fin d.size) : f.1.index a = some b ↔ g.1.index a = some b :=
      (f.2.index_iff a b).trans (g.2.index_iff a b).symm
    exact Subtype.ext (Hom.ext_of (funext fun a : Fin c.size => Option.ext (h a))
      (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _) fun b j a a' =>
        (f.2.before_iff b j a a').trans ((and_congr (h a b) (and_congr_left' (h a' b))).trans
          (g.2.before_iff b j a a').symm))

/-- There are finitely many sequences of places. -/
instance : Finite (PlacedSteps.{w} n) := by
  refine Finite.of_surjective (α := (s : Fin (n + 1)) × (Fin (s + 1) ↪o Fin (n + 1)))
    (fun c => ⟨c.1, c.2⟩) fun c => ⟨⟨⟨c.size, ?_⟩, c.place⟩, rfl⟩
  simpa using Fintype.card_le_of_injective c.place c.place.injective

/-- There are finitely many operations between placed steps. -/
instance : Finite (PlacedOperation.{w} n) := by
  refine Finite.of_injective (β := (c : PlacedSteps.{w} n) × (d : PlacedSteps.{w} n) × Fin d.size)
    (fun o => ⟨o.src, o.tgt, o.root⟩) ?_
  rintro ⟨c, d, f, r⟩ ⟨c', d', f', r'⟩ h
  cases h
  obtain rfl := Subsingleton.elim f f'
  rfl

end SatakeTheory.PlacedSteps

end
