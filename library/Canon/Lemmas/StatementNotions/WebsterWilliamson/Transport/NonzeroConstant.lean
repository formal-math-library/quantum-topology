import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BraidChart
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.RankOneSequences
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SystemEquivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Constant

/-!
# The constant sheaf of a closed braid is not zero

## Main results

* `WebsterWilliamson.Weil.not_isZero_constantSystem`
-/

namespace WebsterWilliamson.Weil

open CategoryTheory Limits Opposite QuotientStack StatementNotions.WebsterWilliamson

/-- The constant sheaf of rank one on the quotient stack of a closed braid is not zero. -/
theorem not_isZero_constantSystem {k : Type} [Field k] [Fintype k] {F : Type} [Field F]
    [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] [Nontrivial R] {n : ℕ}
    {w : List (Fin (n - 1) × Bool)} (u : Rˣ) :
    ¬ IsZero (constantSystem (braidStack w k) F (scalarAut (constantValues R) u)) := by
  intro h
  obtain ⟨p, -, -, -, -, hp⟩ := braidStack.exists_chart (w := w) (k := k) (F := F) ∅ 0
  obtain ⟨x, hx⟩ : (p.locus (∅ : Set (SemiInvariant (braidStack w k)))).Nonempty := by
    simpa using (hp ∅ subset_rfl).nonempty
  let T := toSystem (braidStack w k) F R
  have h₁ : IsZero (locallyConstantSheaf F (S := braidStack w k) (constantValues R)
      (scalarAut _ u) ∅) :=
    (T.inv.map_isZero (h.of_iso (toSystemConstantIso _))).of_iso (T.asEquivalence.unitIso.app _)
  have h₂ : IsZero (ModuleCat.of R
      (LocallyConstant (p.locus (∅ : Set (SemiInvariant (braidStack w k)))) R)) :=
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op p)).map_isZero h₁
  have := ModuleCat.subsingleton_of_isZero h₂
  exact one_ne_zero (congrArg (fun f : LocallyConstant
    (p.locus (∅ : Set (SemiInvariant (braidStack w k)))) R ↦ f ⟨x, hx⟩) (this.elim 1 0))

end WebsterWilliamson.Weil
