import Canon.Lemmas.StatementNotions.Supercohomology.Loops.Exists

/-!
# The reduced classes of the Witt space

Supercohomology modulo the point consists of the reduced classes of degree four of the Witt space
over `sVect` whose anomaly is trivial.

## Main results

* `StatementNotions.exists_delooping_modPoint`: the classification, without a hypothesis.
-/

open CategoryTheory Opposite HigherFusion FurtherProofs
open FurtherProofs.ActionSimplex (exists_functor_mod_anodyneExtensions)

namespace StatementNotions

open Delooping in
/-- **Supercohomology modulo the point consists of the reduced classes with a trivial anomaly**,
naturally in the finite supergroup.  The reduced classes are the pairs of Definition V.1
(johnson-freyd-classification-topological-orders, p. 24).  The elements of `h` are the classes of
maps to a Kan complex `K` equivalent to the Witt space over `sVect`, and `W` is a superspace of
degree five for `h`.  The sum of the `h` found here is not the tensor product over `sVect`; the
bijection is there for every such `h` and every delooping of it, by
`StatementNotions.Delooping.exists_equiv_anomalyFreeClass`. -/
theorem exists_delooping_modPoint :
    ∃ (K : Superspace.{1}) (_ : SSet.KanComplex K.X) (h : Superspace.{0}ᵒᵖ ⥤ AddCommGrpCat.{1})
      (W : Delooping h) (r : ∀ S, h.obj (op (classifyingSuperspace S)) →+ SupercohomologyModPoint S)
      (b : ∀ S, SupercohomologyModPoint S ≃ W.AnomalyFreeClass S),
      (witt ℂ).AreEquivalent K ∧
      Nonempty (h ⋙ forget AddCommGrpCat ≅ Superspace.lift.op ⋙ mapClasses K) ∧
      (∀ S, Function.Surjective (r S)) ∧
      (∀ S a, (b S (r S a)).1 = W.toReduced a) ∧
      ∀ {S T : FiniteSupergroup.{0}} (φ : FiniteSupergroup.Hom S T) ω,
        (b S (SupercohomologyModPoint.pullback φ ω)).1 = ReducedClass.pullback W φ (b T ω).1 := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_mod_anodyneExtensions BZTwo.{1}.X
  have := hR (witt ℂ)
  have hK : (witt ℂ).AreEquivalent (R.obj (witt ℂ)) :=
    .rel _ _ ⟨η.app (witt ℂ), .of_anodyneExtensions (hη (witt ℂ))⟩
  obtain ⟨h, ⟨i⟩, ⟨W⟩⟩ := exists_delooping hK
  obtain ⟨r, b, H⟩ := W.exists_equiv_anomalyFreeClass i hK
  exact ⟨_, this, h, W, r, b, hK, ⟨i⟩, H⟩

end StatementNotions
