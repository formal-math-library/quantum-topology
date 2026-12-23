/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Lemmas.Supplements.CobordismAction.LiftComposition
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.TargetInvariance

/-!
# Homotopy invariance of spaces of lifts

A commutative square of diagrams of Kan complexes whose horizontal maps are levelwise weak homotopy
equivalences induces weak homotopy equivalences of spaces of lifts.

## Main result

* `Supplements.isWeakEquivalence_liftSpace_postcomp`
-/

universe u

open CategoryTheory Simplicial HigherCat FurtherTheorems.TangleHypothesis

namespace Supplements

variable {K : Type} [SmallCategory K] {E D E' D' S A B : K ⥤ SSet.{u}} {p : E ⟶ D} {p' : E' ⟶ D'}

/-- **Spaces of lifts are homotopy invariant** in the map of diagrams of Kan complexes lifted
along. -/
theorem isWeakEquivalence_liftSpace_postcomp (hE : ∀ k, SSet.KanComplex (E.obj k))
    (hD : ∀ k, SSet.KanComplex (D.obj k)) (hE' : ∀ k, SSet.KanComplex (E'.obj k))
    (hD' : ∀ k, SSet.KanComplex (D'.obj k)) {e : E ⟶ E'} (he : ∀ k, IsWeakEquivalence (e.app k))
    {d : D ⟶ D'} (hd : ∀ k, IsWeakEquivalence (d.app k)) (h : p ≫ d = e ≫ p') (i : S ⟶ A)
    (r : A ⟶ B) {z : (coherentNat B E) _⦋0⦌} {z' : (coherentNat B E') _⦋0⦌}
    (hz : (coherentNat.postcomp B e).app _ z = z') :
    IsWeakEquivalence (liftSpace.postcomp e d h i r hz) := by
  have (X : K ⥤ SSet.{u}) := Bridge.kanComplex_coherentNat X hE
  have (X : K ⥤ SSet.{u}) := Bridge.kanComplex_coherentNat X hD
  have (X : K ⥤ SSet.{u}) := Bridge.kanComplex_coherentNat X hE'
  have (X : K ⥤ SSet.{u}) := Bridge.kanComplex_coherentNat X hD'
  have := kanComplex_hoPullback (coherentNat.postcomp S p) (coherentNat.precomp i D)
  have := kanComplex_hoPullback (coherentNat.postcomp S p') (coherentNat.precomp i D')
  have := kanComplex_stdSimplex_zero.{u}
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_postcomp A e he hE hE') (isWeakEquivalence_id _)
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (isWeakEquivalence_postcomp S e he hE hE') (isWeakEquivalence_postcomp A d hd hD hD')
      (isWeakEquivalence_postcomp S d hd hD hD') _ _) _ _

end Supplements
