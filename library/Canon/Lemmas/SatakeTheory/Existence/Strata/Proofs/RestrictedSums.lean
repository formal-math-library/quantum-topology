import Canon.Lemmas.SatakeTheory.Existence.Proofs.SheafTuples
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LabelledStrata

/-!
# Restrictions to loci preserve coproducts

Let restriction along maps of operations be, for a space over the operations, restriction to loci of
labelled points.  Then transport of sheaves along an operator that restricts one colour preserves
small coproducts.

## Main results

* `SatakeTheory.preservesCoproducts_sheafTransport`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  {hV : leftFibrations (lift ω a)} {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  (S : LabelledSpace X hV) [InnerFibration (sheafFamily.proj ω a)]
  (hq : IsCoCartesianFibration (sheafFamily.proj ω a)) {Y Z : FactorisationOperad.{u + 1}}
  {f : Y ⟶ Z} {r : Fin Y.index.card} {R C : Setoid (Y.colour r).Label}

include S in
/-- **Transport along a restriction of one colour preserves small coproducts.** -/
theorem preservesCoproducts_sheafTransport (hf : RestrictsTo f r R C) (Λ : Type u) :
    PreservesColimitsOfShape (Discrete Λ) (sheafTransport hq f) := by
  obtain ⟨G, hG, -, ⟨e⟩⟩ := exists_functor_restrict S hq hf
  have : Quasicategory (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  have := (Prestack.isStableCategory_qcoh (colourPrestack hV Y r)).quasicategory
  have := (Prestack.isStableCategory_qcoh
    ((S.labels (LocalHecke.colourIdentity Y r)).part R C (S.map _))).quasicategory
  have h₁ : PreservesColimitsOfShape (Discrete Λ) (colourSheafHo hV Y r) :=
    DiscreteDiagram.preservesCoproducts.{u, u + 1} _ (isCocomplete_fibre_sheafFamily hV _)
      (fun S hS => (preservesSmallColimits_iff _).1 (preservesSmallColimits_colourSheaf hV Y r) _
        fun _ => hS) Λ
  have h₂ : PreservesColimitsOfShape (Discrete Λ) (locusRestriction S r R C) :=
    DiscreteDiagram.preservesCoproducts.{u, u + 1} _ (Prestack.isCocomplete_qcoh _)
      (fun S hS => (preservesSmallColimits_iff _).1
        (Prestack.preservesSmallColimits_underlyingPullback_field _) _ fun _ => hS) Λ
  exact preservesColimitsOfShape_of_natIso (Functor.isoWhiskerRight e.symm G.inv ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ G.asEquivalence.unitIso.symm ≪≫
      Functor.rightUnitor _)

end SatakeTheory

end
