import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.InfinityCat.Proofs.CompactFiniteSums
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.CompactSummands
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.EquivalenceOnto

/-!
# Compact half-twisted crystals

Every crystal on the gerbe of square roots of a line has a half-twisted summand.  So a half-twisted
crystal that is compact among the half-twisted ones is compact among all crystals on the gerbe.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.1.

## Main results

* `SatakeTheory.CoarseFunctor.isCardinalCompact_of_halfTwisted`: the statement.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial SSet InfinityCat InfinityFoundations
  DerivedGeometry LanglandsStatement

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {L : StackLine W}

/-- **Compact half-twisted crystals** are compact among all crystals on the gerbe. -/
theorem isCardinalCompact_of_halfTwisted {y : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    (hy : SSet.IsCardinalCompact.{u} Cardinal.aleph0 y) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 y.1 := by
  have hB := Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham
  have hA := isStableCategory_halfTwisted L
  have := hA.quasicategory
  have := hB.quasicategory
  obtain ⟨_, _, _, _, _, -, -⟩ := exists_isTriangulated_hoFunctor _ hA
  obtain ⟨_, _, _, _, _, -, -⟩ := exists_isTriangulated_hoFunctor _ hB
  let E := (hoFunctor.map (halfTwisted L).ι).toFunctor
  obtain ⟨hE, hE'⟩ : E.Full ∧ E.Faithful := OneLabel.full_faithful_fullSubcomplex_ι _
  have : E.Additive := additive_hoFunctor_map.{u, u + 1} hA hB (isCocomplete_halfTwisted L)
    (preservesSmallColimits_halfTwisted_ι L)
  have : HasCoproducts.{u} (hoFunctor.obj (halfTwisted L : SSet.{u + 1})) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_halfTwisted L)
  refine (isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hB
    (Prestack.isCocomplete_qcoh _) _).2 (factorsFiniteSums_map_of_summands E (fun F => ?_)
      ((isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hA
        (isCocomplete_halfTwisted L) y).1 hy))
  obtain ⟨G, r, hG, h⟩ := exists_halfTwisted_summand L F.as.as
  exact ⟨hoObj ⟨G, hG⟩, r, fun H => h H.as.as.1 H.as.as.2⟩

end SatakeTheory.CoarseFunctor
