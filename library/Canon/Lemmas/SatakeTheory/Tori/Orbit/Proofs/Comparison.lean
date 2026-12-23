import Canon.Lemmas.SatakeTheory.Tori.Orbit.Colours
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.ThroughImage

/-!
# Comparison of two families by the orbits of objects

Two families over the operators without scalar colours, with the same colours, are embedded in the
sections of colours by the orbits of objects.  If the second embedding is fully faithful over each
operator and has the values of the first one, there is a map from the first family to the second
one.  It keeps the coCartesian edges that the first embedding keeps.

## Main results

* `SatakeTheory.ColourEmbedding.exists_comparison`
-/

universe v w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
  LanglandsStatement

namespace SatakeTheory.ColourEmbedding

variable {A B R : SSet.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {qA : A ⟶ nerve PlainOperator.{w}} {qB : B ⟶ nerve PlainOperator.{w}} {colA : A ⟶ R}
  {colB : B ⟶ R} (YA : ColourEmbedding qA r colA) (YB : ColourEmbedding qB r colB)

/-- **The map between two families that are compared by the orbits of objects.** -/
theorem exists_comparison (hr : IsCoCartesianFibration r) (hB : IsCoCartesianFibration qB)
    (hYB : ∀ e, IsCoCartesianEdge qB e →
      IsCoCartesianEdge (SectionFamily.proj _ _) (YB.map.app _ e))
    (hff : ∀ s, InfinityCat.IsFullyFaithful (fibreMap YB.map YB.map_proj s))
    (him : ∀ x, YA.map.app _ x ∈ fibrewiseImage (SectionFamily.proj _ _) YB.map) :
    ∃ Φ : A ⟶ B, Φ ≫ qB = qA ∧
      AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ YB.map) YA.map ∧
      ∀ e, IsCoCartesianEdge (SectionFamily.proj _ _) (YA.map.app _ e) →
        IsCoCartesianEdge qB (Φ.app _ e) := by
  have hF := SectionFamily.isCoCartesianFibration_proj (π := LabelledOperator.proj)
    (.of_isPullback (IsPullback.of_hasPullback r (nerveMap LabelledOperator.colours)) hr)
  exact Tori.exists_map_through_fibrewiseImage (a := YA.map) YB.map_proj hF hB hYB hff
    (isIsofibration_of_isCoCartesianFibration hB) YB.map_proj (Category.comp_id _) him

end SatakeTheory.ColourEmbedding
