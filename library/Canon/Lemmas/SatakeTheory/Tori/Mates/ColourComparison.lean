import Canon.Lemmas.SatakeTheory.Tori.Mates.CounitWords
import Canon.Lemmas.SatakeTheory.Tori.Mates.KeptColours
import Canon.Lemmas.SatakeTheory.Tori.Mates.TransportFactor

/-!
# The values of colours as a functor that commutes with the action of colours

An embedding of the module colour in the sections of colours sends a colour to its value at the
universal module.  This keeps the other colours and coCartesian arrows.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main definitions and results

* `SatakeTheory.ColourEmbedding.exists_orbitIso`: the other colours are kept.
* `SatakeTheory.ColourEmbedding.orbitHom`: the functor.
-/

universe w

open CategoryTheory Functor SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  Limits InfinityCat LanglandsStatement LanglandsTheory SegalAction
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp_indexFunctor fibreHoAt)
open InfinityCat.MapEdge (component)

noncomputable section

namespace SatakeTheory.ColourEmbedding

open LabelledOperator

variable {E R : SSet.{w}} {q : E ⟶ nerve PlainOperator.{w}} {r : R ⟶ nerve FactorisationOperad.{w}}
  {col : E ⟶ R} (Y : ColourEmbedding q r col) (hq : IsCoCartesianFibration q)
  (hr : IsCoCartesianFibration r) (hcol : col ≫ r = q ≫ nerveMap PlainOperator.colours)

include hq hr in
/-- The values of colours keep the other colours and coCartesian arrows, on homotopy categories. -/
theorem exists_orbitIso :
    ∃ i : mapHo Y.orbit ⋙ mapHo (moduleColours hcol) ≅ mapHo Y.keptMap,
      (∀ x, (indexFunctor (pullback.snd r (nerveMap (relabel ⋙ PlainOperator.colours)))).IsHomLift
        (𝟙 ((indexFunctor (pullback.snd r (nerveMap (relabel ⋙ PlainOperator.colours)))).obj
          ((mapHo Y.keptMap).obj x))) (i.hom.app x)) ∧
        ∀ {S T : LabelledOperator.{w}} (f : S ⟶ T)
          {x y : ((truncation 2).obj (newColours r)).HomotopyCategory} (φ : x ⟶ y),
            (mapHo Y.keptMap ⋙ indexFunctor (pullback.snd _ _)).IsStronglyCocartesian f φ →
              (mapHo (moduleColours hcol) ⋙ indexFunctor (pullback.snd _ _)).IsStronglyCocartesian f
                ((mapHo Y.orbit).map φ) := by
  have hC : IsCoCartesianFibration
      (pullback.snd r (nerveMap (relabel.{w} ⋙ PlainOperator.colours))) :=
    .of_isPullback (.of_hasPullback _ _) hr
  have hM : IsCoCartesianFibration (Y.keptMap ≫
      pullback.snd r (nerveMap (relabel.{w} ⋙ PlainOperator.colours))) := by
    rw [Y.keptMap_comp]
    exact .of_isPullback (.of_hasPullback _ _) hr
  have hN : IsCoCartesianFibration (moduleColours hcol ≫
      pullback.snd r (nerveMap (relabel.{w} ⋙ PlainOperator.colours))) := by
    rw [moduleColours_comp]
    exact .of_isPullback (.of_hasPullback _ _) hq
  obtain ⟨⟨L, i, hi, hc⟩, (rfl : L = _)⟩ := exists_linearHom hC hM hN Y.orbit
    (areNaturallyEquivalentOver_of_isPullback (.of_hasPullback _ _) hr
      (by rw [Category.assoc, moduleColours_comp, Y.keptMap_comp, Y.orbit_comp])
      (by
        have h₁ : moduleColours hcol ≫ pullback.fst _ _ = pullback.fst _ _ ≫ col :=
          pullback.lift_fst _ _ _
        have h₂ : Y.keptMap ≫ pullback.fst _ _ = Y.kept := pullback.lift_fst _ _ _
        rw [Category.assoc, h₁, h₂]
        exact Y.orbit_kept))
    (by
      rw [Y.keptMap_comp, moduleColours_comp]
      exact fun _ => Y.isCoCartesianEdge_orbit)
  exact ⟨i, hi, hc⟩

/-- **The values of colours**, as a functor that commutes with the action of colours. -/
def orbitHom :
    LinearHom (indexFunctor (pullback.snd r (nerveMap (relabel ⋙ PlainOperator.colours))))
      (mapHo Y.keptMap) (mapHo (moduleColours hcol)) where
  toFunctor := mapHo Y.orbit
  overIso := (Y.exists_orbitIso hq hr hcol).choose
  isHomLift_overIso := (Y.exists_orbitIso hq hr hcol).choose_spec.1
  map_cocartesian := (Y.exists_orbitIso hq hr hcol).choose_spec.2

end SatakeTheory.ColourEmbedding
