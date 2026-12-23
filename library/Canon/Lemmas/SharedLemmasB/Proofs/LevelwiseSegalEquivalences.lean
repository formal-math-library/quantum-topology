import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal
import Canon.HigherCat.InftyNCat
import Canon.Lemmas.FoundationalLemmas.OmegaExamples.SingularWeakEquivalence
import Canon.Lemmas.Topology.DeltaGeneratedWeakEquiv
import Canon.Models.FurtherNotions.RealizationWeakEquivalence

/-!
# Levelwise weak equivalences in topological spaces and in simplicial sets

An `n`-fold simplicial space has either topological spaces or simplicial sets as its levels, and
both kinds have a class of levelwise weak homotopy equivalences. Geometric realisation turns one
kind of levels into the other, the singular complex goes back, and both functors keep and detect
the levelwise weak homotopy equivalences.

## Main definitions

* `SharedLemmasB.realisedLevels n`, `SharedLemmasB.singularLevels n`: the two functors, level by level.

## Main results

* `SharedLemmasB.levelwiseWeakEquivalences_realisedLevels_iff`: the classes agree along realisation.
* `SharedLemmasB.levelwiseWeakEquivalences_singularLevels_iff`: they agree along singular complexes.
-/

universe u

open CategoryTheory Opposite HigherCat DeltaGeneratedQuillen

namespace SharedLemmasB

/-- A map of spaces is a weak homotopy equivalence exactly when the map of the Δ-generated
replacements is one. -/
theorem weakHomotopyEquivalences_toDeltaGenerated_iff {X Y : TopCat.{u}} (f : X ⟶ Y) :
    DeltaGenerated.weakHomotopyEquivalences (TopCat.toDeltaGenerated.map f) ↔
      f.hom.IsWeakHomotopyEquiv := by
  have hX := DeltaGeneratedSpace.isWeakHomotopyEquiv_counitMap (Y := X)
  have hY := DeltaGeneratedSpace.isWeakHomotopyEquiv_counitMap (Y := Y)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h₁ : IsPiBijective (f.hom.comp (DeltaGeneratedSpace.counitMap X)) :=
      isPiBijective_comp (f := (TopCat.toDeltaGenerated.map f).hom.hom) h hY
    exact isPiBijective_of_precomp hX h₁
  · have h₁ : IsPiBijective (f.hom.comp (DeltaGeneratedSpace.counitMap X)) :=
      isPiBijective_comp hX h
    exact isPiBijective_of_postcomp (f := (TopCat.toDeltaGenerated.map f).hom.hom) hY h₁

variable (n : ℕ)

/-- The geometric realisations of the levels of an `n`-fold simplicial space. -/
noncomputable def realisedLevels :
    NUpleSimplicialSpace.{u} n ⥤ NFoldSimplicialObject n DeltaGenerated.{u} :=
  (Functor.whiskeringRight _ _ _).obj (SSet.toTop ⋙ TopCat.toDeltaGenerated) ⋙
    (Functor.whiskeringLeft _ _ _).obj
      { obj := fun k => op fun i => (k i).unop
        map := fun f => Quiver.Hom.op fun i => (f i).unop }

/-- The singular complexes of the levels of an `n`-fold simplicial space. -/
noncomputable def singularLevels :
    NFoldSimplicialObject n DeltaGenerated.{u} ⥤ NUpleSimplicialSpace.{u} n :=
  (Functor.whiskeringRight _ _ _).obj (DeltaGenerated.deltaGeneratedToTop ⋙ TopCat.toSSet) ⋙
    (Functor.whiskeringLeft _ _ _).obj
      (Functor.pi' fun i => (Pi.eval (fun _ => SimplexCategory) i).op)

variable {n}

/-- **Realisation keeps and detects the levelwise weak equivalences** between complete `n`-fold
Segal spaces. -/
theorem levelwiseWeakEquivalences_realisedLevels_iff {E F : InftyNCat.{u} n} (f : E ⟶ F) :
    NFoldSimplicialObject.levelwiseWeakEquivalences n ((realisedLevels n).map f.hom) ↔
      HigherCat.levelwiseWeakEquivalences n f := by
  have h (k : Fin n → SimplexCategory) :
      DeltaGenerated.weakHomotopyEquivalences
          (TopCat.toDeltaGenerated.map (SSet.toTop.map (f.hom.app (op k)))) ↔
        IsWeakEquivalence (f.hom.app (op k)) := by
    rw [weakHomotopyEquivalences_toDeltaGenerated_iff,
      ← FurtherNotions.isWeakEquivalence_iff_isWeakHomotopyEquiv_toTop,
      SSet.Ulift.isWeakEquivalence_iff_higherCat]
  exact ⟨fun hf k => (h k).1 (hf fun i => op (k i)), fun hf k => (h _).2 (hf fun i => (k i).unop)⟩

/-- **Singular complexes keep and detect the levelwise weak equivalences** between the `n`-fold
simplicial topological spaces whose singular complexes form complete `n`-fold Segal spaces. -/
theorem levelwiseWeakEquivalences_singularLevels_iff
    {X Y : NFoldSimplicialObject n DeltaGenerated.{0}}
    (hX : IsCompleteNFoldSegal ((singularLevels n).obj X))
    (hY : IsCompleteNFoldSegal ((singularLevels n).obj Y)) (f : X ⟶ Y) :
    HigherCat.levelwiseWeakEquivalences n (X := ⟨_, hX⟩) (Y := ⟨_, hY⟩)
        (ObjectProperty.homMk ((singularLevels n).map f)) ↔
      NFoldSimplicialObject.levelwiseWeakEquivalences n f :=
  ⟨fun hf k => FoundationalLemmas.OmegaExamples.isWeakHomotopyEquiv_of_singular _
      (hf fun i => (k i).unop),
    fun hf k => (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
      (FurtherNotions.isWeakEquivalence_toSSet_map (hf fun i => op (k i)))⟩

end SharedLemmasB
