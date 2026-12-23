import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.EquivariantMaps
import Canon.Lemmas.CobordismLurie.Equivariant.Kan
import Canon.Lemmas.CobordismProgram.SpectrumMaps.StableUnit
import Canon.Lemmas.CobordismProgram.SpectrumMaps.TargetInvariance

/-!
# Invariance of the equivariant spaces of maps

The equivariant spaces of maps between spectra with an involution are Kan complexes, and weak
equivalences of the sources and of the targets induce weak equivalences of them.

## Main statements

* `FurtherNotions.TheorySpaces.isWeakEquivalence_map_op`: the same for maps of spectra.
* `FurtherNotions.TheorySpaces.isWeakEquivalence_equivariantMaps_map`
-/

open CategoryTheory MonoidalCategory Opposite HigherCat CobordismProgram

noncomputable section

namespace FurtherNotions.TheorySpaces

/-- Spaces of maps of spectra are Kan complexes. -/
instance kanComplex_spectrumMaps (X Y : SequentialSpectrum.{0}) :
    SSet.KanComplex (spectrumMaps X Y) :=
  coherentMapsSpace.kanComplex (coherentMapsSpace.kanComplex_simplicialStabilisation Y) _

/-- **Restriction along a weak equivalence of sources is a weak equivalence.** -/
theorem isWeakEquivalence_map_op {P P' : SequentialSpectrum.{0}} (f : P' ⟶ P)
    (hf : SequentialSpectrum.weakEquivalences f) (A : SequentialSpectrum.{0}) :
    IsWeakEquivalence ((spectrumMapsFunctor.map f.op).app A) :=
  coherentMapsSpace.isWeakEquivalence_restriction_of_stabilisation
    (coherentMapsSpace.kanComplex_simplicialStabilisation A)
    (fun n =>
      have : IsIso ((simplicialStabilisation.obj A).adjointStructureMap n) :=
        SimplicialStabilisation.isIso_adjointStructureMap (singularSpectrum.obj A) n
      isWeakEquivalence_of_isIso _) _
    (isWeakEquivalence_stableMap_of_kanComplex _ (kanComplex_singularSpectrum _)
      (kanComplex_singularSpectrum _) (isWeakEquivalence_simplicialStabilisation_map f hf))

instance (X Y : GSpectrum.{0} ℤˣ) : SSet.KanComplex (conjugationMaps X Y) :=
  kanComplex_spectrumMaps _ _

/-- The universal space of a simplicial group is levelwise free. -/
theorem injective_smulApp_universalSpace (G : SSet.{0}) [GrpObj G] (c : SimplexCategoryᵒᵖ)
    (p : (homotopyFixedPoints.universalSpace G).obj c) :
    Function.Injective fun g : G.obj c => smulApp G (homotopyFixedPoints.universalSpace G) g p :=
  fun _ _ e => mulApp_right_cancel G (congrFun e 0)

/-- Equivariant spaces of maps are Kan complexes. -/
instance kanComplex_equivariantMaps (X Y : GSpectrum.{0} ℤˣ) :
    SSet.KanComplex (equivariantMaps X Y) :=
  CobordismLurie.Equivariant.kanComplex_equivariantHom (injective_smulApp_universalSpace _)

/-- **Weak equivalences of the sources and of the targets induce weak equivalences of equivariant
spaces of maps.** -/
theorem isWeakEquivalence_equivariantMaps_map {X X' Y Y' : GSpectrum.{0} ℤˣ} (f : X' ⟶ X)
    (h : Y ⟶ Y') (hf : GSpectrum.borelWeakEquivalences ℤˣ f)
    (hh : GSpectrum.borelWeakEquivalences ℤˣ h) : IsWeakEquivalence (equivariantMaps.map f h) :=
  CobordismLow.isWeakEquivalence_equivariantPostcomp (injective_smulApp_universalSpace _) _
    ((isWeakEquivalence_map_op f.hom hf Y.toSequentialSpectrum).comp
      (isWeakEquivalence_spectrumMapsFunctor_map X'.toSequentialSpectrum h.hom hh))

end FurtherNotions.TheorySpaces
