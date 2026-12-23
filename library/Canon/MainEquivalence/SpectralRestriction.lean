import Canon.InfinityCat.CorrespondenceFamilyPullback
import Canon.InfinityCat.MappingFibration
import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.LanglandsStatement.LocalSystemsWithTuples
import Canon.LanglandsStatement.SpectralFamily

/-!
# Restriction of sheaves on local systems

A map of prestacks `W ⟶ W'` composes with local systems, so the sheaves on the spaces of local
systems for `W'` pull back to those for `W`, with all labels and colours.

## Main definitions

* `MainEquivalence.localSystemPointsMap`: the map of the spectral spaces.
* `MainEquivalence.spectralRestriction`: pullback of sheaves along it.
* `MainEquivalence.localSystemsWithTuplesMap`: the map of local systems with tuples of points.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement Limits

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {W W' : Prestack k}
  (r : W ⟶ W')

/-- The map of the spectral spaces that composes with `r`. -/
def localSystemPointsMap : localSystemPoints X W ⟶ localSystemPoints X W' :=
  mappingFibration.postcomp (heckeSupport X)
    ((Over.pullback (heckeTuples.toAlgebras X)).map r.hom)

/-- The same with dg algebras. -/
def localSystemPointsMapDG : pullback (localSystemPoints.toAlgebras X W) (toAnimated k) ⟶
    pullback (localSystemPoints.toAlgebras X W') (toAnimated k) :=
  pullback.lift (pullback.fst _ _ ≫ (localSystemPointsMap X r).left) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (Over.w (localSystemPointsMap X r))))).trans pullback.condition))

/-- **Restriction of sheaves on local systems**: pullback along the map that composes local systems
with `r`. -/
def spectralRestriction : spectralFamily X W' ⟶ spectralFamily X W :=
  correspondenceFamily.pullback (moduleFamilyProj k) (localSystemPointsMapDG X r)
    ((pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (Over.w (localSystemPointsMap X r)))))))
    (pullback.lift_snd _ _ _)

/-- Restriction lies over the operators. -/
theorem spectralRestriction_proj :
    spectralRestriction X r ≫ spectralFamily.proj X W = spectralFamily.proj X W' :=
  correspondenceFamily.pullback_proj _ _ _ _

/-- The map of the stacks of local systems with tuples of points that composes local systems with
`r`. -/
def localSystemsWithTuplesMap (ι : Type u) :
    localSystemsWithTuples X W ι ⟶ localSystemsWithTuples X W' ι :=
  ObjectProperty.homMk ((Over.map (tuplesDeRham X ι).proj).map
    ((Over.pullback (tuplesDeRham X ι).proj).map (localSystemsMap X r).hom))

end MainEquivalence

end
