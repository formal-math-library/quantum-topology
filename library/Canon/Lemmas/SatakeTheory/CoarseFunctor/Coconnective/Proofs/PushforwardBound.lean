import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AffineTimes
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ClassifyingFibresAffine
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.CouniversalBaseChange
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RoundTripsRanSpace
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.StructureSheafMaps

/-!
# Pushforward along the evaluations of local systems is bounded

Let the structure sheaf of a prestack `L` have no maps to sheaves that are connective enough, and
let `ev` be a map from a prestack over `L` whose fibres over affines are affine over `L` times the
affine.  Pushforward along `ev` commutes with pullback to an affine, and there its homology is that
of a connective sheaf on `L`: so on connective sheaves it is bounded below by the bound for `L`.
For local systems on a curve with a tuple of points the bound does not depend on the tuple.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
open SatakeTheory.DerivedFoundations (exists_isShift)
open scoped Cardinal

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- The projection from a product with an affine prestack is affine. -/
theorem isAffineMorphism_points_prodFst {U : Prestack k} {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hy : IsStronglyInitial y) (L : Prestack k) :
    IsAffineMorphism (Hom.points (prod.fst L U)) := by
  have hT := isEquivalence_toAnimated k
  have := quasicategory_dgPoints (point k)
  have := quasicategory_dgPoints L
  exact isAffineMorphism_points_of_dgPointsMap _ ((isAffineMorphism_dgPointsMap_of_isStronglyInitial
    hT (isPerfectArtinStack_pointPrestack k).1.2.1 (toPoint U)
    (leftFibrations_dgPointsMap _ U.property)
    ⟨_, (isEquivalence_dgPoints_fst hT U).isStronglyInitial_app hy⟩).of_isPullback
    (isPullback_dgPointsMap_of_points (t := prod.snd L U) (b := toPoint U) (s := toPoint L)
      (IsPullback.of_hasPullback L.proj U.proj).flip (hom_ext_point _ _))
    (leftFibrations_dgPointsMap _ L.property))

end SatakeTheory.CoarseFunctor

end
