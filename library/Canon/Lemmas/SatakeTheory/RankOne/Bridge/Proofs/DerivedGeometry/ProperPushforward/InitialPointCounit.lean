import Canon.Lemmas.DerivedGeometry.BaseChange.AffinePushforward
import Canon.Lemmas.DerivedGeometry.BaseChange.FibreProductExtensions
import Canon.Lemmas.DerivedGeometry.BaseChange.OpenSubprestack
import Canon.Lemmas.DerivedGeometry.ProperPushforward.SheafHomology
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout

/-!
# Pushforward from an affine, at initial points of opens

Let `g : U ⟶ Z` be a map from a prestack with an initial point to one with affine diagonal, let `z`
be initial among the dg points of `Z` in an upward closed set and `x` initial among those of `U`
over that set.  For any right adjoint `G` of pullback along `g` the homology of `G M` at `z` is that
of `M` at `x`, by transport along the one arrow `z ⟶ g x` and the counit.  The projection of the
path replacement of `g` is affine and a left fibration, so the statement holds for it, and the
inclusion of constant paths moves it to `g`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
open InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {U Z : Prestack k} (g : U ⟶ Z)
  (hT : InfinityCat.IsEquivalence (toAnimated k)) (hdiag : HasAffineDiagonal Z.proj)
  (hU : ∃ o : U.points _⦋0⦌, IsStronglyInitial o)

include hT hdiag hU in
/-- The projection of the path replacement of a map from an affine is affine on dg points. -/
theorem isAffineMorphism_pathReplacement_proj :
    IsAffineMorphism (dgPointsMap (pathReplacement.proj g)) := by
  have := animatedAlgebras.quasicategory k
  have hq : ∀ V : Prestack k, Quasicategory V.points := fun V => by
    have := V.property.innerFibration
    exact SSet.quasicategory_of_innerFibration V.proj
  have := hq U
  have := hq (pathReplacement g)
  refine isAffineMorphism_dgPointsMap_of_isStronglyInitial hT hdiag _
    (pathReplacement.leftFibrations_dgPoints g) ?_
  exact (exists_isStronglyInitial_iff_of_isEquivalence (isEquivalence_of_trivialFibration
    (Hom.points (fibreProduct.snd (𝟙 Z) g)) fun _ => by
      exact (InfinityCat.pathFibreProduct.trivialFibrations_snd_id g.hom Z.property _
        (MorphismProperty.monomorphisms.infer_property _)))).2 hU

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
