import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus
import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyClasses
import Canon.Lemmas.DerivedGeometry.Cells.ExtensionFibration
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.EtaleLift.PushTests
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyClasses
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedSmooth
import Canon.Lemmas.DerivedGeometry.ReducedPoints.JointPointSpace
import Canon.Lemmas.InfinityCat.CoherentSlicePushout
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout

/-!
# Weak pushouts of smooth maps over dg algebras

A smooth map of semifree dg algebras is a cell extension that is flat and smooth on `H₀`, followed
by an invertible map.  Its cobase change along a second cell extension is again smooth and gives a
weak coproduct in the slice under the source.  So in the homotopy category of a left fibration
over dg algebras an arrow over a smooth map has a weak pushout along every arrow, and the leg
opposite to it is smooth.

## Main results

* `DerivedGeometry.isSmooth_toAnimated_morphismEdge_iff`: smooth edges of maps.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite InfinityCat CoherentNerve CommDGAlgCat
open HomotopicalAlgebra SSet.modelCategoryQuillen
open SSet (Edge edgeClass leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The edge of a map is smooth exactly when the map is flat and smooth on `H₀`. -/
theorem isSmooth_toAnimated_morphismEdge_iff {X Y : (semifreeAlgebras k).Obj} (φ : X.1 ⟶ Y.1) :
    animatedAlgebras.IsSmooth ((toAnimated k).app (op ⦋1⦌) (morphismEdge (homOfMap φ)).edge) ↔
      IsFlatMap φ ∧ (mapZeroHomology φ).toRingHom.Smooth := by
  have h := isSmooth_toAnimated_iff ((algebraEdge φ).edge : (DGAlgebra k).obj (op ⦋1⦌))
  rw [simplexMap_algebraEdge φ] at h
  exact h.trans (and_congr_right fun _ => CommDGAlgCat.smooth_homologyZeroMap_iff φ)

end SatakeTheory.RankOne.DerivedGeometry

end
