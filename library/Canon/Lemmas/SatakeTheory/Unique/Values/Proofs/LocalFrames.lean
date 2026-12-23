import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.StepSigns
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.FirstFrames
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.FramesIn

/-!
# Frames over an open of the curve exist locally

The first bundle of a chain of one step has a section after a smooth covering, so the chains over
an open of the curve have frames smooth locally.

## Main results

* `SatakeTheory.LocalHecke.exists_smooth_framesIn`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat DerivedGeometry SSet
  LanglandsStatement LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open LanglandsStatement.FactorisationOperation (identity)
open SatakeTheory.OneLabel (HasFrame chainsOver cutAt lift_cutAt holdsSmoothLocally_hasFrame)

namespace SatakeTheory

namespace LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {X : Over (Spec (.of k))}
  [IsSmoothProjectiveCurve X.hom]

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {V : X.left.Opens}

/-- **Frames exist smooth locally.** -/
theorem exists_smooth_framesIn (x : (chainsIn hL V).obj)
    (p : PrimeSpectrum ((chainsIn hL V).p.obj x)) : ∃ (y : (chainsIn hL V).obj) (m : x ⟶ y),
      Nonempty ((framesIn hL V).obj y) ∧ ((chainsIn hL V).p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap ((chainsIn hL V).p.map m).hom.toRingHom) := by
  let c := ChainPoint.startNode isConnectedHecke_identity.{u}.isHecke
  obtain ⟨y, m, hy, hm⟩ := holdsSmoothLocally_inverseImage
    (W := chainsOver k H X (identity (heckeColour.{u} 0)))
    (P := fun b => HasFrame b.1 (aroundAll (cutAt c b) ∅))
    (fun φ h => h.map φ.1 (lift_cutAt c φ).ge) (holdsSmoothLocally_hasFrame c)
    ((restrictPointsι _ (liesIn hL V) (liesIn_of_hom hL V)).comp (forgetRoots
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
        chainBase_exists_lift chainBase_existsUnique_factor _)) x p
  exact ⟨y, m, nonempty_startFrame isConnectedHecke_identity hy, hm⟩

end LocalHecke

end SatakeTheory

end
