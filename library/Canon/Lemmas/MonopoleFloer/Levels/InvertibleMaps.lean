/-
Chain maps between Floer complexes with inverses up to homotopy.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Nearby

/-!
# Invertible maps

Continuation maps between the Floer complexes of regular data have inverses up to homotopy, and they
commute with the action on homology.  In general this holds for chains of low degree only.  The
entries of the maps belong to pairs of critical classes which a relation controls, such as that of
degrees and values.

## Main definition

* `FurtherProofs.MonopoleKnot.CountedDatum.IsInvertibleOn`
-/

open MonopoleFloer
open FurtherProofs.AdmissibleFloer (mapOfMatrix)

noncomputable section

namespace FurtherProofs.MonopoleKnot.CountedDatum

/-- On the chains in `X` the map `F` is a chain map from the complex of `N` to that of `N'`, it
commutes with the action up to boundaries, and `H` is a homotopy from the identity to the map `G`
after `F`.  The relation `R` holds for the classes which belong to the entries of `F` and `H`. -/
structure IsInvertibleOn (N N' : CountedDatum)
    (R : ∀ D D' : SliceDatum, ℤ → ℝ → D.CriticalClass → D'.CriticalClass → Prop) (η : ℝ)
    (X : Submodule ℤ (N.CriticalClass →₀ ℤ))
    (F : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ))
    (G : (N'.CriticalClass →₀ ℤ) →ₗ[ℤ] (N.CriticalClass →₀ ℤ))
    (H : Module.End ℤ (N.CriticalClass →₀ ℤ)) : Prop where
  map_differential {x} (hx : x ∈ X) : F (N.differential x) = N'.differential (F x)
  comp_sub {x} (hx : x ∈ X) : G (F x) - x = N.differential (H x) + H (N.differential x)
  map_action {p p'} (σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ})
    (σ' : {σ // IsGenericSection N'.isLocalFrameOn N'.field N'.perturbation p' σ}) {x} (hx : x ∈ X)
    (h0 : N.differential x = 0) :
    F (mapOfMatrix (fun a b : N.CriticalClass => integralCut N.orientation σ a b) x) -
      mapOfMatrix (fun a b : N'.CriticalClass => integralCut N'.orientation σ' a b) (F x) ∈
        LinearMap.range N'.differential
  relation {a b} (h : F (.single a 1) b ≠ 0) : R N.toSliceDatum N'.toSliceDatum 0 η a b
  relation_homotopy {a b} (h : H (.single a 1) b ≠ 0) : R N.toSliceDatum N.toSliceDatum 1 η a b

end FurtherProofs.MonopoleKnot.CountedDatum
