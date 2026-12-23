/-
Maps between the complexes of data with hills.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Nearby
import Canon.Lemmas.MonopoleFloer.Lines.HillData

/-!
# Maps between data with hills

If the first Chern class is torsion, then the complexes of data with hills contain more and more
critical classes.  So the continuation maps from one datum to another one and back lead to a larger
complex, and they are the inclusion up to a homotopy.

## Main definitions

* `FurtherProofs.MonopoleKnot.CountedDatum.Enlargement.IsFactored`: the maps.
* `FurtherProofs.MonopoleKnot.SliceDatum.HasHillMaps`: the maps exist for high hills.
-/

open MonopoleFloer Set Filter
open FurtherProofs.AdmissibleFloer (mapOfMatrix)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The chain maps `F` from `N` to `N'` and `G` from there to an enlargement `X` of `N` are the
inclusion up to the homotopy `H`.  The map `F` commutes with the action up to boundaries.  The
entries of the maps hardly raise the values. -/
structure CountedDatum.Enlargement.IsFactored {N : CountedDatum} (X : N.Enlargement)
    (N' : CountedDatum) (η : ℝ) (F : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ))
    (G : (N'.CriticalClass →₀ ℤ) →ₗ[ℤ] (X.datum.CriticalClass →₀ ℤ))
    (H : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (X.datum.CriticalClass →₀ ℤ)) : Prop where
  map_differential (x) : F (N.differential x) = N'.differential (F x)
  map_differential_right (x) : G (N'.differential x) = X.datum.differential (G x)
  comp_sub (x) : G (F x) - X.map x = X.datum.differential (H x) + H (N.differential x)
  map_action {p p'} (σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ})
    (σ' : {σ // IsGenericSection N'.isLocalFrameOn N'.field N'.perturbation p' σ}) {x}
    (hx : N.differential x = 0) :
    F (mapOfMatrix (fun a b : N.CriticalClass => integralCut N.orientation σ a b) x) -
      mapOfMatrix (fun a b : N'.CriticalClass => integralCut N'.orientation σ' a b) (F x) ∈
        LinearMap.range N'.differential
  isNext {a b} (h : F (.single a 1) b ≠ 0) : N.IsNext N'.toSliceDatum 0 η a b
  isNext_right {a b} (h : G (.single a 1) b ≠ 0) : N'.IsNext X.datum.toSliceDatum 0 η a b
  isNext_homotopy {a b} (h : H (.single a 1) b ≠ 0) : N.IsNext X.datum.toSliceDatum 1 η a b

/-- **There are maps there and back** between data with deep hills near `D` and `D'`, if the closed
sets of critical classes are large enough. -/
def SliceDatum.HasHillMaps (D D' : SliceDatum) (η : ℝ) : Prop :=
  ∃ K : ℝ → ℝ, ∀ L L₁ L₂ L₃ : ℝ, K L ≤ L₁ → K L₁ ≤ L₂ → K L₂ ≤ L₃ → ∃ r, ∀ {k C C'},
    IsHillProfile k C C' → r ≤ C → ∀ {p σ p' σ'} (Q : D.Push p σ k) (Q' : D'.Push p' σ' k),
      ∀ᶠ n in atTop, ∀ {R₀ : ℝ} {A A₂ : Set (Q.datum n).BlownUpClass}
        {A₁ A₃ : Set (Q'.datum n).BlownUpClass} (a : Q.IsClosedRange R₀ L A)
        (a₁ : Q'.IsClosedRange (K L) L₁ A₁) (a₂ : Q.IsClosedRange (K L₁) L₂ A₂)
        (a₃ : Q'.IsClosedRange (K L₂) L₃ A₃) (hA : A ⊆ A₂) (hA' : A₁ ⊆ A₃)
        (d : (Q.datum n).OrientationData) (d' : (Q'.datum n).OrientationData),
        ∃ F G F' H H', (a.enlargement a₂ hA d).IsFactored (a₁.counted d') η F G H ∧
          (a₁.enlargement a₃ hA' d').IsFactored (a.enlargement a₂ hA d).datum η G F' H'

end FurtherProofs.MonopoleKnot
