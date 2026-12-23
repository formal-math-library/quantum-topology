/-
Critical classes of two data with nearly the same levels, and regular data near a path.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DataPath
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Basic

/-!
# Nearby data

Continuation maps between the complexes of nearby data hardly raise the levels.  Their entries
belong to pairs of critical classes with the same degree, and with values of the functional that do
not rise by more than a small amount.  The entries of homotopies belong to pairs of classes with
degrees that differ by one.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.IsNext D D' j η a b`: the class `b` has a degree greater
  by `j` than `a`, and its value is at most `η` higher.
* `FurtherProofs.MonopoleKnot.SliceDatum.chainsUpTo D k`: the chains of degree at most `k`.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.counted`: a regular datum with orientations.
* `FurtherProofs.MonopoleKnot.DataPath.counted`: a regular datum with another perturbation.
-/

open MonopoleFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Representatives of the classes `a` of `D` and `b` of `D'` have degrees that differ by `j`, and
the value of the second one is at most `η` higher. -/
def SliceDatum.IsNext (D D' : SliceDatum) (j : ℤ) (η : ℝ) (a : D.CriticalClass)
    (b : D'.CriticalClass) : Prop :=
  ∃ (x : D.Monopole) (y : D'.Monopole) (k : ℤ), x.toClass = a ∧ y.toClass = b ∧
    D.HasDegree x k ∧ D'.HasDegree y (k + j) ∧ D'.value y 0 ≤ D.value x 0 + η

/-- The chains of classes with a representative of degree at most `k`. -/
def SliceDatum.chainsUpTo (D : SliceDatum) (k : ℤ) : Submodule ℤ (D.CriticalClass →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {a | ∃ x j, a.IsRepresentedBy x ∧ D.HasDegree x j ∧ j ≤ k}

/-- A regular datum with orientations. -/
def SliceDatum.IsRegular.counted {D : SliceDatum} (hr : D.IsRegular) (d : D.OrientationData) :
    CountedDatum where
  toSliceDatum := D
  isRegular := hr
  orientation := d

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V} {s : V}
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- The datum at the time `s` with the regular perturbation `q`, with orientations. -/
def counted {hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q}
    (hr : ((P.datum s).perturb hq).IsRegular) (d : ((P.datum s).perturb hq).OrientationData) :
    CountedDatum :=
  hr.counted d

end DataPath

end FurtherProofs.MonopoleKnot
