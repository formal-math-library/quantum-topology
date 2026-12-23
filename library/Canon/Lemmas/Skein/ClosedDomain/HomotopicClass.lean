/-
Freely homotopic curve systems of a surface have the same class in the skein algebra.
-/
import Canon.Lemmas.Skein.ClosedDomain.RigidCurves
import Canon.Lemmas.Skein.ClosedDomain.TrivialComponents
import Canon.Lemmas.Surface.NormalCurveNull

/-!
# Freely homotopic curve systems have the same class

The class in the skein algebra of a finite disjoint union of smooth simple closed curves of an
oriented surface only depends on the free homotopy classes of the curves, for every ring and
every parameter `A`.  By the multicurve basis of the skein algebra the free homotopy classes
determine a multicurve up to isotopy (`Surface.homotopyDeterminesCurves`).

## Main results

* `Surface.IsCurveSystem.boundsSmoothDisk_range_iff`: a curve of a curve system bounds a smooth
  disc exactly when it is freely homotopic to a constant curve.
* `Skein.curveClass_iUnion_range_eq_of_loopHomotopic`: curve systems which are freely homotopic
  curve by curve have the same class.
* `Skein.curveClass_iUnion_range_eq_of_equiv_loopHomotopic`: the same when the curves correspond
  by a bijection and may be run backwards.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- On an oriented surface free homotopy determines the curve systems. -/
theorem homotopyDeterminesCurves (o : Manifold.Orientation (𝓡∂ 2) S) :
    HomotopyDeterminesCurves S where
  not_nullHomotopic hγ hC := hγ.not_nullHomotopic o hC
  smoothIsotopic hγ hγ' hnull hH :=
    (hγ.smoothIsotopic_of_forall_not_loopHomotopic o hγ' hnull hH).2

/-- A curve of a curve system of an oriented surface bounds a smooth disc exactly when it is
freely homotopic to a constant curve. -/
theorem IsCurveSystem.boundsSmoothDisk_range_iff (o : Manifold.Orientation (𝓡∂ 2) S) {n : ℕ}
    {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ) (i : Fin n) :
    BoundsSmoothDisk (range (γ i)) ↔ ∃ x, LoopHomotopic (γ i) fun _ => x :=
  (homotopyDeterminesCurves o).boundsSmoothDisk_range_iff hγ i

end Surface

namespace Skein

open Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- **Freely homotopic curve systems have the same class.**  Two curve systems of an oriented
surface, with the same number of curves, which are freely homotopic curve by curve sweep out
subsets with the same class in the skein algebra, for every parameter. -/
theorem curveClass_iUnion_range_eq_of_loopHomotopic
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}
    {γ γ' : Fin n → ℝ → S} (hγ : IsCurveSystem γ) (hγ' : IsCurveSystem γ')
    (hH : ∀ i, LoopHomotopic (γ i) (γ' i)) :
    curveClass o R A (⋃ i, range (γ i)) = curveClass o R A (⋃ i, range (γ' i)) :=
  (homotopyDeterminesCurves o).curveClass_eq o R A hγ hγ' hH

/-- Two curve systems of an oriented surface whose curves correspond bijectively, each curve of
the first being freely homotopic to its partner run forwards or backwards, sweep out subsets
with the same class in the skein algebra. -/
theorem curveClass_iUnion_range_eq_of_equiv_loopHomotopic
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (A : Rˣ) {n n' : ℕ}
    {γ : Fin n → ℝ → S} {γ' : Fin n' → ℝ → S} (hγ : IsCurveSystem γ) (hγ' : IsCurveSystem γ')
    (σ : Fin n ≃ Fin n') {ε : Fin n → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hH : ∀ i, LoopHomotopic (γ i) fun s => γ' (σ i) (ε i * s)) :
    curveClass o R A (⋃ i, range (γ i)) = curveClass o R A (⋃ i, range (γ' i)) :=
  (homotopyDeterminesCurves o).curveClass_eq_of_equiv o R A hγ hγ' σ hε hH

end Skein
