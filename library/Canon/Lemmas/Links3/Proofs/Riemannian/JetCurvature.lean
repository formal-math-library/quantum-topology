/-
Curvature computed from the derivatives of a metric at a point.
-/
import Canon.Lemmas.Links3.Proofs.Riemannian.Coordinates
import Canon.Lemmas.Riemannian.Surgery.Compactness.RicciJet
import Canon.Lemmas.Riemannian.Surgery.Necks.ScalarCurvature
import Canon.Published3.Riemannian.RiemannTensor

/-!
# Curvature computed from a jet

Some proofs about Ricci flow compute curvatures from the value and the first two derivatives of a
metric at a point, or from its Christoffel symbols and their derivatives.  For every metric on an
open set these are the official curvatures.

## Main results

* `Published3.Links.JetCurvature.jetLowered_eq_riemannTensor`: the covariant curvature tensor.
* `Published3.Links.JetCurvature.jetScal_eq_scalarCurvature`: the scalar curvature.
* `Published3.Links.JetCurvature.ricOfGamma_eq_ricci`: the Ricci tensor.
-/

set_option maxSynthPendingDepth 5

namespace Published3.Links.JetCurvature

open _root_.Riemannian Riemannian.Coord Riemannian.Surgery

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- **The covariant curvature tensor.**  Computed from the jet of order two of a metric, it is the
official one. -/
theorem jetLowered_eq_riemannTensor (hg : IsMetricOn g U) (hy : y ∈ U) (I : Fin 4 → Fin n) :
    jetLowered (metricJet2 g y) (vec (I 0)) (vec (I 1)) (vec (I 2)) (vec (I 3)) =
      Published3.Riemannian.riemannTensor g I y :=
  (hg.apply_curvature_eq hy _ _ _ _).symm

/-- **The scalar curvature.**  Computed from the jet of order two of a metric, it is the official
one. -/
theorem jetScal_eq_scalarCurvature (hg : IsMetricOn g U) (hy : y ∈ U) :
    jetScal (metricJet2 g y) = Published3.Riemannian.scalarCurvature g y :=
  (scal_eq_jetScal hg hy).symm.trans (Coordinates.scal_eq hg hy)

/-- **The Ricci tensor.**  Computed from the Christoffel symbols of a metric and their derivatives,
it is the official one on the vectors of the standard basis. -/
theorem ricOfGamma_eq_ricci (hg : IsMetricOn g U) (hy : y ∈ U) (a : Fin 2 → Fin n) :
    ricOfGamma (gammaVal g y, fderiv ℝ (gammaVal g) y) a =
      ricci g y (vec (a 0)) (vec (a 1)) := by
  have hd : ∀ k i j, DifferentiableAt ℝ (gamma g k i j) y := fun k i j =>
    ((contDiffOn_gamma hg k i j).contDiffAt (hg.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have h : ∀ c k i j : Fin n, fderiv ℝ (gammaVal g) y (vec c) k i j = pd c (gamma g k i j) y := by
    intro c k i j
    have h1 := hasFDerivAt_pi.2 fun k => hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun j =>
      (hd k i j).hasFDerivAt
    exact congrArg (fun L : Space n →L[ℝ] Fin n → Fin n → Fin n → ℝ => L (vec c) k i j) h1.fderiv
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, h]
  exact (riem_eq hg hy i (a 0) (a 1) i).symm

end Published3.Links.JetCurvature
