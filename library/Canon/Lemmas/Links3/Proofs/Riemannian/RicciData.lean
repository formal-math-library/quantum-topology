import Canon.Lemmas.Links3.Proofs.Riemannian.LeviCivitaData
import Canon.Lemmas.Riemannian.ChartMetric
import Canon.Riemannian.Ricci

/-!
# The Ricci tensor of Levi-Civita data

Some proofs on Ricci flow compute in an algebra of functions with derivations, in which a metric and
its connection are given by their components. For the smooth functions on an open set of `ℝⁿ`, with
the partial derivatives, their Ricci tensor is the official one.

## Main results

* `Published3.Links.LeviCivitaData.exists_isDataOf`: every metric on an open set has such data.
* `Published3.Links.LeviCivitaData.evalAt_ricTensor`: the Ricci tensor of the data of a metric is
  its official Ricci tensor.
* `Published3.Links.LeviCivitaData.evalAt_ricTensor_chart`: the same for a Riemannian manifold and
  its preferred charts.
-/

open scoped Manifold ContDiff
open Bundle Set TensorCalc
open Riemannian Riemannian.Coord
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Published3.Links.LeviCivitaData

variable {n : ℕ} {U : Set (Space n)} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}

/-- The data `C`, in the algebra of smooth functions on `U`, belong to the metric `g`: the
derivations are the partial derivatives and the matrix is that of the metric. -/
structure IsDataOf (C : LeviCivita (Fin n) (smoothAlgebra U))
    (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) : Prop where
  /-- The derivations are the partial derivatives. -/
  evalAt_d (i : Fin n) (f : smoothAlgebra U) (y : U) :
    evalAt y (C.d i f) = fderiv ℝ (extendZero f.1) y (vec i)
  /-- The matrix is that of the metric. -/
  evalAt_g (a b : Fin n) (y : U) : evalAt y (C.g a b) = g y (vec a) (vec b)

variable {C : LeviCivita (Fin n) (smoothAlgebra U)}

/-- The data that belong to a metric are those that it realises. -/
theorem isDataOf_iff_isRealised (hg : IsMetricOn g U) :
    IsDataOf C g ↔ IsRealised C g U evalAt := by
  refine ⟨fun h => ⟨hg, fun y a b => h.evalAt_g a b y, fun f F hF i y => ?_⟩, fun h =>
    ⟨fun i f y => h.deriv f _ (fun z => (extendZero_coe f.1 z).symm) i y,
      fun a b y => h.metric y a b⟩⟩
  rw [h.evalAt_d, Filter.EventuallyEq.fderiv_eq
    (Filter.eventually_of_mem (hg.isOpen.mem_nhds y.2) fun z hz =>
      (extendZero_of_mem f.1 hz).trans (hF ⟨z, hz⟩))]
  rfl

/-- Every metric on an open set has Levi-Civita data. -/
theorem exists_isDataOf (hg : IsMetricOn g U) :
    ∃ C : LeviCivita (Fin n) (smoothAlgebra U), IsDataOf C g :=
  (exists_isRealised hg).imp fun _ => (isDataOf_iff_isRealised hg).2

/-- **The Ricci tensor** of the Levi-Civita data of a metric on an open set of `ℝⁿ` has the
components of the official Ricci tensor of the metric. -/
theorem evalAt_ricTensor (hg : IsMetricOn g U) (hC : IsDataOf C g) (I : Bool → Fin n) (y : U) :
    evalAt y (C.ricTensor I) = ricci g y (vec (I false)) (vec (I true)) :=
  eval_ric ((isDataOf_iff_isRealised hg).1 hC) y _ _

/-- **The Ricci tensor of a manifold.** At every point of a Riemannian manifold the official Ricci
tensor has the components computed from Levi-Civita data of the metric in the preferred chart. -/
theorem evalAt_ricTensor_chart {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) fun x : M => TangentSpace (𝓡 n) x) (x : M)
    {C : LeviCivita (Fin n) (smoothAlgebra (chartAt (Space n) x).target)}
    (hC : IsDataOf C (chartMetric g.inner (chartAt (Space n) x))) (I : Bool → Fin n) :
    evalAt ⟨chartAt (Space n) x x, mem_chart_target _ x⟩ (C.ricTensor I) =
      ricciTensor g x (vec (I false)) (vec (I true)) :=
  evalAt_ricTensor (isMetricOn_chartMetric g (chart_mem_atlas _ x)) hC I _

end Published3.Links.LeviCivitaData
