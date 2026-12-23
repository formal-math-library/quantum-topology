/-
The Harnack tensor at the first time.
-/
import Canon.Lemmas.Riemannian.Surgery.Harnack.Positivity

/-!
# The Harnack tensor at time zero

At time zero only the curvature of space is left of the Harnack tensor.

* `Riemannian.Global.curvatureOperator`: the components of `Rm` in the preferred chart at a point,
  as an operator on bivectors.
* `Riemannian.Global.isNonnegOperator_harnackAdd_zero`: if it is nonnegative then so is the Harnack
  tensor at time zero.
-/

open scoped Manifold ContDiff Topology
open Set Function TensorCalc

namespace Riemannian

namespace Coord

variable {n : ℕ} {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ} {V : Set (Space n)}
  {y : Space n}

/-- At time zero the Harnack tensor is nonnegative where the curvature operator is. -/
theorem isNonnegOperator_harnack_zero (hG : IsFlowOn G I V) (hI : I.OrdConnected)
    (hI' : I.Nontrivial) (h0 : (0 : ℝ) ∈ I) (hy : y ∈ V)
    (h : IsNonnegOperator fun i j k l => rmComp (G 0) ![i, j, k, l] y) :
    IsNonnegOperator (harnack G I 0 y) := by
  refine ⟨isOperator_harnack hG hI hI' h0 hy, fun U hU => ?_⟩
  have e : quadForm (harnack G I 0 y) U = quadForm (fun i j k l => rmComp (G 0) ![i, j, k, l] y)
      fun i j => U (some i) (some j) := by
    simp [quadForm, Fintype.sum_option, harnack, harnackTimeBlock]
  rw [e]
  exact h.nonneg _ fun i j => hU _ _

end Coord

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The components of the curvature tensor in the preferred chart at a point, as an operator on
bivectors. -/
noncomputable def curvatureOperator (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)) (x : M) (i j k l : Fin n) :
    ℝ :=
  Coord.rmComp (chartG g x) ![i, j, k, l] (chartPt x)

variable {g : ℝ → Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ}

/-- At time zero the Harnack tensor is nonnegative where the curvature operator is. -/
theorem isNonnegOperator_harnackAdd_zero (hg : IsRicciFlowOn g I) (h0 : (0 : ℝ) ∈ I) {x : M}
    (h : IsNonnegOperator (curvatureOperator (g 0) x)) :
    IsNonnegOperator (harnackAdd g I 0 0 x) := by
  have e : harnackAdd g I 0 0 x = Coord.harnack (fun s => chartG (g s) x) I 0 (chartPt x) := by
    funext b c p q
    simp [harnackAdd, Coord.harnackAdd]
  exact e ▸ Coord.isNonnegOperator_harnack_zero (hg.isFlowOn_chart (chart_mem_atlas _ x))
    hg.ordConnected hg.nontrivial h0 (chartPt_mem x) h

end Global

end Riemannian
