/-
The product connection on a bifold without singular points.
-/
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation

/-!
# The product connection

On a bifold without singular points the trivial bundle with the product connection and the trivial
lift is a marked connection for the data in which everything is marked and nothing is dual to `w₂`.
It is flat, hence critical without perturbation.

## Main definitions

* `Supplements.trivialBifoldBundle`: the trivial bundle.
* `Supplements.productConnection`: the product connection.
-/

open scoped Manifold ContDiff
open Set InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace Supplements

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- Without singular points every point of a chart is free. -/
theorem isFree_of_mem_domain (A : BifoldAtlas n I M ∅) {i : A.Index} {x : Coord n}
    (hx : x ∈ A.domain i) : IsFree (A.axes i) x :=
  not_not.1 fun h => (A.chart_mem_iff i x hx).2 h

/-- The trivial bundle on a bifold without singular points. -/
def trivialBifoldBundle (A : BifoldAtlas n I M ∅) : BifoldBundle A where
  transition _ _ _ _ := 1
  isRotation _ _ _ _ _ _ _ := isRotation_one
  transition_self _ _ _ := rfl
  transition_comp _ _ _ _ _ _ _ _ _ _ _ := mul_one 1
  exists_extension _ _ _ _ _ := ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action _ _ hx s hs hne e := absurd (isFree_of_mem_domain A hx s hs e) hne

/-- Its trivial lift, one piece for each chart. -/
def trivialSpinLift (A : BifoldAtlas n I M ∅) :
    SpinLift (trivialBifoldBundle A) ((univ : Set M) \ (∅ ∪ ∅)) where
  pieces := range fun i => (i, A.domain i)
  isOpen_piece := by
    rintro _ ⟨i, rfl⟩
    exact ⟨A.isOpen_domain i, fun x hx => ⟨⟨hx, isFree_of_mem_domain A hx⟩, by simp⟩⟩
  exists_piece m _ := by
    obtain ⟨i, x, hx, e⟩ := A.exists_chart m
    exact ⟨_, ⟨i, rfl⟩, x, hx, e⟩
  lift _ _ _ _ := 1
  liftsRotation _ _ _ _ _ _ _ _ _ := liftsRotation_one
  lift_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ := mul_one 1
  continuousOn_lift _ _ _ _ _ _ _ := continuousOn_const

/-- The product connection, with everything marked and nothing dual to `w₂`. -/
def productConnection (A : BifoldAtlas n I M ∅) : MarkedConnection A univ ∅ where
  bundle := trivialBifoldBundle A
  form := 0
  isConnection := ⟨fun _ _ => contDiffOn_const, fun _ _ _ => rfl,
    fun _ _ _ => by simp [star_zero_end], fun _ _ _ _ _ r _ _ μ => by
      simp [trivialBifoldBundle, pderiv, smul_zero_end]⟩
  spin := trivialSpinLift A
  isMarking := ⟨rfl, fun _ h => h.1.1.elim⟩

/-- The product connection is flat. -/
theorem curvature_productConnection (A : BifoldAtlas n I M ∅) :
    curvature (productConnection A).form = 0 := by
  funext i x μ ν
  simp [productConnection, curvature, pderiv]

/-- Without perturbation the product connection is critical. -/
theorem productConnection_mem_criticalForms {A : BifoldAtlas 3 I M ∅} (g : BifoldMetric A) :
    (productConnection A).form ∈
      criticalForms g ([] : Perturbation A univ ∅) (productConnection A).spin := by
  refine ⟨(productConnection A).isConnection, fun i x _ => funext fun μ => ?_⟩
  simp [vectorField, gradient_nil_eq, starTwo, curvature_productConnection, smul_zero_end]

end Supplements

end
