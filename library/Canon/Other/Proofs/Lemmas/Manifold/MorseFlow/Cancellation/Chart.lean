import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchBox
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ChartCurve
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LinearBox

/-!
# Charts along a branch from a source to a saddle of index one

The cancellation of a source against a saddle of index one takes place in a chart about the
closure of the branch between them: the branch is the segment from `0` to `4` of the first axis,
the field points away from that axis, and beyond the saddle it is linear.

## Main definitions

* `chartVelocity e X`: a vector field read in a chart;
* `cancellingTube η`: the tube of radius `η` about the segment;
* `CancellingChart H p q p'`: the chart for a branch from `p` to `q`, the other branch into `q`
  coming from `p'`.
-/

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon

open MorseDynamics

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- A vector field read in a chart. -/
def chartVelocity (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (X : M → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  differential (𝓡 n) (𝓡 n) e (e.symm y) (X (e.symm y))

variable [IsManifold (𝓡 n) ∞ M]

/-- A smooth field read in a chart is smooth. -/
theorem contDiffOn_chartVelocity {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {X : M → EuclideanSpace ℝ (Fin n)}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) :
    ContDiffOn ℝ ∞ (chartVelocity e X) e.target := by
  have hT := (contMDiffOn_of_mem_maximalAtlas he).contMDiffOn_tangentMapWithin (m := ∞) le_rfl
    e.open_source.uniqueMDiffOn
  have h : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun y => tangentMapWithin (𝓡 n) (𝓡 n) e e.source
      ⟨e.symm y, X (e.symm y)⟩) e.target :=
    hT.comp (hX.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
      fun y hy => e.map_target hy
  refine contMDiffOn_vectorSpace_iff_contDiffOn.1 (h.congr fun y hy => ?_)
  simp only [chartVelocity, tangentMapWithin]
  rw [mfderivWithin_of_isOpen e.open_source (e.map_target hy)]
  exact TotalSpace.ext (e.right_inv hy).symm HEq.rfl

/-- A smooth field read in a chart is continuous. -/
theorem continuousOn_chartVelocity {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {X : M → EuclideanSpace ℝ (Fin n)}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) :
    ContinuousOn (chartVelocity e X) e.target :=
  (contDiffOn_chartVelocity he hX).continuousOn

/-- The tube of radius `η` about the segment from `0` to `4` of the first axis. -/
def cancellingTube (η : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | y 0 ∈ Icc (-η) (4 + η) ∧ ‖perp y‖ ≤ η}

/-- A chart about the closure of a branch from the source `p` to the saddle `q` of index one, the
other branch into `q` coming from `p'`. -/
structure CancellingChart {M : ClosedOrientedManifold 3} (H : LinearZeroFlow M)
    (p q p' : M.carrier) where
  /-- The chart. -/
  chart : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))
  /-- The radius of the tube in which the properties hold. -/
  radius : ℝ
  mem_atlas : chart ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier
  radius_pos : 0 < radius
  tube_subset : cancellingTube radius ⊆ chart.target
  symm_source : chart.symm 0 = p
  symm_saddle : chart.symm (EuclideanSpace.single 0 4) = q
  inner_pos : ∀ y ∈ cancellingTube radius, perp y ≠ 0 →
    0 < ⟪perp y, perp (chartVelocity chart H.field y)⟫
  velocity_neg : ∀ y ∈ cancellingTube radius, perp y = 0 → y 0 < 0 ∨ 4 < y 0 →
    chartVelocity chart H.field y 0 < 0
  tendsto_axis : ∀ y ∈ cancellingTube radius, perp y = 0 → y 0 < 4 →
    Tendsto (fun t => H.flow t (chart.symm y)) atBot (𝓝 p)
  tendsto_beyond : ∀ y ∈ cancellingTube radius, perp y = 0 → 4 < y 0 →
    Tendsto (fun t => H.flow t (chart.symm y)) atBot (𝓝 p')
  flow_end : ∀ y ∈ cancellingTube radius, 4 < y 0 → ∀ s ≤ 0,
    (y 0 - 4) * Real.exp (-s) ≤ radius → H.flow s (chart.symm y) = chart.symm
      (EuclideanSpace.single 0 (4 + (y 0 - 4) * Real.exp (-s)) + Real.exp s • perp y)

end Canon
