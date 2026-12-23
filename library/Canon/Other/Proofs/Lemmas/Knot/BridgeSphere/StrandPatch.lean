import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.OvertakeStrand

/-!
# The patch of the sphere round a puncture

In the chart along a strand the sphere near the puncture is parametrised by the horizontal plane.

## Main definitions

* `Canon.BridgeSphere.graphLift`, `Canon.BridgeSphere.strandPatch`.

## Main results

* `Canon.BridgeSphere.IsStrandChart.exists_strandPatch_eq`,
  `Canon.BridgeSphere.IsStrandChart.mem_leaf`, `Canon.BridgeSphere.IsStrandChart.eq_puncture`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The point over `y` on the graph of `P`. -/
def graphLift (P : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : E := !₂[y.1, y.2, P y]

lemma foot_graphLift (P : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : foot (graphLift P y) = y := by
  simp [foot, graphLift]

lemma graphLift_apply_two (P : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : graphLift P y 2 = P y := by
  simp [graphLift]

/-- The point of the unit sphere over `y` in a chart `Φ` in which the placed sphere is the graph of
`P`. -/
def strandPatch (φ : AmbientIsotopy) (Φ : E → E) (P : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : E :=
  φ.invFun 1 (Φ (graphLift P y))

variable {M : Knot} {φ : AmbientIsotopy} {c t ε m δ ρ μ α : ℝ} {Φ : E → E} {W : Set E}
  {P : ℝ × ℝ → ℝ}

lemma toFun_strandPatch (y : ℝ × ℝ) :
    φ.toFun 1 (strandPatch φ Φ P y) = Φ (graphLift P y) :=
  φ.right_inv 1 _

namespace IsStrandChart

variable (hs : IsStrandChart M φ c t ε m δ ρ μ α Φ W P)

include hs

lemma graphLift_mem {y : ℝ × ℝ} (hy : ‖y‖ ≤ ρ) :
    graphLift P y ∈ strandColumn (-(2 * δ)) (m + 2 * δ) ρ := by
  refine ⟨(foot_graphLift P y).symm ▸ hy, ?_⟩
  have := abs_lt.1 (hs.graph_lt y hy)
  have := hs.pos
  rw [graphLift_apply_two]
  constructor <;> linarith

lemma norm_strandPatch {y : ℝ × ℝ} (hy : ‖y‖ ≤ ρ) : ‖strandPatch φ Φ P y‖ = 1 :=
  (hs.sphere _ (hs.graphLift_mem hy)).2 (by rw [foot_graphLift, graphLift_apply_two])

lemma foot_eq {y : ℝ × ℝ} (hy : ‖y‖ ≤ ρ) {p : E} (hp : p ∈ W)
    (e : Φ p = φ.toFun 1 (strandPatch φ Φ P y)) : foot p = y := by
  rw [toFun_strandPatch] at e
  rw [hs.injOn hp (hs.column_subset (hs.graphLift_mem hy)) e, foot_graphLift]

lemma strandPatch_zero : strandPatch φ Φ P 0 = M.curve t := by
  have := hs.margin
  have := hs.pos
  rw [strandPatch, show graphLift P 0 = !₂[(0 : ℝ), 0, 0] by simp [graphLift, hs.graph_zero],
    (hs.axis 0 ⟨by linarith, by linarith⟩).2, φ.left_inv, mul_zero, add_zero]

lemma directedHeight_strandPatch {y : ℝ × ℝ} (hy : ‖y‖ ≤ ρ) :
    directedHeight true φ (strandPatch φ Φ P y) = strandHeight M φ t ε (P y) + μ * y.1 := by
  rw [directedHeight, radialHeight, toFun_strandPatch, sign, if_pos rfl, neg_one_mul,
    hs.height _ (hs.column_subset (hs.graphLift_mem hy))]
  simp [graphLift]

lemma contDiff_graphLift : ContDiff ℝ ∞ (graphLift P) := contDiff_euclidean.2 fun i => by
  fin_cases i <;> simp [graphLift] <;> first | exact hs.smooth_graph | fun_prop

lemma strandPatch_immersion {y : ℝ × ℝ} (hy : ‖y‖ ≤ ρ) :
    ContDiffAt ℝ ∞ (strandPatch φ Φ P) y ∧ Injective (fderiv ℝ (strandPatch φ Φ P) y) := by
  have hp := hs.column_subset (hs.graphLift_mem hy)
  have hΦat : ContDiffAt ℝ ∞ Φ (graphLift P y) := hs.smooth.contDiffAt (hs.isOpen.mem_nhds hp)
  have hg := hs.contDiff_graphLift
  have hja : ContDiffAt ℝ ∞ (strandPatch φ Φ P) y :=
    (φ.smooth_inv_at 1).contDiffAt.comp y (hΦat.comp y hg.contDiffAt)
  refine ⟨hja, fun u v e => ?_⟩
  have hd1 := ((φ.smooth_at 1).differentiable (by simp) _).hasFDerivAt.comp y
    (hja.differentiableAt (by simp)).hasFDerivAt
  have hd2 := (hΦat.differentiableAt (by simp)).hasFDerivAt.comp y
    (hg.differentiable (by simp) y).hasFDerivAt
  rw [show φ.toFun 1 ∘ strandPatch φ Φ P = Φ ∘ graphLift P from funext toFun_strandPatch] at hd1
  have h1 := hd1.unique hd2
  have h2 : fderiv ℝ (graphLift P) y u = fderiv ℝ (graphLift P) y v :=
    hs.injective_fderiv _ hp (by
      have hu := DFunLike.congr_fun h1 u
      have hv := DFunLike.congr_fun h1 v
      simp only [ContinuousLinearMap.comp_apply] at hu hv
      rw [← hu, ← hv, e])
  have h3 := foot.hasFDerivAt.comp y (hg.differentiable (by simp) y).hasFDerivAt
  rw [show foot ∘ graphLift P = id from funext (foot_graphLift P)] at h3
  have hid := h3.unique (hasFDerivAt_id y)
  have hu := DFunLike.congr_fun hid u
  have hv := DFunLike.congr_fun hid v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
  rw [← hu, ← hv, h2]

lemma exists_strandPatch_eq {r : ℝ} (hr : r ≤ ρ) {x : E} (hx : ‖x‖ = 1)
    (h : φ.toFun 1 x ∈ Φ '' strandColumn (-(2 * δ)) (m + 2 * δ) r) :
    ∃ y : ℝ × ℝ, ‖y‖ ≤ r ∧ strandPatch φ Φ P y = x := by
  obtain ⟨p, hp, e⟩ := h
  refine ⟨foot p, hp.1, ?_⟩
  have hP : p 2 = P (foot p) :=
    (hs.sphere p ⟨hp.1.trans hr, hp.2⟩).1 (by rw [e, φ.left_inv]; exact hx)
  rw [strandPatch, show graphLift P (foot p) = p by
    ext i; fin_cases i <;> simp [graphLift, foot, hP], e, φ.left_inv]

/-- The knot meets the patch at the puncture only. -/
lemma eq_puncture {x : E} (hxr : x ∈ range M.curve) (hx : ‖x‖ = 1)
    (h : φ.toFun 1 x ∈ Φ '' strandColumn (-(2 * δ)) (m + 2 * δ) ρ) : x = M.curve t := by
  obtain ⟨p, hp, e⟩ := h
  obtain ⟨y, hy, rfl⟩ := hs.exists_strandPatch_eq le_rfl hx ⟨p, hp, e⟩
  have := hs.foot_eq hy (hs.column_subset hp) e
  rw [hs.knot p hp (by rw [e, φ.left_inv]; exact hxr)] at this
  rw [← this, hs.strandPatch_zero]

/-- The patch is on the leaf of the puncture. -/
lemma mem_leaf {σ z : E} {D : Set E} (hl : IsLeaf (directedHeight true φ) σ z D)
    (hσ : directedHeight true φ σ < c) (htD : M.curve t ∈ D) {y : ℝ × ℝ} (hy : ‖y‖ ≤ ρ) :
    strandPatch φ Φ P y ∈ D := by
  have hsub : strandPatch φ Φ P '' Metric.closedBall 0 ρ ⊆
      {x | ‖x‖ = 1 ∧ directedHeight true φ σ < directedHeight true φ x} := by
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    refine ⟨hs.norm_strandPatch hw, hσ.trans ?_⟩
    have := (hs.window _ (hs.graphLift_mem hw)).1
    rw [hs.directedHeight_strandPatch hw]
    simpa [graphLift] using this
  have hmem : M.curve t ∈ strandPatch φ Φ P '' Metric.closedBall 0 ρ :=
    ⟨0, by simpa using hs.radius.le, hs.strandPatch_zero⟩
  rw [hl.component] at htD ⊢
  rw [connectedComponentIn_eq htD]
  refine ((convex_closedBall (0 : ℝ × ℝ) ρ).isPreconnected.image _ fun w hw => ?_)
    |>.subset_connectedComponentIn hmem hsub (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hy))
  exact (hs.strandPatch_immersion (mem_closedBall_zero_iff.1 hw)).1.continuousAt.continuousWithinAt

end IsStrandChart

end Canon.BridgeSphere

end
