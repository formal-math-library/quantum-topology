import Canon.Lemmas.Supplements.CobordismAction.CutFrame
import Canon.Lemmas.Supplements.CobordismAction.FrameStages

/-!
# The frames of the strand region with its positions

The strand region of a standard cell, with the positions round its strands and beads, has the frames
that the cut region has.  The straight path from the frame of space leads to them, through frames.

## Main definitions

* `Supplements.CellFrames.straight`: the straight path to given frames.
* `Supplements.regionFrame`: the frames of the strand region with its positions.
* `Supplements.regionFrames`: the path to them.
-/

open scoped ContDiff Matrix Topology
open HigherBord HigherFusion CobordismSingularities

noncomputable section

namespace Supplements

variable {J : Cell} {len : Fin 3 → ℕ}

namespace CellFrames

variable (L : C(Fin 3 → ℝ, Matrix (Fin 3) (Fin 3) ℝ)) {C : Set (Fin 3 → ℝ)} (hC : IsClosed C)
  (hslab : ∀ y : SpacePoint J.dim, J.InSlab 0 y ∨ J.InSlab 1 y → y.1 ∉ C)
  (hL : ∀ q ∉ C, L q = 1)
  (h : ∀ q, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u, (1 - s) • u + s • L q *ᵥ u = 0 → u = 0)

/-- The straight path from the standard frame to the frames `L` of space, when `L` is standard
outside of a closed set that keeps off the intervals of the first two directions. -/
def straight : CellFrames J where
  frame := ⟨fun p => (1 - (p.1 : ℝ)) • 1 + (p.1 : ℝ) • L p.2.1, by fun_prop⟩
  det_pos p := by
    have hne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ((1 - s) • 1 + s • L p.2.1).det ≠ 0 := fun s hs h0 => by
      obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hu0
      exact hu (h _ s hs u hu0)
    by_contra! hle
    obtain ⟨s, hs, h0⟩ := isPreconnected_Icc.intermediate_value₂ (s := Set.Icc (0 : ℝ) 1)
      p.1.2 (Set.left_mem_Icc.2 zero_le_one)
      (f := fun s : ℝ => ((1 - s) • 1 + s • L p.2.1).det) (g := fun _ => 0)
      (Continuous.continuousOn (by fun_prop)) continuousOn_const hle (by simp)
    exact hne s hs h0
  frame_zero y := by simp
  exists_isOpen := ⟨{y | y.1 ∉ C}, (hC.preimage continuous_fst).isOpen_compl,
    fun y _ hy => hslab y hy, fun y hy s => by simp [hL _ hy, ← add_smul]⟩

/-- The straight path ends at the given frames. -/
theorem straight_one (y : SpacePoint J.dim) :
    (straight L hC hslab hL h).frame (1, y) = L y.1 := by
  simp [straight]

end CellFrames

/-- The value of a vector of the strand region in the framing of the cut region, when the vector
moves with its position. -/
def regionFrame (q : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  cutFrame (cutPosition q) (regionCollapse 1 q) ∘ₗ
    ((fderiv ℝ cutPosition q).prod (fderiv ℝ (regionCollapse 1) q)).toLinearMap

/-- The matrix of this framing. -/
def regionFrameMatrix (q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => regionFrame q (Pi.single j 1) i

/-- The matrix gives the framing. -/
theorem regionFrameMatrix_mulVec (q u : Fin 3 → ℝ) :
    regionFrameMatrix q *ᵥ u = WithLp.ofLp (regionFrame q u) := by
  have h : u = ∑ j, u j • Pi.single j 1 := by
    simpa using (pi_eq_sum_univ' u)
  funext i
  conv_rhs => rw [h]
  simp [Matrix.mulVec, dotProduct, regionFrameMatrix, mul_comm]

/-- The collapse at the end is smooth. -/
theorem contDiff_regionCollapse_one : ContDiff ℝ ∞ (regionCollapse 1) :=
  contDiff_regionCollapse.comp (contDiff_const.prodMk contDiff_id)

/-- The framing is continuous. -/
theorem continuous_regionFrameMatrix : Continuous regionFrameMatrix := by
  have h₁ := contDiff_cutPosition.continuous
  have h₂ := contDiff_regionCollapse_one.continuous
  have h₃ := contDiff_cutPosition.continuous_fderiv (by simp)
  have h₄ := contDiff_regionCollapse_one.continuous_fderiv (by simp)
  have h₅ : ∀ i, Continuous fun q => gapOffset (regionCollapse 1 q i) ^ 2 := fun i =>
    continuous_gapOffset_sq.comp ((continuous_apply i).comp h₂)
  have h₆ : Continuous fun q => strandWeight (regionCollapse 1 q) :=
    Real.smoothTransition.continuous.comp (by fun_prop)
  have h₇ : Continuous fun q => beadWeight (regionCollapse 1 q) :=
    Real.smoothTransition.continuous.comp (by fun_prop)
  have h₈ : Continuous fun q => upperRise (cutPosition q 1) :=
    contDiff_upperRise.continuous.comp (by fun_prop)
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> simp [regionFrameMatrix, regionFrame, cutFrame] <;> fun_prop

/-- Outside of the core the framing is that of space. -/
theorem regionFrameMatrix_of_notMem {q : Fin 3 → ℝ} (hq : q ∉ cutCore) :
    regionFrameMatrix q = 1 := by
  have hO : cutCoreᶜ ∈ 𝓝 q := isClosed_cutCore.isOpen_compl.mem_nhds hq
  have hr : ∀ q' ∉ cutCore, regionCollapse 1 q' = q' := fun q' hq' => regionCollapse_of_le (by
    have : 3 / 4 < gapOffset (q' 0) ^ 2 + gapOffset (q' 1) ^ 2 := not_le.1 hq'
    linarith) 1
  have h₁ : fderiv ℝ cutPosition q = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => ![1, 1, 1, 0, 0, 0, 0])
      (Filter.eventually_of_mem hO fun q' hq' => cutPosition_of_notMem hq'), fderiv_fun_const]
    rfl
  have h₂ : fderiv ℝ (regionCollapse 1) q = .id ℝ _ := by
    rw [Filter.EventuallyEq.fderiv_eq (f := id) (Filter.eventually_of_mem hO hr), fderiv_id]
  have h₃ : strandWeight (regionCollapse 1 q) = 0 := by
    have : 3 / 4 < gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2 := not_le.1 hq
    rw [hr q hq]
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  ext i j
  fin_cases i <;> simp [regionFrameMatrix, regionFrame, cutFrame, h₁, h₂, h₃, Matrix.one_apply,
    Pi.single_apply, eq_comm]

/-- The path of frames of a standard cell from the frame of space to the frame of the strand region
with its positions. -/
def regionFrames (len : Fin 3 → ℕ) : CellFrames (Cell.standard len) :=
  .straight ⟨regionFrameMatrix, continuous_regionFrameMatrix⟩ isClosed_cutCore
    (fun _ => notMem_cutCore_of_inSlab) (fun _ => regionFrameMatrix_of_notMem)
    fun q s hs u h => eq_zero_of_cutFrame_path hs.1 hs.2 fun i => by
      have hi := congrFun h i
      rw [ContinuousMap.coe_mk, regionFrameMatrix_mulVec] at hi
      exact hi

/-- The path ends at the frame of the strand region with its positions. -/
theorem regionFrames_one (y : SpacePoint (Cell.standard len).dim) :
    (regionFrames len).frame (1, y) = regionFrameMatrix y.1 :=
  CellFrames.straight_one _ _ _ _ _ y

end Supplements
