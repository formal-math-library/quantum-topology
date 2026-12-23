import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.CyclicSpoke
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeLeaves
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeSums

/-!
# The forked graph of the spoke `3333` is not both graphs

The dual graph of the pair of the spoke `3333` with one pair of duals forks at depth four into
branches of weights `P - 1`, `P + 1`, `P`. If it were also the principal graph, the two cells
beside the corner at the middle branch would each have square `(P - 1) / (P + 1)`, more than
half, while the row that they share with the corner has square one.

## Main definitions

* `FarTopology.Subfactor.doubleForkGraded`: the square.
* `FarTopology.Subfactor.doubleForkLeaf`: the test.

## Main results

* `FarTopology.Subfactor.false_of_doubleForkLeaf`: no standard lattice passes the test.
-/

noncomputable section

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap LambdaLattice SmallIndexSubfactors SmallIndexSubfactors.Enumeration

/-- The square with the forked graph in both rows. -/
abbrev doubleForkGraded : GradedSquare (Fin 6) (Fin 5) (Fin 5) (Fin 6) where
  top := cyclicSpokeFork
  left := cyclicSpokeFork
  right y u := cyclicSpokeFork u y
  bottom z u := cyclicSpokeFork u z
  wX := cyclicSpokeGraded.wU
  wY := cyclicSpokeGraded.wY
  wZ := cyclicSpokeGraded.wZ
  wU := cyclicSpokeGraded.wU
  dX := cyclicSpokeGraded.dU
  dY := cyclicSpokeGraded.dY
  dZ := cyclicSpokeGraded.dZ
  dU := cyclicSpokeGraded.dU
  x₀ := 0
  u₀ := 0
  dX_base := rfl
  dU_base := rfl
  even_dX := cyclicSpokeGraded.even_dU
  odd_dY := cyclicSpokeGraded.odd_dY
  odd_dZ := cyclicSpokeGraded.odd_dZ
  even_dU := cyclicSpokeGraded.even_dU
  dist_top := by decide
  dist_bottom := by decide
  dist_left := by decide
  dist_right := by decide
  wX_pos := cyclicSpokeGraded.wU_pos
  wY_pos := cyclicSpokeGraded.wY_pos
  wZ_pos := cyclicSpokeGraded.wZ_pos
  wU_pos := cyclicSpokeGraded.wU_pos

/-- The test for this pair of graphs. -/
def doubleForkLeaf : List LevelUnits → Bool :=
  leafFits doubleForkGraded.sideShape finSumFinEquiv finSumFinEquiv

/-- The weights are eigenvectors for `√(3 + √5)`. -/
theorem doubleForkGraded_sum_weight :
    (∀ a, ∑ b, (if doubleForkGraded.topShape.adj a b then doubleForkGraded.topShape.weight b
        else 0) = q4442Modulus * doubleForkGraded.topShape.weight a) ∧
      ∀ c, ∑ b, (if doubleForkGraded.bottomShape.adj c b then
          doubleForkGraded.bottomShape.weight b else 0) =
        q4442Modulus * doubleForkGraded.bottomShape.weight c := by
  obtain ⟨-, -, -, hd2, hdg, -⟩ := q4442_relations
  have hg : q4442Arm = q4442Modulus * (q4442Side - 1) := rfl
  refine ⟨GradedSquare.sum_weight_topShape _ (fun x => ?_) (fun y => ?_),
    GradedSquare.sum_weight_bottomShape _ (fun u => ?_) (fun z => ?_)⟩
  · fin_cases x <;> simp [cyclicSpokeFork, Fin.sum_univ_five] <;> grind
  · fin_cases y <;> simp [cyclicSpokeFork, Fin.sum_univ_six] <;> grind
  · fin_cases u <;> simp [cyclicSpokeFork, Fin.sum_univ_five] <;> grind
  · fin_cases z <;> simp [cyclicSpokeFork, Fin.sum_univ_six] <;> grind

/-- The square has no biunitary family. -/
theorem not_isBiunitary_doubleForkGraded (W : Cells (Fin 6) (Fin 5) (Fin 5) (Fin 6)) :
    ¬ doubleForkGraded.toSquare.IsBiunitary W := by
  intro hW
  obtain ⟨hP, hd, -, hd2, -⟩ := q4442_relations
  have hg : q4442Arm = q4442Modulus * (q4442Side - 1) := rfl
  have hP1 : q4442Side + 1 ≠ 0 := by linarith
  have side : ∀ y : Fin 5, y = 2 ∨ y = 3 →
      ‖W 3 3 1 y‖ ^ 2 * (q4442Side + 1) = q4442Side - 1 := by
    intro y hy
    have h := hW.sum_norm_sq_X 1 y 3 (by rcases hy with rfl | rfl <;> decide)
      (by rcases hy with rfl | rfl <;> decide)
    rcases hy with rfl | rfl <;>
      simp (disch := decide) [Fin.sum_univ_six, hW.eq_zero] at h <;>
      rw [hg] at h <;> field_simp at h <;>
      exact mul_left_cancel₀ hP1 (by linear_combination h + (q4442Side - 1) * hd2)
  have h := hW.sum_norm_sq_Y 3 3 1 (by decide) (by decide)
  simp (disch := decide) [Fin.sum_univ_five, hW.eq_zero] at h
  nlinarith [side 2 (.inl rfl), side 3 (.inr rfl), sq_nonneg ‖W 3 3 1 1‖, h]

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
  {s : List LevelUnits}

/-- **No standard lattice has the forked graph as both graphs.** -/
theorem false_of_doubleForkLeaf (hst : L.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s) (hs : doubleForkLeaf s = true) :
    False := by
  obtain ⟨-, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp) (by simp)
    doubleForkGraded_sum_weight.1 doubleForkGraded_sum_weight.2 h hs
  obtain ⟨F, E, -, -, ⟨V⟩⟩ := hm.exists_frames
  exact not_isBiunitary_doubleForkGraded _ (doubleForkGraded.isBiunitary_values V)

end FarTopology.Subfactor

end
