import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeLeaves
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeSums
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.GHJ

/-!
# The leaf with the graphs `3311`

The test that a closed state has the graph `3311` in both rows; of three lattices that have such
a truncation two are isomorphic.

## Main results

* `SmallIndexSubfactors.isomorphic_of_three_ghjLeaf`.
-/

noncomputable section

namespace SmallIndexSubfactors

open LambdaLattice Enumeration

/-- The test for the graphs `3311`. -/
def ghjLeaf : List LevelUnits → Bool :=
  leafFits ghjGraded.sideShape finSumFinEquiv finSumFinEquiv

/-- The weights of the square of `3311` are eigenvectors. -/
theorem ghjGraded_sum_weight :
    (∀ a, ∑ b, (if ghjGraded.topShape.adj a b then ghjGraded.topShape.weight b else 0) =
        √ghjD * ghjGraded.topShape.weight a) ∧
      ∀ c, ∑ b, (if ghjGraded.bottomShape.adj c b then ghjGraded.bottomShape.weight b else 0) =
        √ghjD * ghjGraded.bottomShape.weight c := by
  have h4 := four_lt_ghjD
  have hq := ghjD_sq
  have hs : √ghjD * √ghjD = ghjD := Real.mul_self_sqrt (by linarith)
  refine ⟨GradedSquare.sum_weight_topShape _ (fun x => ?_) (fun y => ?_),
    GradedSquare.sum_weight_bottomShape _ (fun u => ?_) (fun z => ?_)⟩
  · fin_cases x <;> simp [ghjAdj, Fin.sum_univ_succ] <;> grind
  · fin_cases y <;> simp [ghjAdj, Fin.sum_univ_succ, ← mul_assoc, hs]
    grind
  · fin_cases u <;> simp [ghjAdj, Fin.sum_univ_succ] <;> grind
  · fin_cases z <;> simp [ghjAdj, Fin.sum_univ_succ, ← mul_assoc, hs]
    grind

variable {𝔅 : Fin 3 → Type*} [∀ i, Ring (𝔅 i)] [∀ i, StarRing (𝔅 i)] [∀ i, Algebra ℂ (𝔅 i)]
  [∀ i, StarModule ℂ (𝔅 i)] {M : ∀ i, LambdaLattice (𝔅 i)}
  {lv : ∀ i, ℕ → List (M i).PrincipalVertex} {lv' : ∀ i, ℕ → List (M i).dual.PrincipalVertex}
  {s : Fin 3 → List LevelUnits}

/-- Of three lattices with leaves of the shape `3311` two are isomorphic. -/
theorem isomorphic_of_three_ghjLeaf (hst : ∀ i, (M i).IsStandard)
    (h : ∀ i, IsTruncationFrom (depthMatching (M i) (hst i)) 0 (lv i) (lv' i) (s i))
    (hs : ∀ i, ghjLeaf (s i) = true) : ∃ i j, i ≠ j ∧ (M i).Isomorphic (M j) := by
  choose hd p q hm using fun i => exists_isShapeMatching_of_leafFits (hst i) (by simp)
    (by simp) ghjGraded_sum_weight.1 ghjGraded_sum_weight.2 (h i) (hs i)
  exact ghj_isomorphic_of_three hst (fun i j => (hd i).trans (hd j).symm) hm

end SmallIndexSubfactors

end
