import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.CyclicSpoke
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeLeaves
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeSums

/-!
# The leaves with the graphs of the spoke with one pair of duals and of its dual

The tests that a closed state has the spoke `3333` with one pair of duals and the forked graph as
its graphs, in either order, and the uniqueness of the lattice with such a truncation.

## Main definitions

* `FarTopology.Subfactor.cyclicSpokeLeaf`, `FarTopology.Subfactor.cyclicSpokeDualLeaf`: the tests.

## Main results

* `FarTopology.Subfactor.isomorphic_of_cyclicSpokeLeaf`, and the same for the dual leaf.
-/

noncomputable section

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap LambdaLattice SmallIndexSubfactors SmallIndexSubfactors.Enumeration

/-- The test for the spoke with one pair of duals as principal graph and the forked dual graph. -/
def cyclicSpokeLeaf : List LevelUnits → Bool :=
  leafFits cyclicSpokeGraded.sideShape finSumFinEquiv finSumFinEquiv

/-- The test for the same pair exchanged. -/
def cyclicSpokeDualLeaf : List LevelUnits → Bool :=
  leafFits cyclicSpokeDual.sideShape finSumFinEquiv finSumFinEquiv

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}
  {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
  {ll : ℕ → List L'.PrincipalVertex} {ll' : ℕ → List L'.dual.PrincipalVertex}
  {s s' : List LevelUnits}

/-- The weights of the square of the pair are eigenvectors for `√(3 + √5)`. -/
theorem cyclicSpokeGraded_sum_weight :
    (∀ a, ∑ b, (if cyclicSpokeGraded.topShape.adj a b then cyclicSpokeGraded.topShape.weight b
        else 0) = q4442Modulus * cyclicSpokeGraded.topShape.weight a) ∧
      ∀ c, ∑ b, (if cyclicSpokeGraded.bottomShape.adj c b then
          cyclicSpokeGraded.bottomShape.weight b else 0) = q4442Modulus *
              cyclicSpokeGraded.bottomShape.weight c := by
  obtain ⟨-, -, -, hd2, hdg, -⟩ := q4442_relations
  have hg : q4442Arm = q4442Modulus * (q4442Side - 1) := rfl
  refine ⟨GradedSquare.sum_weight_topShape _ (fun x => ?_) (fun y => ?_),
    GradedSquare.sum_weight_bottomShape _ (fun u => ?_) (fun z => ?_)⟩
  · fin_cases x <;> simp [cyclicSpokeTop, Fin.sum_univ_five] <;> grind
  · fin_cases y <;> simp [cyclicSpokeTop, Fin.sum_univ_eight] <;> grind
  · fin_cases u <;> simp [cyclicSpokeFork, Fin.sum_univ_five] <;> grind
  · fin_cases z <;> simp [cyclicSpokeFork, Fin.sum_univ_six] <;> grind

/-- Lattices with leaves of this shape are isomorphic. -/
theorem isomorphic_of_cyclicSpokeLeaf (hst : L.IsStandard) (hst' : L'.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : cyclicSpokeLeaf s = true)
    (hs' : cyclicSpokeLeaf s' = true) : L.Isomorphic L' := by
  obtain ⟨hd, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp) (by simp)
    cyclicSpokeGraded_sum_weight.1 cyclicSpokeGraded_sum_weight.2 h hs
  obtain ⟨hd', f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp) (by simp)
    cyclicSpokeGraded_sum_weight.1 cyclicSpokeGraded_sum_weight.2 h' hs'
  exact cyclicSpokeGraded_isomorphic (hd.trans hd'.symm) hm hm'

/-- Lattices with leaves of the exchanged shape are isomorphic. -/
theorem isomorphic_of_cyclicSpokeDualLeaf (hst : L.IsStandard) (hst' : L'.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s')
    (hs : cyclicSpokeDualLeaf s = true) (hs' : cyclicSpokeDualLeaf s' = true) :
    L.Isomorphic L' := by
  obtain ⟨hd, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp) (by simp)
    cyclicSpokeGraded_sum_weight.2 cyclicSpokeGraded_sum_weight.1 h hs
  obtain ⟨hd', f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp) (by simp)
    cyclicSpokeGraded_sum_weight.2 cyclicSpokeGraded_sum_weight.1 h' hs'
  exact cyclicSpokeDual_isomorphic (hd.trans hd'.symm) hm hm'

end FarTopology.Subfactor

end
