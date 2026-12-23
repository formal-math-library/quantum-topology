import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.FourFourFourTwo
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeLeaves
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeSums

/-!
# The leaf with the graphs `4442`

The test that a closed state has the graphs of the quadruple spoke `4442` at index `3 + √5`, and
the uniqueness of the lattice that has such a truncation.

## Main definitions

* `FarTopology.Subfactor.q4442Leaf`: the test.

## Main results

* `FarTopology.Subfactor.isomorphic_of_q4442Leaf`.
-/

noncomputable section

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap LambdaLattice SmallIndexSubfactors SmallIndexSubfactors.Enumeration

/-- The test for the graphs `4442`. -/
def q4442Leaf : List LevelUnits → Bool :=
  leafFits q4442Graded.sideShape finSumFinEquiv finSumFinEquiv

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}
  {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
  {ll : ℕ → List L'.PrincipalVertex} {ll' : ℕ → List L'.dual.PrincipalVertex}
  {s s' : List LevelUnits}

/-- The weights of the square of `4442` are eigenvectors for `√(3 + √5)`. -/
theorem q4442Graded_sum_weight :
    (∀ a, ∑ b, (if q4442Graded.topShape.adj a b then q4442Graded.topShape.weight b else 0) =
        q4442Modulus * q4442Graded.topShape.weight a) ∧
      ∀ c, ∑ b, (if q4442Graded.bottomShape.adj c b then q4442Graded.bottomShape.weight b
          else 0) = q4442Modulus * q4442Graded.bottomShape.weight c := by
  obtain ⟨-, -, -, hd2, hdg, -⟩ := q4442_relations
  have hg : q4442Arm = q4442Modulus * (q4442Side - 1) := rfl
  have hG : q4442Centre = 3 * q4442Side := rfl
  refine ⟨GradedSquare.sum_weight_topShape _ (fun x => ?_) (fun y => ?_),
    GradedSquare.sum_weight_bottomShape _ (fun u => ?_) (fun z => ?_)⟩
  · fin_cases x <;> simp [q4442Top, Fin.sum_univ_seven] <;> grind
  · fin_cases y <;> simp [q4442Top, Fin.sum_univ_eight] <;> grind
  · fin_cases u <;> simp [q4442Top, Fin.sum_univ_seven] <;> grind
  · fin_cases z <;> simp [q4442Top, Fin.sum_univ_eight] <;> grind

/-- Lattices with leaves of the shape `4442` are isomorphic. -/
theorem isomorphic_of_q4442Leaf (hst : L.IsStandard) (hst' : L'.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : q4442Leaf s = true)
    (hs' : q4442Leaf s' = true) : L.Isomorphic L' := by
  obtain ⟨hd, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp) (by simp)
    q4442Graded_sum_weight.1 q4442Graded_sum_weight.2 h hs
  obtain ⟨hd', f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp) (by simp)
    q4442Graded_sum_weight.1 q4442Graded_sum_weight.2 h' hs'
  exact q4442Graded_isomorphic (hd.trans hd'.symm) hm hm'

end FarTopology.Subfactor

end
