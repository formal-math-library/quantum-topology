import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.ThirdQuotientPhase
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeRelation.GraphsThree
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeLeaves
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeSums

/-!
# The leaf with the graphs of the third quotient

The test that a closed state has the graphs of the third quotient of the free composition of `A₃`
and `A₄`, the smaller one as principal graph, and what a lattice with such a truncation satisfies.

## Main definitions

* `FarTopology.Subfactor.thirdQuotientLeaf`: the test.

## Main results

* `FarTopology.Subfactor.compositeFinalThree_all_thirdQuotientLeaf`,
  `FarTopology.Subfactor.exists_isShapeMatching_of_thirdQuotientLeaf`.
* `FarTopology.Subfactor.dual_isomorphic_of_thirdQuotientLeaf`: the duals of two standard lattices
  with this leaf are isomorphic.
-/

noncomputable section

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap LambdaLattice SmallIndexSubfactors SmallIndexSubfactors.Enumeration

/-- The test for the graph with six even vertices as principal graph and the other as dual. -/
def thirdQuotientLeaf : List LevelUnits → Bool :=
  leafFits thirdQuotientGraded.sideShape finSumFinEquiv finSumFinEquiv

/-- Both closed states of the search at the third relation pass the test. -/
theorem compositeFinalThree_all_thirdQuotientLeaf :
    compositeFinalThree.all thirdQuotientLeaf = true := by
  decide +kernel

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {lv : ℕ → List L.PrincipalVertex}
  {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}

/-- The weights of the square are eigenvectors for `√(3 + √5)`. -/
theorem thirdQuotientGraded_sum_weight :
    (∀ a, ∑ b, (if thirdQuotientGraded.topShape.adj a b then
        thirdQuotientGraded.topShape.weight b else 0) =
        q4442Modulus * thirdQuotientGraded.topShape.weight a) ∧
      ∀ c, ∑ b, (if thirdQuotientGraded.bottomShape.adj c b then
        thirdQuotientGraded.bottomShape.weight b else 0) =
        q4442Modulus * thirdQuotientGraded.bottomShape.weight c := by
  obtain ⟨-, hi2, -, hd2, -⟩ := twoDTwo_relations
  refine ⟨GradedSquare.sum_weight_topShape _ (fun x => ?_) (fun y => ?_),
    GradedSquare.sum_weight_bottomShape _ (fun u => ?_) (fun z => ?_)⟩
  · fin_cases x <;> simp [thirdQuotientTop, Fin.sum_univ_succ] <;> grind
  · fin_cases y <;> simp [thirdQuotientTop, Fin.sum_univ_succ] <;> grind
  · fin_cases u <;> simp [thirdQuotientBottom, Fin.sum_univ_succ] <;> grind
  · fin_cases z <;> simp [thirdQuotientBottom, Fin.sum_univ_succ] <;> grind

/-- A lattice with a leaf of this shape has modulus `√(3 + √5)` and is matched with the square. -/
theorem exists_isShapeMatching_of_thirdQuotientLeaf (hst : L.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s) (hs : thirdQuotientLeaf s = true) :
    L.modulus = q4442Modulus ∧ ∃ (f : thirdQuotientGraded.topShape.V ≃ L.PrincipalVertex)
      (g : thirdQuotientGraded.bottomShape.V ≃ L.dual.PrincipalVertex),
      IsShapeMatching L thirdQuotientGraded.topShape thirdQuotientGraded.bottomShape
        thirdQuotientGraded.sideShape f g :=
  exists_isShapeMatching_of_leafFits hst (by simp) (by simp) thirdQuotientGraded_sum_weight.1
    thirdQuotientGraded_sum_weight.2 h hs

/-- **Two standard lattices with this leaf have isomorphic duals.** -/
theorem dual_isomorphic_of_thirdQuotientLeaf {𝔅 : Type*} [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅]
    [StarModule ℂ 𝔅] {L' : LambdaLattice 𝔅}
    {ll : ℕ → List L'.PrincipalVertex} {ll' : ℕ → List L'.dual.PrincipalVertex}
    {s' : List LevelUnits} (hst : L.IsStandard) (hst' : L'.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : thirdQuotientLeaf s = true)
    (hs' : thirdQuotientLeaf s' = true) : L.dual.Isomorphic L'.dual := by
  obtain ⟨hd, f, g, hm⟩ := exists_isShapeMatching_of_thirdQuotientLeaf hst h hs
  obtain ⟨hd', f', g', hm'⟩ := exists_isShapeMatching_of_thirdQuotientLeaf hst' h' hs'
  obtain ⟨F, E, ⟨V⟩⟩ := exists_dualFrames hm
  obtain ⟨F', E', ⟨V'⟩⟩ := exists_dualFrames hm'
  exact isomorphic_of_thirdQuotientPhase (hd.trans hd'.symm) V V'
    (thirdQuotientPhase_sq_eq_one V (L.dual_isStandard hst))
    (thirdQuotientPhase_sq_eq_one V' (L'.dual_isStandard hst'))

end FarTopology.Subfactor

end
