import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeLeaves
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeSums
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SuThreeFour
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.SuTwoFive

/-!
# The leaf with the graphs of `su(3)` at level four

The test that a closed state has the graphs of this pair at the index `d ^ 2`,
`d = 1 + 2 cos (2 π / 7)`, and the uniqueness of the lattice that has such a truncation.

## Main definitions

* `FarTopology.Subfactor.suThreeFourLeaf`: the test.

## Main results

* `FarTopology.Subfactor.isomorphic_of_suThreeFourLeaf`.
-/

noncomputable section

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap LambdaLattice SmallIndexSubfactors SmallIndexSubfactors.Enumeration

/-- The test for the graphs of `su(3)` at level four. -/
def suThreeFourLeaf : List LevelUnits → Bool :=
  leafFits suThreeFourGraded.sideShape finSumFinEquiv finSumFinEquiv

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}
  {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
  {ll : ℕ → List L'.PrincipalVertex} {ll' : ℕ → List L'.dual.PrincipalVertex}
  {s s' : List LevelUnits}

/-- The weights of the square of `su(3)` at level four are eigenvectors for the modulus. -/
theorem suThreeFourGraded_sum_weight :
    (∀ a, ∑ b, (if suThreeFourGraded.topShape.adj a b then suThreeFourGraded.topShape.weight b
          else 0) = suTwoFiveD * suThreeFourGraded.topShape.weight a) ∧
      ∀ c, ∑ b, (if suThreeFourGraded.bottomShape.adj c b then
          suThreeFourGraded.bottomShape.weight b else 0) =
        suTwoFiveD * suThreeFourGraded.bottomShape.weight c := by
  have hc := suTwoFiveD_cubic
  refine ⟨GradedSquare.sum_weight_topShape _ (fun x => ?_) (fun y => ?_),
    GradedSquare.sum_weight_bottomShape _ (fun u => ?_) (fun z => ?_)⟩
  · fin_cases x <;> simp [suThreeFourTop, suThreeFourG, Fin.sum_univ_five] <;> grind
  · fin_cases y <;> simp [suThreeFourTop, suThreeFourG, Fin.sum_univ_five] <;> grind
  · fin_cases u <;> simp [suThreeFourTop, suThreeFourG, Fin.sum_univ_five] <;> grind
  · fin_cases z <;> simp [suThreeFourTop, suThreeFourG, Fin.sum_univ_five] <;> grind

/-- Lattices with leaves of the shape of `su(3)` at level four are isomorphic. -/
theorem isomorphic_of_suThreeFourLeaf (hst : L.IsStandard) (hst' : L'.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : suThreeFourLeaf s = true)
    (hs' : suThreeFourLeaf s' = true) : L.Isomorphic L' := by
  obtain ⟨-, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp) (by simp)
    suThreeFourGraded_sum_weight.1 suThreeFourGraded_sum_weight.2 h hs
  obtain ⟨-, f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp) (by simp)
    suThreeFourGraded_sum_weight.1 suThreeFourGraded_sum_weight.2 h' hs'
  exact suThreeFourGraded_isomorphic hm hm'

end FarTopology.Subfactor

end
