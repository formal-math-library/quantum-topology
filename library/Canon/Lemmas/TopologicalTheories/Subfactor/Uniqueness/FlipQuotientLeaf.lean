import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.FlipQuotientPhase
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeLeaves
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeSums

/-!
# The leaf with the graphs of the quotient with `k = 2`

The test that a closed state has the two graphs of the quotient of the free composition of `A₃`
and `A₄` with `k = 2`, the one with univalent vertices at depth two as principal graph, and the
shape matching of a lattice with such a truncation.

## Main definitions

* `FarTopology.Subfactor.flipQuotientLeaf`: the test.

## Main results

* `FarTopology.Subfactor.modulus_eq_of_flipQuotientLeaf`: a leaf fixes the modulus.
* `FarTopology.Subfactor.isomorphic_of_flipQuotientLeaf`: two such lattices are isomorphic.
-/

noncomputable section

namespace FarTopology.Subfactor

open _root_.Subfactor.Gap LambdaLattice SmallIndexSubfactors SmallIndexSubfactors.Enumeration

/-- The test for the two graphs of the quotient. -/
def flipQuotientLeaf : List LevelUnits → Bool :=
  leafFits flipQuotientGraded.sideShape finSumFinEquiv finSumFinEquiv

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {lv : ℕ → List L.PrincipalVertex}
  {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}

/-- The weights of the square are eigenvectors for `√(3 + √5)`. -/
theorem flipQuotientGraded_sum_weight :
    (∀ a, ∑ b, (if flipQuotientGraded.topShape.adj a b then flipQuotientGraded.topShape.weight b
        else 0) = q4442Modulus * flipQuotientGraded.topShape.weight a) ∧
      ∀ c, ∑ b, (if flipQuotientGraded.bottomShape.adj c b then
          flipQuotientGraded.bottomShape.weight b else 0) =
        q4442Modulus * flipQuotientGraded.bottomShape.weight c := by
  obtain ⟨-, hi2, hP, hd2, -⟩ := twoDTwo_relations
  refine ⟨GradedSquare.sum_weight_topShape _ (fun x => ?_) (fun y => ?_),
    GradedSquare.sum_weight_bottomShape _ (fun u => ?_) (fun z => ?_)⟩
  · fin_cases x <;> simp [flipQuotientTop, Fin.sum_univ_four] <;> grind
  · fin_cases y <;> simp [flipQuotientTop, Fin.sum_univ_five] <;> grind
  · fin_cases u <;> simp [flipQuotientBottom, Fin.sum_univ_four] <;> grind
  · fin_cases z <;> simp [flipQuotientBottom, Fin.sum_univ_eight] <;> grind

/-- A lattice with a leaf of this shape has modulus `√(3 + √5)`. -/
theorem modulus_eq_of_flipQuotientLeaf (hst : L.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s) (hs : flipQuotientLeaf s = true) :
    L.modulus = q4442Modulus :=
  (exists_isShapeMatching_of_leafFits hst (by simp) (by simp) flipQuotientGraded_sum_weight.1
    flipQuotientGraded_sum_weight.2 h hs).1

/-- **Uniqueness.** Two standard λ-lattices with such leaves are isomorphic. -/
theorem isomorphic_of_flipQuotientLeaf {L' : LambdaLattice 𝔅}
    {ll : ℕ → List L'.PrincipalVertex} {ll' : ℕ → List L'.dual.PrincipalVertex}
    {s' : List LevelUnits} (hst : L.IsStandard) (hst' : L'.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : flipQuotientLeaf s = true)
    (hs' : flipQuotientLeaf s' = true) : L.Isomorphic L' := by
  obtain ⟨hd, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp) (by simp)
    flipQuotientGraded_sum_weight.1 flipQuotientGraded_sum_weight.2 h hs
  obtain ⟨hd', f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp) (by simp)
    flipQuotientGraded_sum_weight.1 flipQuotientGraded_sum_weight.2 h' hs'
  obtain ⟨F, E, -, -, ⟨V⟩⟩ := hm.exists_frames
  obtain ⟨F', E', -, -, ⟨V'⟩⟩ := hm'.exists_frames
  exact flipQuotientGraded_isomorphic (hd.trans hd'.symm) V V' (flipQuotientPhase_sq V hd hst)
    (flipQuotientPhase_sq V' hd' hst')

end FarTopology.Subfactor

end
