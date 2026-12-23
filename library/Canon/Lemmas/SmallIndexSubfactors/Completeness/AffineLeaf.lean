import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeLeaves
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeSums
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.AffineUniqueness

/-!
# The leaf with the graphs of `ℤ/4 < AGL(1, 5)`

The test that a closed state has the graphs, weights and vertical edges of the square of
`AGL(1, 5)`, and the uniqueness of the lattice that has such a truncation.

## Main results

* `SmallIndexSubfactors.isomorphic_of_aglLeaf`.
-/

namespace SmallIndexSubfactors

open LambdaLattice Enumeration

/-- The test for the graphs of `ℤ/4 < AGL(1, 5)`. -/
noncomputable def aglLeaf : List LevelUnits → Bool :=
  leafFits affineGraded.sideShape finSumFinEquiv finSumFinEquiv

/-- The weights of the square of `AGL(1, 5)` are eigenvectors for `√5`. -/
theorem affineGraded_sum_weight :
    (∀ a, ∑ b, (if affineGraded.topShape.adj a b then affineGraded.topShape.weight b else 0) =
        √5 * affineGraded.topShape.weight a) ∧
      ∀ c, ∑ b, (if affineGraded.bottomShape.adj c b then
          affineGraded.bottomShape.weight b else 0) = √5 * affineGraded.bottomShape.weight c := by
  have h5 : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)
  refine ⟨affineGraded.sum_weight_topShape (fun x => ?_) (fun y => ?_),
    affineGraded.sum_weight_bottomShape (fun u => ?_) (fun z => ?_)⟩
  · fin_cases x <;> simp [affineSquare, affineAdj, Fin.sum_univ_succ]
    ring
  · fin_cases y <;> simp [affineSquare, affineAdj, Fin.sum_univ_succ, h5] <;> norm_num
  · fin_cases u <;> simp [affineSquare, affineAdj, Fin.sum_univ_succ]
    ring
  · fin_cases z <;> simp [affineSquare, affineAdj, Fin.sum_univ_succ, h5] <;> norm_num

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}
  {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
  {ll : ℕ → List L'.PrincipalVertex} {ll' : ℕ → List L'.dual.PrincipalVertex}
  {s s' : List LevelUnits}

/-- Lattices with leaves of the shape of `ℤ/4 < AGL(1, 5)` are isomorphic. -/
theorem isomorphic_of_aglLeaf (hst : L.IsStandard) (hst' : L'.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : aglLeaf s = true)
    (hs' : aglLeaf s' = true) : L.Isomorphic L' := by
  obtain ⟨-, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp [affineSquare])
    (by simp [affineSquare]) affineGraded_sum_weight.1 affineGraded_sum_weight.2 h hs
  obtain ⟨-, f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp [affineSquare])
    (by simp [affineSquare]) affineGraded_sum_weight.1 affineGraded_sum_weight.2 h' hs'
  exact affineGraded_isomorphic hst hst' hm hm'

end SmallIndexSubfactors
