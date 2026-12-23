import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeLeaves
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeSums
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.FiveSquares

/-!
# The leaves with the graphs of `A₄ < A₅`, `S₄ < S₅` and their duals

The four tests that a closed state has the graphs, weights and vertical edges of one of the
squares, and the uniqueness of the lattice that has such a truncation.

## Main results

* `SmallIndexSubfactors.isomorphic_of_a5Leaf`, `SmallIndexSubfactors.isomorphic_of_s5Leaf`,
  `SmallIndexSubfactors.isomorphic_of_a5DualLeaf`, `SmallIndexSubfactors.isomorphic_of_s5DualLeaf`.
-/

namespace SmallIndexSubfactors

open LambdaLattice Enumeration

/-- The test for the graphs of `A₄ < A₅` with seven even vertices in the first. -/
noncomputable def a5Leaf : List LevelUnits → Bool :=
  leafFits a5Graded.sideShape finSumFinEquiv finSumFinEquiv

/-- The test for the same pair exchanged. -/
noncomputable def a5DualLeaf : List LevelUnits → Bool :=
  leafFits a5Dual.sideShape finSumFinEquiv finSumFinEquiv

/-- The test for the graphs of `S₄ < S₅` with eight even vertices in the first. -/
noncomputable def s5Leaf : List LevelUnits → Bool :=
  leafFits s5Graded.sideShape finSumFinEquiv finSumFinEquiv

/-- The test for the same pair exchanged. -/
noncomputable def s5DualLeaf : List LevelUnits → Bool :=
  leafFits s5Dual.sideShape finSumFinEquiv finSumFinEquiv

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}
  {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
  {ll : ℕ → List L'.PrincipalVertex} {ll' : ℕ → List L'.dual.PrincipalVertex}
  {s s' : List LevelUnits}

/-- The weights of the square of `A₄ < A₅` are eigenvectors for `√5`. -/
theorem a5Graded_sum_weight :
    (∀ a, ∑ b, (if a5Graded.topShape.adj a b then a5Graded.topShape.weight b else 0) =
        √5 * a5Graded.topShape.weight a) ∧
      ∀ c, ∑ b, (if a5Graded.bottomShape.adj c b then a5Graded.bottomShape.weight b else 0) =
        √5 * a5Graded.bottomShape.weight c := by
  have h5 : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)
  refine ⟨a5Graded.sum_weight_topShape (fun x => ?_) (fun y => ?_),
    a5Graded.sum_weight_bottomShape (fun u => ?_) (fun z => ?_)⟩
  · fin_cases x <;> simp [a5Square, a5Top, Fin.sum_univ_succ] <;> ring
  · fin_cases y <;> simp [a5Square, a5Top, Fin.sum_univ_succ, ← mul_assoc, h5] <;> norm_num
  · fin_cases u <;> simp [a5Square, a5Res, Fin.sum_univ_succ] <;> ring
  · fin_cases z <;> simp [a5Square, a5Res, Fin.sum_univ_succ, ← mul_assoc, h5] <;> norm_num

/-- The weights of the square of `S₄ < S₅` are eigenvectors for `√5`. -/
theorem s5Graded_sum_weight :
    (∀ a, ∑ b, (if s5Graded.topShape.adj a b then s5Graded.topShape.weight b else 0) =
        √5 * s5Graded.topShape.weight a) ∧
      ∀ c, ∑ b, (if s5Graded.bottomShape.adj c b then s5Graded.bottomShape.weight b else 0) =
        √5 * s5Graded.bottomShape.weight c := by
  have h5 : √5 * √5 = (5 : ℝ) := Real.mul_self_sqrt (by norm_num)
  refine ⟨s5Graded.sum_weight_topShape (fun x => ?_) (fun y => ?_),
    s5Graded.sum_weight_bottomShape (fun u => ?_) (fun z => ?_)⟩
  · fin_cases x <;> simp [s5Square, s5Adj, Fin.sum_univ_succ] <;> ring
  · fin_cases y <;> simp [s5Square, s5Adj, Fin.sum_univ_succ, ← mul_assoc, h5] <;> norm_num
  · fin_cases u <;> simp [s5Square, s5Res, Fin.sum_univ_succ] <;> ring
  · fin_cases z <;> simp [s5Square, s5Res, Fin.sum_univ_succ, ← mul_assoc, h5] <;> norm_num

/-- Lattices with leaves of the shape of `A₄ < A₅` are isomorphic. -/
theorem isomorphic_of_a5Leaf (hst : L.IsStandard) (hst' : L'.IsStandard) (hd : L.modulus = √5)
    (hd' : L'.modulus = √5) (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : a5Leaf s = true)
    (hs' : a5Leaf s' = true) : L.Isomorphic L' := by
  obtain ⟨-, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp [a5Square])
    (by simp [a5Square]) a5Graded_sum_weight.1 a5Graded_sum_weight.2 h hs
  obtain ⟨-, f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp [a5Square])
    (by simp [a5Square]) a5Graded_sum_weight.1 a5Graded_sum_weight.2 h' hs'
  exact a5Graded_isomorphic (hd.trans hd'.symm) hm hm'

/-- Lattices with leaves of the shape of the dual of `A₄ < A₅` are isomorphic. -/
theorem isomorphic_of_a5DualLeaf (hst : L.IsStandard) (hst' : L'.IsStandard) (hd : L.modulus = √5)
    (hd' : L'.modulus = √5) (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : a5DualLeaf s = true)
    (hs' : a5DualLeaf s' = true) : L.Isomorphic L' := by
  obtain ⟨-, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp [a5Square])
    (by simp [a5Square]) a5Graded_sum_weight.2 a5Graded_sum_weight.1 h hs
  obtain ⟨-, f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp [a5Square])
    (by simp [a5Square]) a5Graded_sum_weight.2 a5Graded_sum_weight.1 h' hs'
  exact a5Dual_isomorphic (hd.trans hd'.symm) hm hm'

/-- Lattices with leaves of the shape of `S₄ < S₅` are isomorphic. -/
theorem isomorphic_of_s5Leaf (hst : L.IsStandard) (hst' : L'.IsStandard) (hd : L.modulus = √5)
    (hd' : L'.modulus = √5) (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : s5Leaf s = true)
    (hs' : s5Leaf s' = true) : L.Isomorphic L' := by
  obtain ⟨-, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp [s5Square])
    (by simp [s5Square]) s5Graded_sum_weight.1 s5Graded_sum_weight.2 h hs
  obtain ⟨-, f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp [s5Square])
    (by simp [s5Square]) s5Graded_sum_weight.1 s5Graded_sum_weight.2 h' hs'
  exact s5Graded_isomorphic (hd.trans hd'.symm) hm hm'

/-- Lattices with leaves of the shape of the dual of `S₄ < S₅` are isomorphic. -/
theorem isomorphic_of_s5DualLeaf (hst : L.IsStandard) (hst' : L'.IsStandard) (hd : L.modulus = √5)
    (hd' : L'.modulus = √5) (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : s5DualLeaf s = true)
    (hs' : s5DualLeaf s' = true) : L.Isomorphic L' := by
  obtain ⟨-, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp [s5Square])
    (by simp [s5Square]) s5Graded_sum_weight.2 s5Graded_sum_weight.1 h hs
  obtain ⟨-, f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp [s5Square])
    (by simp [s5Square]) s5Graded_sum_weight.2 s5Graded_sum_weight.1 h' hs'
  exact s5Dual_isomorphic (hd.trans hd'.symm) hm hm'

end SmallIndexSubfactors
