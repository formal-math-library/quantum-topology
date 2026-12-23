import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeLeaves
import Canon.Lemmas.SmallIndexSubfactors.Completeness.ShapeSums
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.AsaedaHaagerup
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.ExtendedHaagerup
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.Haagerup
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.QuadrupleSquare

/-!
# The leaves with the graphs of exotic subfactors of index below five

The tests that a closed state has the graphs of the Haagerup, the extended Haagerup or the
Asaeda–Haagerup pair or of their duals, or those of `2221`, and the uniqueness of the lattice that
has such a truncation; for `2221`, of three lattices two are isomorphic. A state that passes a
test fixes the modulus.

## Main definitions

* `SmallIndexSubfactors.ehIndex`: the root above four of `X³ - 8 X² + 17 X - 5`.

## Main results

* `SmallIndexSubfactors.isomorphic_of_haagerupLeaf`, `SmallIndexSubfactors.isomorphic_of_ehLeaf`,
  `SmallIndexSubfactors.isomorphic_of_ahLeaf` and the same for the duals.
* `SmallIndexSubfactors.isomorphic_of_three_q2221Leaf`.
-/

noncomputable section

namespace SmallIndexSubfactors

open LambdaLattice Enumeration

/-- The cubic of the extended Haagerup index has a root above four. -/
theorem exists_isExtendedHaagerupIndex : ∃ D, IsExtendedHaagerupIndex D := by
  obtain ⟨D, hD, h⟩ := intermediate_value_Icc (show (4 : ℝ) ≤ 9 / 2 by norm_num)
    (f := fun x => x ^ 3 - 8 * x ^ 2 + 17 * x - 5) (by fun_prop)
    (show (0 : ℝ) ∈ Set.Icc _ _ by norm_num)
  refine ⟨D, lt_of_le_of_ne hD.1 fun e => ?_, h⟩
  subst e
  norm_num at h

/-- The index of the extended Haagerup subfactor, the only number above four that is a root of
`X³ - 8 X² + 17 X - 5` (see `IsExtendedHaagerupIndex.eq`). -/
def ehIndex : ℝ :=
  exists_isExtendedHaagerupIndex.choose

/-- The defining property of `ehIndex`. -/
theorem isExtendedHaagerupIndex_ehIndex : IsExtendedHaagerupIndex ehIndex :=
  exists_isExtendedHaagerupIndex.choose_spec

/-- The square of the extended Haagerup pair at its index. -/
abbrev ehPair : GradedSquare (Fin 8) (Fin 6) (Fin 6) (Fin 6) :=
  ehGraded ehIndex isExtendedHaagerupIndex_ehIndex

/-- The square of the exchanged pair. -/
abbrev ehPairDual : GradedSquare (Fin 6) (Fin 6) (Fin 6) (Fin 8) :=
  ehDual ehIndex isExtendedHaagerupIndex_ehIndex

/-- The test for the graphs of the Haagerup pair. -/
def haagerupLeaf : List LevelUnits → Bool :=
  leafFits haagerupGraded.sideShape finSumFinEquiv finSumFinEquiv

/-- The test for the same pair exchanged. -/
def haagerupDualLeaf : List LevelUnits → Bool :=
  leafFits haagerupDual.sideShape finSumFinEquiv finSumFinEquiv

/-- The test for the graphs of the extended Haagerup pair. -/
def ehLeaf : List LevelUnits → Bool :=
  leafFits ehPair.sideShape finSumFinEquiv finSumFinEquiv

/-- The test for the same pair exchanged. -/
def ehDualLeaf : List LevelUnits → Bool :=
  leafFits ehPairDual.sideShape finSumFinEquiv finSumFinEquiv

/-- The test for the graphs of the Asaeda–Haagerup pair. -/
def ahLeaf : List LevelUnits → Bool :=
  leafFits ahGraded.sideShape finSumFinEquiv finSumFinEquiv

/-- The test for the same pair exchanged. -/
def ahDualLeaf : List LevelUnits → Bool :=
  leafFits ahDual.sideShape finSumFinEquiv finSumFinEquiv

/-- The test for the graphs `2221`. -/
def q2221Leaf : List LevelUnits → Bool :=
  leafFits q2221Graded.sideShape finSumFinEquiv finSumFinEquiv

variable {𝔄 𝔅 ℭ : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  [Ring ℭ] [StarRing ℭ] [Algebra ℂ ℭ] [StarModule ℂ ℭ]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅} {L'' : LambdaLattice ℭ}
  {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
  {ll : ℕ → List L'.PrincipalVertex} {ll' : ℕ → List L'.dual.PrincipalVertex}
  {lw : ℕ → List L''.PrincipalVertex} {lw' : ℕ → List L''.dual.PrincipalVertex}
  {s s' s'' : List LevelUnits}

/-- The weights of the square of the Haagerup pair are eigenvectors. -/
theorem haagerupGraded_sum_weight :
    (∀ a, ∑ b, (if haagerupGraded.topShape.adj a b then haagerupGraded.topShape.weight b
          else 0) = √haagerupD * haagerupGraded.topShape.weight a) ∧
      ∀ c, ∑ b, (if haagerupGraded.bottomShape.adj c b then haagerupGraded.bottomShape.weight b
          else 0) = √haagerupD * haagerupGraded.bottomShape.weight c := by
  have h4 : 4 < haagerupD := four_lt_haagerupD
  have hq : haagerupD ^ 2 = 5 * haagerupD - 3 := by
    have h13 : √13 ^ 2 = (13 : ℝ) := Real.sq_sqrt (by norm_num)
    unfold haagerupD
    linear_combination h13 / 4
  have hs : √haagerupD * √haagerupD = haagerupD := Real.mul_self_sqrt (by linarith)
  refine ⟨GradedSquare.sum_weight_topShape _ (fun x => ?_) (fun y => ?_),
    GradedSquare.sum_weight_bottomShape _ (fun u => ?_) (fun z => ?_)⟩
  · fin_cases x <;> simp [haagerupSquare, haagerupTop, Fin.sum_univ_succ] <;> grind
  · fin_cases y <;> simp [haagerupSquare, haagerupTop, Fin.sum_univ_succ, ← mul_assoc, hs]
    grind
  · fin_cases u <;> simp [haagerupSquare, haagerupRes, Fin.sum_univ_succ] <;> grind
  · fin_cases z <;> simp [haagerupSquare, haagerupRes, Fin.sum_univ_succ, ← mul_assoc, hs]
    grind

/-- The weights of the square of the extended Haagerup pair are eigenvectors. -/
theorem ehGraded_sum_weight :
    (∀ a, ∑ b, (if ehPair.topShape.adj a b then ehPair.topShape.weight b else 0) =
        √ehIndex * ehPair.topShape.weight a) ∧
      ∀ c, ∑ b, (if ehPair.bottomShape.adj c b then ehPair.bottomShape.weight b else 0) =
        √ehIndex * ehPair.bottomShape.weight c := by
  have h4 : 4 < ehIndex := isExtendedHaagerupIndex_ehIndex.four_lt
  have hq := isExtendedHaagerupIndex_ehIndex.root
  have hs : √ehIndex * √ehIndex = ehIndex := Real.mul_self_sqrt (by linarith)
  refine ⟨GradedSquare.sum_weight_topShape _ (fun x => ?_) (fun y => ?_),
    GradedSquare.sum_weight_bottomShape _ (fun u => ?_) (fun z => ?_)⟩
  · fin_cases x <;> simp [ehSquare, ehTop, ehBranch, ehEnd, Fin.sum_univ_succ] <;> grind
  · fin_cases y <;> simp [ehSquare, ehTop, ehBranch, ehEnd, Fin.sum_univ_succ, ← mul_assoc, hs] <;>
      grind
  · fin_cases u <;> simp [ehSquare, ehRes, ehBranch, ehEnd, Fin.sum_univ_succ] <;> grind
  · fin_cases z <;> simp [ehSquare, ehRes, ehBranch, ehEnd, Fin.sum_univ_succ, ← mul_assoc, hs] <;>
      grind

/-- The weights of the square of the Asaeda–Haagerup pair are eigenvectors. -/
theorem ahGraded_sum_weight :
    (∀ a, ∑ b, (if ahGraded.topShape.adj a b then ahGraded.topShape.weight b else 0) =
        √ahD * ahGraded.topShape.weight a) ∧
      ∀ c, ∑ b, (if ahGraded.bottomShape.adj c b then ahGraded.bottomShape.weight b else 0) =
        √ahD * ahGraded.bottomShape.weight c := by
  have h4 : 4 < ahD := four_lt_ahD
  have hq := ahD_sq
  have hs : √ahD * √ahD = ahD := Real.mul_self_sqrt (by linarith)
  refine ⟨GradedSquare.sum_weight_topShape _ (fun x => ?_) (fun y => ?_),
    GradedSquare.sum_weight_bottomShape _ (fun u => ?_) (fun z => ?_)⟩
  · fin_cases x <;> simp [ahSquare, ahTop, Fin.sum_univ_succ] <;> grind
  · fin_cases y <;> simp [ahSquare, ahTop, Fin.sum_univ_succ, ← mul_assoc, hs] <;>
      grind
  · fin_cases u <;> simp [ahSquare, ahRes, Fin.sum_univ_succ] <;> grind
  · fin_cases z <;> simp [ahSquare, ahRes, Fin.sum_univ_succ, ← mul_assoc, hs] <;>
      grind

/-- The weights of the square of `2221` are eigenvectors. -/
theorem q2221Graded_sum_weight :
    (∀ a, ∑ b, (if q2221Graded.topShape.adj a b then q2221Graded.topShape.weight b else 0) =
        q2221Modulus * q2221Graded.topShape.weight a) ∧
      ∀ c, ∑ b, (if q2221Graded.bottomShape.adj c b then q2221Graded.bottomShape.weight b
          else 0) = q2221Modulus * q2221Graded.bottomShape.weight c := by
  obtain ⟨h0, -, heq⟩ := q2221Modulus_spec
  refine ⟨GradedSquare.sum_weight_topShape _ (fun x => ?_) (fun y => ?_),
    GradedSquare.sum_weight_bottomShape _ (fun u => ?_) (fun z => ?_)⟩
  · fin_cases x <;> simp [q2221Square, q2221Top, q2221Centre, Fin.sum_univ_succ]
    grind
  · fin_cases y <;> simp [q2221Square, q2221Top, q2221Centre, Fin.sum_univ_succ] <;> grind
  · fin_cases u <;> simp [q2221Square, q2221Top, q2221Centre, Fin.sum_univ_succ]
    grind
  · fin_cases z <;> simp [q2221Square, q2221Top, q2221Centre, Fin.sum_univ_succ] <;> grind

/-- Lattices with leaves of the shape of the Haagerup pair are isomorphic. -/
theorem isomorphic_of_haagerupLeaf (hst : L.IsStandard) (hst' : L'.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : haagerupLeaf s = true)
    (hs' : haagerupLeaf s' = true) : L.Isomorphic L' := by
  obtain ⟨hd, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp [haagerupSquare])
    (by simp [haagerupSquare]) haagerupGraded_sum_weight.1 haagerupGraded_sum_weight.2 h hs
  obtain ⟨hd', f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp [haagerupSquare])
    (by simp [haagerupSquare]) haagerupGraded_sum_weight.1 haagerupGraded_sum_weight.2 h' hs'
  exact haagerupGraded_isomorphic (hd.trans hd'.symm) hm hm'

/-- Lattices with leaves of the shape of the dual of the Haagerup pair are isomorphic. -/
theorem isomorphic_of_haagerupDualLeaf (hst : L.IsStandard) (hst' : L'.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : haagerupDualLeaf s = true)
    (hs' : haagerupDualLeaf s' = true) : L.Isomorphic L' := by
  obtain ⟨hd, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp [haagerupSquare])
    (by simp [haagerupSquare]) haagerupGraded_sum_weight.2 haagerupGraded_sum_weight.1 h hs
  obtain ⟨hd', f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp [haagerupSquare])
    (by simp [haagerupSquare]) haagerupGraded_sum_weight.2 haagerupGraded_sum_weight.1 h' hs'
  exact haagerupDual_isomorphic (hd.trans hd'.symm) hm hm'

/-- Lattices with leaves of the shape of the extended Haagerup pair are isomorphic. -/
theorem isomorphic_of_ehLeaf (hst : L.IsStandard) (hst' : L'.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : ehLeaf s = true)
    (hs' : ehLeaf s' = true) : L.Isomorphic L' := by
  obtain ⟨hd, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp [ehSquare])
    (by simp [ehSquare]) ehGraded_sum_weight.1 ehGraded_sum_weight.2 h hs
  obtain ⟨hd', f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp [ehSquare])
    (by simp [ehSquare]) ehGraded_sum_weight.1 ehGraded_sum_weight.2 h' hs'
  exact ehGraded_isomorphic isExtendedHaagerupIndex_ehIndex (hd.trans hd'.symm) hm hm'

/-- Lattices with leaves of the shape of the dual of the extended Haagerup pair are isomorphic. -/
theorem isomorphic_of_ehDualLeaf (hst : L.IsStandard) (hst' : L'.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : ehDualLeaf s = true)
    (hs' : ehDualLeaf s' = true) : L.Isomorphic L' := by
  obtain ⟨hd, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp [ehSquare])
    (by simp [ehSquare]) ehGraded_sum_weight.2 ehGraded_sum_weight.1 h hs
  obtain ⟨hd', f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp [ehSquare])
    (by simp [ehSquare]) ehGraded_sum_weight.2 ehGraded_sum_weight.1 h' hs'
  exact ehDual_isomorphic isExtendedHaagerupIndex_ehIndex (hd.trans hd'.symm) hm hm'

/-- Lattices with leaves of the shape of the Asaeda–Haagerup pair are isomorphic. -/
theorem isomorphic_of_ahLeaf (hst : L.IsStandard) (hst' : L'.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : ahLeaf s = true)
    (hs' : ahLeaf s' = true) : L.Isomorphic L' := by
  obtain ⟨hd, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp [ahSquare])
    (by simp [ahSquare]) ahGraded_sum_weight.1 ahGraded_sum_weight.2 h hs
  obtain ⟨hd', f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp [ahSquare])
    (by simp [ahSquare]) ahGraded_sum_weight.1 ahGraded_sum_weight.2 h' hs'
  exact ahGraded_isomorphic (hd.trans hd'.symm) hm hm'

/-- Lattices with leaves of the shape of the dual of the Asaeda–Haagerup pair are isomorphic. -/
theorem isomorphic_of_ahDualLeaf (hst : L.IsStandard) (hst' : L'.IsStandard)
    (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s') (hs : ahDualLeaf s = true)
    (hs' : ahDualLeaf s' = true) : L.Isomorphic L' := by
  obtain ⟨hd, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp [ahSquare])
    (by simp [ahSquare]) ahGraded_sum_weight.2 ahGraded_sum_weight.1 h hs
  obtain ⟨hd', f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp [ahSquare])
    (by simp [ahSquare]) ahGraded_sum_weight.2 ahGraded_sum_weight.1 h' hs'
  exact ahDual_isomorphic (hd.trans hd'.symm) hm hm'

/-- Of three lattices with leaves of the shape `2221` two are isomorphic. -/
theorem isomorphic_of_three_q2221Leaf (hst : L.IsStandard) (hst' : L'.IsStandard)
    (hst'' : L''.IsStandard) (h : IsTruncationFrom (depthMatching L hst) 0 lv lv' s)
    (h' : IsTruncationFrom (depthMatching L' hst') 0 ll ll' s')
    (h'' : IsTruncationFrom (depthMatching L'' hst'') 0 lw lw' s'') (hs : q2221Leaf s = true)
    (hs' : q2221Leaf s' = true) (hs'' : q2221Leaf s'' = true) :
    L.Isomorphic L' ∨ L.Isomorphic L'' ∨ L'.Isomorphic L'' := by
  obtain ⟨hd, f, g, hm⟩ := exists_isShapeMatching_of_leafFits hst (by simp [q2221Square])
    (by simp [q2221Square]) q2221Graded_sum_weight.1 q2221Graded_sum_weight.2 h hs
  obtain ⟨hd', f', g', hm'⟩ := exists_isShapeMatching_of_leafFits hst' (by simp [q2221Square])
    (by simp [q2221Square]) q2221Graded_sum_weight.1 q2221Graded_sum_weight.2 h' hs'
  obtain ⟨hd'', f'', g'', hm''⟩ := exists_isShapeMatching_of_leafFits hst'' (by simp [q2221Square])
    (by simp [q2221Square]) q2221Graded_sum_weight.1 q2221Graded_sum_weight.2 h'' hs''
  exact q2221_isomorphic_of_three (hd.trans hd'.symm) (hd.trans hd''.symm) hm hm' hm''

end SmallIndexSubfactors

end
