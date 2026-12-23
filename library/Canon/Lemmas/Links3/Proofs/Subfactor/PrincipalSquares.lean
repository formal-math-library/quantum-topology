/-
The squares of the subfactors of index 3 + √5 in the proofs and their official pairs of graphs.
-/
import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.CyclicSpoke
import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.ThreeSpoke
import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.TwoDTwoSquare
import Canon.Lemmas.Links3.Proofs.Subfactor.GraphSquares
import Canon.Published3.Subfactor.Pair4442
import Canon.Published3.Subfactor.TwoDTwoPair

/-!
# Pairs of principal graphs at index `3 + √5`

The proofs that a subfactor planar algebra with given principal graphs is unique number the vertices
of the graphs by two classes and list the edges in tables.  The tables of `2D2`, of `4442` and of
`3333` are the official graphs, and the squares of the first two are the official pairs with their
duality data, depths and weights.

## Main results

In the namespace `Published3.Links.GraphSquares`:

* `isSquareOf_twoDTwoGraded`, `isSquareOf_twoDTwoDualGraded`: the pair `2D2` and the pair of the
  dual subfactor.
* `isSquareOf_q4442Graded`: the pair `4442`.
* `isTableOf_cyclicSpokeTop`, `isTableOf_q3333Adj`: the spoke graph `3333`.
-/

open FarTopology.Subfactor Published3.Subfactor SmallIndexSubfactors

noncomputable section

namespace Published3.Links.GraphSquares

/-- The numbering of the larger graph of `2D2`: six vertices of even depth and four of odd depth. -/
def twoDTwoEquiv : Fin 6 ⊕ Fin 4 ≃ Fin 10 where
  toFun := Sum.elim ![0, 2, 5, 6, 7, 8] ![1, 3, 4, 9]
  invFun := ![.inl 0, .inr 0, .inl 1, .inr 1, .inr 2, .inl 2, .inl 3, .inl 4, .inl 5, .inr 3]
  left_inv := by decide
  right_inv := by decide

/-- The numbering of the smaller graph of `2D2`. -/
def twoDTwoDualEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8 where
  toFun := Sum.elim ![0, 2, 5, 7] ![1, 4, 3, 6]
  invFun := ![.inl 0, .inr 0, .inl 1, .inr 2, .inr 1, .inl 2, .inr 3, .inl 3]
  left_inv := by decide
  right_inv := by decide

/-- **The larger graph of `2D2`.** -/
theorem isTableOf_twoDTwoTop : IsTableOf twoDTwoGraph twoDTwoTop 0 twoDTwoEquiv :=
  ⟨by decide, by decide⟩

/-- **The smaller graph of `2D2`.** -/
theorem isTableOf_twoDTwoBottom : IsTableOf twoDTwoDualGraph twoDTwoBottom 0 twoDTwoDualEquiv :=
  ⟨by decide, by decide⟩

/-- **The larger graph of `2D2` after duality**: its table lists the edges of the official
four-partite graph that change the algebra on the left. -/
theorem twoDTwoLeft_eq (x : Fin 6) (z : Fin 4) :
    twoDTwoPair.ocneanuGraph.adj ⟨true, twoDTwoEquiv (.inl x)⟩ ⟨false, twoDTwoDualEquiv (.inr z)⟩ =
      if twoDTwoLeft x z then 1 else 0 := by
  revert x z
  decide

/-- **The pair of graphs of `2D2`.** -/
theorem isSquareOf_twoDTwoGraded :
    IsSquareOf twoDTwoPair twoDTwoGraded q4442Modulus twoDTwoEquiv twoDTwoDualEquiv where
  top_eq := isTableOf_twoDTwoTop
  bottom_eq := isTableOf_twoDTwoBottom
  side_eq := by decide
  depth_top := by decide
  depth_bottom := by decide
  weight_top := by
    obtain ⟨-, hi, hP, hd, -⟩ := twoDTwo_relations
    refine isTableOf_twoDTwoTop.isPerronFrobeniusWeight rfl twoDTwoGraded.wX_pos
      twoDTwoGraded.wY_pos (fun x => ?_) fun y => ?_
    · fin_cases x <;> simp [Fin.sum_univ_four, twoDTwoTop, hP] <;> ring
    · fin_cases y <;> simp [Fin.sum_univ_six, twoDTwoTop, hP] <;> grind
  weight_bottom := by
    obtain ⟨-, hi, hP, hd, -⟩ := twoDTwo_relations
    refine isTableOf_twoDTwoBottom.isPerronFrobeniusWeight rfl twoDTwoGraded.wU_pos
      twoDTwoGraded.wZ_pos (fun u => ?_) fun z => ?_
    · fin_cases u <;> simp [Fin.sum_univ_four, twoDTwoBottom, hP] <;> ring
    · fin_cases z <;> simp [Fin.sum_univ_four, twoDTwoBottom, hP] <;> grind

/-- **The pair of graphs of the dual subfactor of `2D2`.** -/
theorem isSquareOf_twoDTwoDualGraded : IsSquareOf twoDTwoPair.exchange
    twoDTwoDualGraded q4442Modulus twoDTwoDualEquiv twoDTwoEquiv :=
  isSquareOf_twoDTwoGraded.exchange _ _

/-- The vertex number `k` on the arm `i` of a spoke graph, for `k` below the length of the arm. -/
def armVertex {n : ℕ} (a : Fin n → ℕ) (i : Fin n) (k : ℕ) : Option (Σ i, Fin (a i)) :=
  if h : k < a i then some ⟨i, ⟨k, h⟩⟩ else none

/-- The numbering of the spoke graph `4442`: eight vertices at even distance from the centre and
seven at odd distance. -/
def q4442Number : Fin 8 ⊕ Fin 7 → Vertex4442 :=
  let v := armVertex ![4, 4, 4, 2]
  Sum.elim ![v 0 3, v 0 1, none, v 1 1, v 2 1, v 3 1, v 1 3, v 2 3]
    ![v 0 2, v 0 0, v 1 0, v 2 0, v 3 0, v 1 2, v 2 2]

/-- The numbering is a bijection. -/
def q4442Equiv : Fin 8 ⊕ Fin 7 ≃ Vertex4442 :=
  Equiv.ofBijective q4442Number (by decide +kernel)

/-- **The spoke graph `4442`.** -/
theorem isTableOf_q4442Top : IsTableOf (pointedSpokeGraph ![4, 4, 4, 2] 0) q4442Top 0 q4442Equiv :=
  ⟨by decide +kernel, by
    change ∀ a b, (pointedSpokeGraph ![4, 4, 4, 2] 0).adj (q4442Number a) (q4442Number b) = _
    decide +kernel⟩

/-- The weights of the spoke graph `4442`. -/
theorem isPerronFrobeniusWeight_q4442 : IsPerronFrobeniusWeight (pointedSpokeGraph ![4, 4, 4, 2] 0)
    q4442Modulus fun v => Sum.elim q4442Graded.wX q4442Graded.wY (q4442Equiv.symm v) := by
  obtain ⟨-, -, hP, hd, hg, -⟩ := q4442_relations
  refine isTableOf_q4442Top.isPerronFrobeniusWeight rfl q4442Graded.wX_pos
    q4442Graded.wY_pos (fun x => ?_) fun y => ?_
  · fin_cases x <;> simp [Fin.sum_univ_seven, q4442Top, q4442Centre, q4442Arm] <;> grind
  · fin_cases y <;> simp [Fin.sum_univ_eight, q4442Top, q4442Centre, q4442Arm] <;> grind

/-- **The pair of graphs `4442`.** -/
theorem isSquareOf_q4442Graded :
    IsSquareOf pair4442 q4442Graded q4442Modulus q4442Equiv q4442Equiv where
  top_eq := isTableOf_q4442Top
  bottom_eq := isTableOf_q4442Top
  side_eq := by
    change ∀ a b, pair4442.ocneanuGraph.adj ⟨true, q4442Number a⟩ ⟨false, q4442Number b⟩ = _
    decide +kernel
  depth_top := by
    change ∀ a, Option.elim (q4442Number a) _ _ = _
    decide +kernel
  depth_bottom := by
    change ∀ a, Option.elim (q4442Number a) _ _ = _
    decide +kernel
  weight_top := isPerronFrobeniusWeight_q4442
  weight_bottom := isPerronFrobeniusWeight_q4442

/-- The numbering of the spoke graph `3333`: eight vertices at odd distance from the centre, and the
centre with the middle vertices of the arms. -/
def spokeNumber : Fin 8 ⊕ Fin 5 → Option (Σ i, Fin ((![3, 3, 3, 3] : Fin 4 → ℕ) i)) :=
  let v := armVertex ![3, 3, 3, 3]
  Sum.elim ![v 0 2, v 0 0, v 1 0, v 2 0, v 3 0, v 1 2, v 2 2, v 3 2]
    ![v 0 1, none, v 1 1, v 2 1, v 3 1]

/-- The numbering is a bijection. -/
def spokeEquiv : Fin 8 ⊕ Fin 5 ≃ Option (Σ i, Fin ((![3, 3, 3, 3] : Fin 4 → ℕ) i)) :=
  Equiv.ofBijective spokeNumber (by decide +kernel)

/-- **The spoke graph `3333`** in the proof for the subfactor with the forked dual graph. -/
theorem isTableOf_cyclicSpokeTop :
    IsTableOf (pointedSpokeGraph ![3, 3, 3, 3] 0) cyclicSpokeTop 0 spokeEquiv :=
  ⟨by decide +kernel, by
    change ∀ a b, (pointedSpokeGraph ![3, 3, 3, 3] 0).adj (spokeNumber a) (spokeNumber b) = _
    decide +kernel⟩

/-- **The spoke graph `3333`** in the proof for the subfactor with all duals fixed. -/
theorem isTableOf_q3333Adj : IsTableOf (pointedSpokeGraph ![3, 3, 3, 3] 0) q3333Adj 0 spokeEquiv :=
  isTableOf_cyclicSpokeTop

end Published3.Links.GraphSquares
