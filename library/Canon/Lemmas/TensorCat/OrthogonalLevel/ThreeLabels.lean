/-
The eight labels of the completed orthogonal label set at rank and level three.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.CompletedLabels
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.BoxParity
import Mathlib.Data.List.GetD

/-!
# The labels of `O(3)` at level three

The completed label set `completedLabels 3 3` consists of the diagrams
`∅, [1], [1,1], [2], [2,1], [3], [1,1,1], [2,2]`.  They are the pairs of one of the four labels
of `SO(3)` at level three and a sign, the sign being the parity of the number of boxes.

* `TensorCat.OrthogonalLevel.threeLabel`: the diagram of a pair;
* `TensorCat.OrthogonalLevel.completedLabels_three_eq_range`: these are all labels;
* `TensorCat.OrthogonalLevel.adjacent_threeLabel_iff`: the one-box rule is the product of the
  fusion rule of the three-dimensional object and the change of sign.
-/

open TubaWenzl

namespace TensorCat.OrthogonalLevel

/-- The fusion rule of the three-dimensional object of `SO(3)` at level three: `c` occurs in
`a ⊗ 1`. -/
def vectorRule (a c : Fin 4) : Prop :=
  (a : ℕ) ≤ c + 1 ∧ (c : ℕ) ≤ a + 1 ∧ 1 ≤ (a : ℕ) + c ∧ (a : ℕ) + c ≤ 5

instance (a c : Fin 4) : Decidable (vectorRule a c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The rows of the diagram of a label of `SO(3)` at level three and a sign. -/
def threeRows : Fin 4 × Bool → List ℕ
  | (0, false) => []
  | (0, true) => [1, 1, 1]
  | (1, false) => [1, 1]
  | (1, true) => [1]
  | (2, false) => [2]
  | (2, true) => [2, 1]
  | (3, false) => [2, 2]
  | (3, true) => [3]

/-- The rows are weakly decreasing. -/
theorem sortedGE_threeRows (p : Fin 4 × Bool) : (threeRows p).SortedGE := by
  rw [List.sortedGE_iff_pairwise]
  revert p
  decide

/-- The diagram of a label of `SO(3)` at level three and a sign. -/
def threeLabel (p : Fin 4 × Bool) : YoungDiagram :=
  YoungDiagram.ofRowLens (threeRows p) (sortedGE_threeRows p)

/-- The diagrams of different pairs differ. -/
theorem threeLabel_injective : Function.Injective threeLabel := by
  have h : ∀ p q, (threeLabel p).cells = (threeLabel q).cells → p = q := by decide
  exact fun p q hpq => h p q (congrArg YoungDiagram.cells hpq)

/-- The parity of the diagram is the sign. -/
theorem boxParity_threeLabel (p : Fin 4 × Bool) :
    boxParity (threeLabel p) = Multiplicative.ofAdd (if p.2 then 1 else 0 : ZMod 2) := by
  revert p
  decide

/-- Adjacency is the fusion rule together with the change of sign. -/
theorem adjacent_threeLabel_iff (p q : Fin 4 × Bool) :
    Adjacent (threeLabel p) (threeLabel q) ↔ vectorRule p.1 q.1 ∧ q.2 = !p.2 := by
  simp only [Adjacent, ← YoungDiagram.cells_subset_iff]
  revert p q
  decide

/-- The empty diagram is the label of the unit with the even sign. -/
theorem threeLabel_unit : threeLabel (0, false) = ⊥ := by
  apply YoungDiagram.ext
  decide

/-- The one-box diagram is the label of the vector with the odd sign. -/
theorem threeLabel_oneBox :
    threeLabel (1, true) = YoungDiagram.ofRowLens [1] (by decide) := rfl

/-- A diagram with the rows of one of the eight labels is this label. -/
theorem eq_threeLabel {μ : YoungDiagram} (p : Fin 4 × Bool)
    (h : ∀ i, μ.rowLen i = (threeRows p).getD i 0) : μ = threeLabel p := by
  refine YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ => ?_)
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, h i,
    threeLabel, YoungDiagram.mem_ofRowLens]
  constructor
  · intro hj
    by_cases hi : i < (threeRows p).length
    · exact ⟨hi, by rwa [List.getD_eq_getElem _ _ hi] at hj⟩
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)] at hj
      omega
  · rintro ⟨hi, hj⟩
    rwa [List.getD_eq_getElem _ _ hi]

/-- The eight diagrams are the completed label set at rank and level three. -/
theorem completedLabels_three_eq_range : completedLabels 3 3 = Set.range threeLabel := by
  rw [completedLabels_eq_insert le_rfl le_rfl]
  have hx : extraLabel 3 3 = threeLabel (3, false) := by
    apply YoungDiagram.ext
    decide
  have hmem : ∀ p, p ≠ ((3, false) : Fin 4 × Bool) → threeLabel p ∈ orthogonalLabels 3 3 := by
    intro p hp
    show (threeLabel p).colLen 0 + (threeLabel p).colLen 1 ≤ 3 ∧
      (threeLabel p).rowLen 0 + (threeLabel p).rowLen 1 ≤ 3
    simp only [YoungDiagram.colLen_eq_card, YoungDiagram.rowLen_eq_card]
    revert p
    decide
  ext μ
  constructor
  · rintro (rfl | ⟨hc, hr⟩)
    · exact ⟨_, hx.symm⟩
    have h3 : ∀ i, 3 ≤ i → μ.rowLen i = 0 := fun i hi => by
      by_contra hne
      have := YoungDiagram.mem_iff_lt_colLen.1
        (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne) : (i, 0) ∈ μ)
      omega
    have key : ∀ i n, n < μ.rowLen i → i < μ.colLen n := fun i n h =>
      YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_iff_lt_rowLen.2 h)
    have h10 := μ.rowLen_anti 0 1 (by omega)
    have h21 := μ.rowLen_anti 1 2 (by omega)
    have hc10 := μ.colLen_anti 0 1 (by omega)
    have k1 := key 1 1
    have k20 := key 2 0
    have k01 := key 0 1
    have hfin : ∀ p, μ.rowLen 0 = (threeRows p).getD 0 0 → μ.rowLen 1 = (threeRows p).getD 1 0 →
        μ.rowLen 2 = (threeRows p).getD 2 0 → (threeRows p).length ≤ 3 →
        μ ∈ Set.range threeLabel := fun p e0 e1 e2 hl => by
      refine ⟨p, (eq_threeLabel p fun i => ?_).symm⟩
      rcases i with _ | _ | _ | i
      · exact e0
      · exact e1
      · exact e2
      · rw [List.getD_eq_default _ _ (by omega), h3 _ (by omega)]
    obtain h | h | h | h | h | h | h :
        (μ.rowLen 0 = 0 ∧ μ.rowLen 1 = 0 ∧ μ.rowLen 2 = 0) ∨
        (μ.rowLen 0 = 1 ∧ μ.rowLen 1 = 0 ∧ μ.rowLen 2 = 0) ∨
        (μ.rowLen 0 = 2 ∧ μ.rowLen 1 = 0 ∧ μ.rowLen 2 = 0) ∨
        (μ.rowLen 0 = 3 ∧ μ.rowLen 1 = 0 ∧ μ.rowLen 2 = 0) ∨
        (μ.rowLen 0 = 1 ∧ μ.rowLen 1 = 1 ∧ μ.rowLen 2 = 0) ∨
        (μ.rowLen 0 = 2 ∧ μ.rowLen 1 = 1 ∧ μ.rowLen 2 = 0) ∨
        (μ.rowLen 0 = 1 ∧ μ.rowLen 1 = 1 ∧ μ.rowLen 2 = 1) := by omega
    · exact hfin (0, false) h.1 h.2.1 h.2.2 (by decide)
    · exact hfin (1, true) h.1 h.2.1 h.2.2 (by decide)
    · exact hfin (2, false) h.1 h.2.1 h.2.2 (by decide)
    · exact hfin (3, true) h.1 h.2.1 h.2.2 (by decide)
    · exact hfin (1, false) h.1 h.2.1 h.2.2 (by decide)
    · exact hfin (2, true) h.1 h.2.1 h.2.2 (by decide)
    · exact hfin (0, true) h.1 h.2.1 h.2.2 (by decide)
  · rintro ⟨p, rfl⟩
    rcases eq_or_ne p (3, false) with rfl | hp
    · exact Or.inl hx.symm
    · exact Or.inr (hmem p hp)

end TensorCat.OrthogonalLevel
