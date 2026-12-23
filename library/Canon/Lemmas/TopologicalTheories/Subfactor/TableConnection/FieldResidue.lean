import Canon.Lemmas.TopologicalTheories.Subfactor.TableConnection.GoldenResidue
import Canon.Lemmas.TopologicalTheories.Subfactor.TableConnection.Tabulation

/-!
# The equations of a field on residues

The rows of products and of the equations of a field commute with the passage to residues and
are bounded when the tables are. So the equations of a table of a field between tabulated
connections with golden cells are decided on residues, on pieces of the list of edges.

## Main definitions

* `FarTopology.Subfactor.GoldenResidue.Evaluated`: residue rows and a bound for rows of cells.
* `FarTopology.Subfactor.GoldenResidue.equationCheck`: the test of the equations on residues.

## Main results

* `FarTopology.Subfactor.GoldenResidue.Evaluated.comp`, `evaluated_table`, `evaluated_tabulation`
* `FarTopology.Subfactor.GoldenResidue.entry_fieldRow_eq_zero`: soundness.
-/

open SmallIndexSubfactors Subfactor
open SmallIndexSubfactors.ExtendedHaagerup (Table)

namespace FarTopology.Subfactor.GoldenResidue

variable {q : ℕ}

/-- Rows of residues with the values of the rows of cells, and a bound for these. -/
structure Evaluated (T : ℕ → List (ℕ × GoldenCell q)) (U : ℕ → List (ℕ × GoldenResidue q))
    (B : ℕ) : Prop where
  /-- The values agree. -/
  agree : SparseRow.mapTable value U = SparseRow.mapTable cellValue T
  /-- The coordinates are bounded. -/
  bounded : ∀ i, SparseRow.Bounded GoldenCell.height B (T i)

/-- The residues of rows have their values. -/
theorem mapTable_value_ofCell (T : ℕ → List (ℕ × GoldenCell q)) :
    SparseRow.mapTable value (SparseRow.mapTable ofCell T) = SparseRow.mapTable cellValue T := by
  funext i
  simp [SparseRow.mapTable, SparseRow.mapRow, value_ofCell]

/-- A table of rows with bounded coordinates. -/
theorem evaluated_table {B : ℕ} {T : Table (List (ℕ × GoldenCell q))}
    (h : rowsBoundCheck B T = true) : Evaluated T.get (SparseRow.mapTable ofCell T.get) B :=
  ⟨mapTable_value_ofCell _, bounded_of_rowsBoundCheck h⟩

/-- The rows of a tabulated automorphism. -/
theorem evaluated_tabulation {T : GraphTable (GoldenCell q)} {θ : T.Automorphism}
    (hT : T.check (GoldenCell.coding q) = true) (h : θ.check = true) :
    Evaluated (GraphTable.Automorphism.tabulation hT h).rows
      (SparseRow.mapTable ofCell (GraphTable.Automorphism.tabulation hT h).rows) 1 := by
  refine ⟨mapTable_value_ofCell _, fun a p hp => ?_⟩
  change p ∈ SparseRow.mapEval (fun b => (b, (1 : GoldenCell q))) (T.nb a) at hp
  rw [SparseRow.mapEval_eq] at hp
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hp
  exact le_of_eq rfl

/-- The rows of a product. -/
theorem Evaluated.comp {T T' : ℕ → List (ℕ × GoldenCell q)}
    {U U' : ℕ → List (ℕ × GoldenResidue q)} {B B' : ℕ} (h : Evaluated T U B)
    (h' : Evaluated T' U' B') (m : ℕ) (ends ends' : ℕ → ℕ × ℕ) :
    Evaluated (SparseRow.compRow m ends ends' T T') (SparseRow.compRow m ends ends' U U')
      (GoldenCell.heightFactor q * (B * B')) := by
  refine ⟨?_, SparseRow.bounded_compRow GoldenCell.isHeight_height h.bounded h'.bounded⟩
  rw [SparseRow.mapTable_compRow isValuation_value.map_mul,
    SparseRow.mapTable_compRow isValuation_cellValue.map_mul, h.agree, h'.agree]

/-- The test of the equations on residues: each row is short and its sums vanish. -/
noncomputable def equationCheck (U U' c : ℕ → List (ℕ × GoldenResidue q))
    (κ' negκ : GoldenResidue q) (B : ℕ) (edges : List ℕ) : Bool :=
  SparseRow.allEval (fun f =>
    Nat.blt ((SparseRow.fieldRow U U' c κ' negκ f).length * B) heightLimit &&
      allZeroSplit isZero (SparseRow.fieldRow U U' c κ' negκ f)) edges

/-- **Soundness of the equations on residues.** -/
theorem entry_fieldRow_eq_zero {T T' : ℕ → List (ℕ × GoldenCell q)}
    {c : Table (List (ℕ × GoldenCell q))} {U U' : ℕ → List (ℕ × GoldenResidue q)}
    {B B' Bc H : ℕ} (hT : Evaluated T U B) (hT' : Evaluated T' U' B')
    (hc : rowsBoundCheck Bc c = true) {κ' negκ : GoldenCell q}
    (hκ : κ'.height ≤ H) (hκ' : negκ.height ≤ H) {edges : List ℕ}
    (h : equationCheck U U' (SparseRow.mapTable ofCell c.get) (ofCell κ') (ofCell negκ)
      (GoldenCell.heightFactor q * (GoldenCell.heightFactor q * (H * (Bc * max B B'))))
      edges = true) (f : ℕ) (hf : f ∈ edges) (j : ℕ) :
    SparseRow.entry GoldenCell.value (SparseRow.fieldRow T T' c.get κ' negκ f) j = 0 := by
  rw [equationCheck, SparseRow.allEval_eq, List.all_eq_true] at h
  have hf' := h f hf
  rw [Bool.and_eq_true] at hf'
  have hlen : (SparseRow.fieldRow T T' c.get κ' negκ f).length =
      (SparseRow.fieldRow U U' (SparseRow.mapTable ofCell c.get) (ofCell κ') (ofCell negκ)
        f).length := by
    have key := congrArg List.length (SparseRow.mapRow_fieldRow
      (φ := value (q := q)) isValuation_value.map_mul U U' (SparseRow.mapTable ofCell c.get)
      (ofCell κ') (ofCell negκ) f)
    rw [hT.agree, hT'.agree, mapTable_value_ofCell, value_ofCell, value_ofCell,
      ← SparseRow.mapRow_fieldRow (φ := cellValue (q := q)) isValuation_cellValue.map_mul] at key
    simpa [SparseRow.mapRow] using key.symm
  refine SparseRow.entry_eq_zero_of_height GoldenCell.isValuation_value isValuation_cellValue
    GoldenCell.isHeight_height (fun x => value_eq_zero_of_small)
    (SparseRow.bounded_fieldRow GoldenCell.isHeight_height hT.bounded hT'.bounded
      (bounded_of_rowsBoundCheck hc) hκ hκ' f)
    (by rw [hlen]; exact Nat.blt_eq.mp hf'.1) j ?_
  rw [SparseRow.entry_fieldRow_congr isValuation_cellValue.map_mul isValuation_value.map_mul
    value_ofCell hT.agree hT'.agree]
  exact entry_eq_zero_of_allZeroSplit isValuation_value (fun _ => value_eq_zero) hf'.2 j

/-- The equations hold at all edges when the test passes on the pieces of length `n`. -/
theorem equationCheck_of_pieces {U U' c : ℕ → List (ℕ × GoldenResidue q)}
    {κ' negκ : GoldenResidue q} {B : ℕ} {edges : List ℕ} {n k : ℕ} (hlen : edges.length ≤ n * k)
    (h : ∀ i < k, equationCheck U U' c κ' negκ B ((edges.drop (n * i)).take n) = true) :
    equationCheck U U' c κ' negκ B edges = true := by
  simp only [equationCheck, SparseRow.allEval_eq, List.all_eq_true] at h ⊢
  intro f hf
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn => by rw [hn, Nat.zero_mul] at hlen; omega
  refine h (j / n) (Nat.div_lt_of_lt_mul (hj.trans_le hlen)) _ ?_
  rw [List.mem_iff_getElem]
  have hdm : n * (j / n) + j % n = j := Nat.div_add_mod j n
  refine ⟨j % n, ?_, ?_⟩
  · rw [List.length_take, List.length_drop, Nat.lt_min]
    exact ⟨Nat.mod_lt j hn, by omega⟩
  · simp only [List.getElem_take, List.getElem_drop, hdm]

end FarTopology.Subfactor.GoldenResidue
