/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Residue
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.TableData

/-!
# Flat fields between tabulated connections and their products

A connection given by tables, its conjugate and the products of such connections are tabulated:
their transfer matrices have rows in `ℤ[l][s]` and residue rows for evaluation. A table of rows
of a field between two tabulated connections gives a non-zero flat field once the residue test
succeeds and one small entry has a non-zero residue.

## Main definitions

* `SmallIndexSubfactors.ExtendedHaagerup.Tabulation`: rows, residues and edges of a connection.
* `SmallIndexSubfactors.ExtendedHaagerup.tabulationOfTable`, `dualTabulationOfTable`,
  `Tabulation.comp`: tables, their conjugates and products.
* `SmallIndexSubfactors.ExtendedHaagerup.fieldTableCheck`: the test of a table of a field.

## Main results

* `SmallIndexSubfactors.ExtendedHaagerup.exists_mem_flat_ne_zero_of_table`: the flat field.
-/

open Subfactor
open scoped ComplexOrder

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

open SparseRow

variable {K L M : StringGraph} {G : Gauge K} {H : Gauge L} {J : Gauge M}

/-- The real gauge weight of a vertex. -/
noncomputable abbrev gaugeValue (G : Gauge K) : K.V → ℝ :=
  fun a => (RingHom.id ℂ (cellValue (ofIndexInt (G.wt (G.num a))))).re

/-- The gauge weights are positive. -/
theorem gaugeValue_pos (G : Gauge K) (a : K.V) : 0 < gaugeValue G a :=
  re_pos_of_pos (RingHom.id ℂ) (cellValue_pos (G.wt_pos a))

/-- The test `i < n` succeeds below `n`. -/
theorem blt_eq_true {i n : ℕ} (h : i < n) : Nat.blt i n = true :=
  Nat.ble_eq_true_of_le h

/-- The test `i < n` fails from `n` on. -/
theorem blt_eq_false {i n : ℕ} (h : ¬ i < n) : Nat.blt i n = false :=
  Bool.eq_false_iff.2 fun hb => h (Nat.le_of_ble_eq_true hb)

/-- The first `n` rows of a table. -/
def clipRows {C : Type} (n : ℕ) (T : ℕ → List (ℕ × C)) (i : ℕ) : List (ℕ × C) :=
  bif Nat.blt i n then T i else []

/-- The largest height among the entries of the first `n` rows. -/
def rowsHeight (n : ℕ) (T : ℕ → List (ℕ × CellInt)) : ℕ :=
  ((List.range n).map fun i => ((T i).map fun p => cellHeight p.2).foldr max 0).foldr max 0

/-- A member is at most the largest member. -/
theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons y l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- The first rows are bounded by their largest height. -/
theorem bounded_clipRows (n : ℕ) (T : ℕ → List (ℕ × CellInt)) (i : ℕ) :
    Bounded cellHeight (rowsHeight n T) (clipRows n T i) := by
  intro p hp
  by_cases hi : i < n
  · rw [clipRows, blt_eq_true hi, cond_true] at hp
    refine le_trans ?_ (le_foldr_max (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
    exact le_foldr_max (List.mem_map.2 ⟨p, hp, rfl⟩)
  · rw [clipRows, blt_eq_false hi, cond_false] at hp
    exact absurd hp List.not_mem_nil

/-- The first `n` scales times the gauge weights of one end. -/
def endScale (n : ℕ) (Δ : ℕ → IndexInt) (wt : ℕ → IndexInt) (v : ℕ → ℕ) (i : ℕ) : CellInt :=
  bif Nat.blt i n then ofIndexInt (Δ i) * ofIndexInt (wt (v i)) else 0

/-- The largest height among these scales. -/
def scaleHeight (n : ℕ) (D : ℕ → CellInt) : ℕ :=
  ((List.range n).map fun i => cellHeight (D i)).foldr max 0

/-- The scales are bounded by their largest height. -/
theorem cellHeight_endScale_le (n : ℕ) (Δ wt : ℕ → IndexInt) (v : ℕ → ℕ) (i : ℕ) :
    cellHeight (endScale n Δ wt v i) ≤ scaleHeight n (endScale n Δ wt v) := by
  by_cases hi : i < n
  · exact le_foldr_max (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  · rw [endScale, blt_eq_false hi, cond_false]
    exact (isHeight_cellHeight.map_zero).le.trans (Nat.zero_le _)

/-- A tabulated connection: numbers of the edges, rows of the transfer matrix and their residues,
with the constant. -/
structure Tabulation (G : Gauge K) (H : Gauge L) (γ : Connection K L) where
  /-- The scaled presentation. -/
  σ : ComplexScaling (RingHom.id ℂ) (gaugeValue G) (gaugeValue H) γ
  /-- A bound for the numbers of the edges. -/
  size : ℕ
  /-- The number of an edge. -/
  key : γ.E → ℕ
  /-- The numbers are below the bound. -/
  key_lt : ∀ e, key e < size
  /-- The numbers of the ends. -/
  ends : ℕ → ℕ × ℕ
  /-- The rows. -/
  rows : ℕ → List (ℕ × CellInt)
  /-- The residues of the rows. -/
  residues : ℕ → List (ℕ × Residue)
  /-- A bound for the heights. -/
  height : ℕ
  /-- The constant. -/
  const : CellInt
  /-- The rows present the scaled connection. -/
  presents : Presents cellValue σ G.num H.num key ends rows const
  /-- The residues are those of the rows. -/
  evaluated : Evaluated rows residues height
  /-- The numbers that name an edge. -/
  isEdge : ℕ → Bool
  /-- They do. -/
  exists_edge : ∀ q, isEdge q = true → ∃ e, key e = q
  /-- The list of the edges. -/
  edges : List ℕ
  /-- It has all of them. -/
  key_mem : ∀ e, key e ∈ edges

section Table

variable {n : ℕ} {s : Fin n → K.V} {t : Fin n → L.V} {ends : ℕ → ℕ × ℕ}
  {S : ℕ → List (ℕ × CellInt)} {Δ : ℕ → IndexInt} {k : IndexInt}
  (h : TableChecks G H n s t ends S Δ k) (hc : G.cStart * H.cOther = G.cOther * H.cStart)
  (hβ : K.β = L.β) (dim : ℝ) (hdim : 0 < dim)
  (ht : ∀ a, ∑ e, (if s e = a then L.μ (t e) else 0) = dim * K.μ a)
  (hs : ∀ b, ∑ e, (if t e = b then K.μ (s e) else 0) = dim * L.μ b)

include h in
/-- The columns of the first rows of a checked table are edges. -/
theorem exists_of_mem_clipRows (e : Fin n) :
    ∀ p ∈ clipRows n S e.1, ∃ e' : Fin n, e'.1 = p.1 := by
  intro p hp
  rw [clipRows, blt_eq_true e.2, cond_true] at hp
  exact ⟨⟨p.1, ((of_cellCheck h.cells e.2).2 p hp).1⟩, rfl⟩

/-- The scales of a checked table at the ends `v` with the weights of a gauge. -/
theorem cellValue_endScale (wt : ℕ → IndexInt) (v : ℕ → ℕ) (e : Fin n) :
    cellValue (endScale n Δ wt v e.1) =
      cellValue (ofIndexInt (Δ e.1)) * cellValue (ofIndexInt (wt (v e.1))) := by
  rw [endScale, blt_eq_true e.2, cond_true, isValuation_cellValue.map_mul]

/-- The tabulation of a checked table. -/
noncomputable def tabulationOfTable :
    Tabulation G H (tableData G H h hc hβ dim hdim ht hs).toConnection where
  σ := (tableData G H h hc hβ dim hdim ht hs).scaling
  size := n
  key e := e.1
  key_lt e := e.2
  ends := ends
  rows := scaleRow (clipRows n S) (endScale n Δ H.wt fun i => (ends i).2)
  residues := scaleRow (mapTable toResidue (clipRows n S))
    fun i => toResidue (endScale n Δ H.wt (fun j => (ends j).2) i)
  height := 9000 * (rowsHeight n S * scaleHeight n (endScale n Δ H.wt fun i => (ends i).2))
  const := ofIndexInt k
  presents := presents_scaling isValuation_cellValue (tableData G H h hc hβ dim hdim ht hs)
    Fin.val_injective h.ends_eq (exists_of_mem_clipRows h)
    (fun e e' => by rw [clipRows, blt_eq_true e.2, cond_true])
    (fun e => by rw [cellValue_endScale, h.ends_eq]) rfl
  evaluated := (evaluated_table (bounded_clipRows n S)).scale (cellHeight_endScale_le _ _ _ _)
  isEdge q := Nat.blt q n
  exists_edge q hq := ⟨⟨q, Nat.le_of_ble_eq_true hq⟩, rfl⟩
  edges := List.range n
  key_mem e := List.mem_range.2 e.2

/-- The tabulation of the conjugate of a checked table. -/
noncomputable def dualTabulationOfTable :
    Tabulation H G (tableData G H h hc hβ dim hdim ht hs).toConnection.dual where
  σ := (tableData G H h hc hβ dim hdim ht hs).dualScaling
  size := n
  key e := e.1
  key_lt e := e.2
  ends q := ((ends q).2, (ends q).1)
  rows := dualRow cellConj (clipRows n S) (endScale n Δ G.wt fun i => (ends i).1)
  residues := dualRow residueConj (mapTable toResidue (clipRows n S))
    fun i => toResidue (endScale n Δ G.wt (fun j => (ends j).1) i)
  height := 9000 * (rowsHeight n S * scaleHeight n (endScale n Δ G.wt fun i => (ends i).1))
  const := ofIndexInt k
  presents := presents_dualScaling isValuation_cellValue (tableData G H h hc hβ dim hdim ht hs)
    Fin.val_injective h.ends_eq conj_cellValue (exists_of_mem_clipRows h)
    (fun e e' => by rw [clipRows, blt_eq_true e.2, cond_true])
    (fun e => by rw [cellValue_endScale, h.ends_eq]) rfl
  evaluated := (evaluated_table (bounded_clipRows n S)).dual (cellHeight_endScale_le _ _ _ _)
  isEdge q := Nat.blt q n
  exists_edge q hq := ⟨⟨q, Nat.le_of_ble_eq_true hq⟩, rfl⟩
  edges := List.range n
  key_mem e := List.mem_range.2 e.2

end Table

/-- The tabulation of a product. -/
noncomputable def Tabulation.comp {γ : Connection K L} {δ : Connection L M}
    (X : Tabulation G H γ) (Y : Tabulation H J δ) : Tabulation G J (γ.comp δ) where
  σ := X.σ.comp (gaugeValue_pos G) (gaugeValue_pos H) Y.σ
  size := X.size * Y.size
  key p := pairKey Y.size (X.key p.1.1) (Y.key p.1.2)
  key_lt p := by
    calc X.key p.1.1 * Y.size + Y.key p.1.2 < X.key p.1.1 * Y.size + Y.size :=
          Nat.add_lt_add_left (Y.key_lt _) _
      _ = (X.key p.1.1 + 1) * Y.size := (Nat.succ_mul _ _).symm
      _ ≤ X.size * Y.size := Nat.mul_le_mul_right _ (X.key_lt _)
  ends := compEnds Y.size X.ends Y.ends
  rows := compRow Y.size X.ends Y.ends X.rows Y.rows
  residues := compRow Y.size X.ends Y.ends X.residues Y.residues
  height := 9000 * (X.height * Y.height)
  const := X.const * Y.const
  presents := X.presents.comp isValuation_cellValue Y.presents H.num_inj (gaugeValue_pos G)
    (gaugeValue_pos H) Y.key_lt
  evaluated := X.evaluated.comp Y.evaluated _ _ _
  isEdge q := X.isEdge (q / Y.size) && Y.isEdge (q % Y.size) &&
    Nat.beq (X.ends (q / Y.size)).2 (Y.ends (q % Y.size)).1
  exists_edge q hq := by
    simp only [Bool.and_eq_true, Nat.beq_eq] at hq
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hq
    obtain ⟨e, he⟩ := X.exists_edge _ h₁
    obtain ⟨f, hf⟩ := Y.exists_edge _ h₂
    rw [← he, ← hf, X.presents.ends_eq, Y.presents.ends_eq] at h₃
    exact ⟨⟨(e, f), H.num_inj h₃⟩, by rw [he, hf, pairKey, Nat.div_add_mod']⟩
  edges := X.edges.flatMap fun i =>
    (Y.edges.filter fun g => decide ((X.ends i).2 = (Y.ends g).1)).map (pairKey Y.size i)
  key_mem p := by
    refine List.mem_flatMap.2 ⟨_, X.key_mem p.1.1, List.mem_map.2 ⟨_, List.mem_filter.2
      ⟨Y.key_mem p.1.2, decide_eq_true ?_⟩, rfl⟩⟩
    rw [X.presents.ends_eq, Y.presents.ends_eq]
    exact congrArg H.num p.2

/-- The squared absolute value is a positive element of `ℤ[l]`. -/
def isNonzero (x : CellInt) : Bool :=
  decide ((x * cellConj x).re.IsPos) && decide ((x * cellConj x).im = 0)

/-- Such an element has a non-zero value. -/
theorem cellValue_ne_zero {x : CellInt} (h : isNonzero x = true) : cellValue x ≠ 0 := by
  intro h0
  simp only [isNonzero, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := isValuation_cellValue.map_mul x (cellConj x)
  rw [h0, zero_mul, show x * cellConj x = ofIndexInt (x * cellConj x).re from
    congrArg (CellInt.mk (x * cellConj x).re) h.2] at h1
  exact (cellValue_pos h.1).ne' h1

variable {γ γ' : Connection K L}

/-- The bound for the coordinates of the entries of the tables of fields. -/
def fieldLimit : ℕ :=
  2 ^ 128

/-- The entries of a table with coordinates within the bound. They are all entries in the tables
to which this is applied; the filter makes the bound hold without reading all rows. -/
noncomputable def fieldRows (c : ℕ → List (ℕ × CellInt)) (i : ℕ) : List (ℕ × CellInt) :=
  filterEval (fun p => Nat.ble (cellHeight p.2) fieldLimit) (c i)

/-- They are bounded. -/
theorem bounded_fieldRows (c : ℕ → List (ℕ × CellInt)) (i : ℕ) :
    Bounded cellHeight fieldLimit (fieldRows c i) :=
  fun p hp => by
    rw [fieldRows, filterEval_eq] at hp
    exact Nat.le_of_ble_eq_true (List.mem_filter.1 hp).2

/-- The negative of a constant. -/
def negCell (x : CellInt) : CellInt :=
  ⟨⟨-x.re.c₀, -x.re.c₁, -x.re.c₂⟩, ⟨-x.im.c₀, -x.im.c₁, -x.im.c₂⟩⟩

/-- An element and its negative add up to zero. -/
theorem add_negCell (x : CellInt) : x + negCell x = 0 := by
  change (⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ : CellInt) = ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩
  simp [negCell]

/-- The test at a list of edges of `Y`: support and equations on residues. -/
noncomputable def fieldEdgesCheck (X : Tabulation G H γ) (Y : Tabulation G H γ')
    (c : ℕ → List (ℕ × CellInt)) (l : List ℕ) : Bool :=
  supportCheck X.ends Y.ends (fieldRows c) X.isEdge l &&
    fieldResidueCheck X.residues Y.residues (mapTable toResidue (fieldRows c))
      (toResidue Y.const) (toResidue (negCell X.const))
      (9000 * (9000 * (max (cellHeight Y.const) (cellHeight (negCell X.const)) *
        (fieldLimit * max X.height Y.height)))) l

/-- The test of a list of edges can be done on two parts of it. This keeps the memory used by
one evaluation small. -/
theorem fieldEdgesCheck_split {X : Tabulation G H γ} {Y : Tabulation G H γ'}
    {c : ℕ → List (ℕ × CellInt)} {l : List ℕ} (n : ℕ)
    (h₁ : fieldEdgesCheck X Y c (l.take n) = true)
    (h₂ : fieldEdgesCheck X Y c (l.drop n) = true) : fieldEdgesCheck X Y c l = true := by
  simp only [fieldEdgesCheck, supportCheck, fieldResidueCheck, allEval_eq, Bool.and_eq_true,
    List.all_eq_true] at h₁ h₂ ⊢
  have hl : ∀ f ∈ l, f ∈ l.take n ∨ f ∈ l.drop n := fun f hf =>
    List.mem_append.1 ((List.take_append_drop n l).symm ▸ hf)
  exact ⟨fun f hf => (hl f hf).elim (h₁.1 f) (h₂.1 f),
    fun f hf => (hl f hf).elim (h₁.2 f) (h₂.2 f)⟩

/-- The test of a table of a field from `X` to `Y`: support, equations on residues and an entry
`(f₀, e₀)` with positive squared absolute value. -/
noncomputable def fieldTableCheck (X : Tabulation G H γ) (Y : Tabulation G H γ')
    (c : ℕ → List (ℕ × CellInt)) (f₀ e₀ : ℕ) : Bool :=
  fieldEdgesCheck X Y c Y.edges &&
    (Y.isEdge f₀ && X.isEdge e₀ && isNonzero (sumAt (fieldRows c f₀) e₀))

/-- The test of a table from the tests of the edges and of one entry. -/
theorem fieldTableCheck_of_edges {X : Tabulation G H γ} {Y : Tabulation G H γ'}
    {c : ℕ → List (ℕ × CellInt)} {f₀ e₀ : ℕ} (h : fieldEdgesCheck X Y c Y.edges = true)
    (h₀ : (Y.isEdge f₀ && X.isEdge e₀ && isNonzero (sumAt (fieldRows c f₀) e₀)) = true) :
    fieldTableCheck X Y c f₀ e₀ = true := by
  rw [fieldTableCheck, h, h₀]
  rfl

/-- **The flat field of a table that passes the test.** -/
theorem exists_mem_flat_ne_zero_of_table (X : Tabulation G H γ) (Y : Tabulation G H γ')
    {c : ℕ → List (ℕ × CellInt)} {f₀ e₀ : ℕ} (h : fieldTableCheck X Y c f₀ e₀ = true) :
    ∃ x, x ∈ Connection.Flat γ γ' ∧ x ≠ 0 := by
  simp only [fieldTableCheck, fieldEdgesCheck, Bool.and_eq_true] at h
  obtain ⟨⟨hsupp, hfield⟩, ⟨hf₀, he₀⟩, hne⟩ := h
  have hc := bounded_fieldRows c
  refine ⟨_, rowField_mem_flat isValuation_cellValue X.presents Y.presents G.num_inj H.num_inj
    (add_negCell _) X.exists_edge Y.key_mem hsupp
    (entry_fieldRow_eq_zero X.evaluated Y.evaluated hc (le_max_left _ _) (le_max_right _ _) hfield),
    fun h0 => cellValue_ne_zero hne ?_⟩
  obtain ⟨f, hf⟩ := Y.exists_edge _ hf₀
  obtain ⟨e, he⟩ := X.exists_edge _ he₀
  have h1 := (rowField_eq_zero_iff f e).1 (congrFun (congrFun h0 f) e)
  rwa [hf, he, ← val_sumAt isValuation_cellValue] at h1

end ExtendedHaagerup

end SmallIndexSubfactors
