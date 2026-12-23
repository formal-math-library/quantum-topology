/-
The data of a purge written as numbers.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeCodes
import Canon.Lemmas.NormalSurfaces.PolyTimeTools

/-!
# Purge data in certificate vectors

The data of a purge are written in groups of four numbers, a tag and three further numbers. Tag
zero lists a vertical of the product. Tag one opens a record by its lakes, tag two lists a dart of
the open record and tag three a dart of its chain. The records are written from the last to the
first, so that reading puts each new one in front.

## Main definitions

* `Knottedness.readPurgeData`, `Knottedness.writePurgeData`.

## Main results

* `readPurgeData_writePurgeData`, `length_writePurgeData`, `le_of_mem_writePurgeData`,
  `polyTime_readPurgeData`.
-/

namespace NormalSurfaces.Knottedness

open CompressedPattern Complexity Complexity.PCode

/-- A tag and three numbers. -/
abbrev PurgeItem : Type := ℕ × ℕ × ℕ × ℕ

/-- The groups of four of a list of numbers. -/
def readItems (l : List ℕ) : List PurgeItem :=
  (List.range (l.length / 4)).map fun i =>
    (l.getD (4 * i) 0, l.getD (4 * i + 1) 0, l.getD (4 * i + 2) 0, l.getD (4 * i + 3) 0)

/-- Groups of four as a list of numbers. -/
def writeItems (L : List PurgeItem) : List ℕ :=
  L.flatMap fun a => [a.1, a.2.1, a.2.2.1, a.2.2.2]

/-- The number less than three of an item. -/
def itemDigit (q : PurgeItem) : Fin 3 := ([0, 1, 2] : List (Fin 3)).getD q.2.1 0

/-- The code of a dart in an item. -/
def itemCode (q : PurgeItem) : CutCode := (itemDigit q, q.2.2.1, q.2.2.2)

/-- A dart as an item. -/
def codeItem (tag : ℕ) (a : CutCode) : PurgeItem := (tag, (a.1 : ℕ), a.2.1, a.2.2)

/-- One item is added to what has been read. -/
def addItem (s : PurgeData) (q : PurgeItem) : PurgeData :=
  if q.1 = 1 then ([], [], itemDigit q) :: s
  else if q.1 = 2 then s.head?.elim s fun r => (r.1 ++ [itemCode q], r.2.1, r.2.2) :: s.tail
  else s.head?.elim s fun r => (r.1, r.2.1 ++ [itemCode q], r.2.2) :: s.tail

/-- The purge data that a list of numbers writes. -/
def readPurgeData (l : List ℕ) : PurgeData := (readItems l).foldl addItem []

/-- The items of a record. -/
def recordItems (r : PurgeRecord) : List PurgeItem :=
  (1, (r.lakes : ℕ), 0, 0) :: (r.node.map (codeItem 2) ++ r.out.map (codeItem 3))

/-- Purge data as a list of numbers. -/
def writePurgeData (p : PurgeData) : List ℕ :=
  writeItems (p.reverse.flatMap recordItems)

/-- Written groups of four are read back. -/
theorem readItems_writeItems (L : List PurgeItem) : readItems (writeItems L) = L := by
  have hlen : ∀ L : List PurgeItem, (writeItems L).length = 4 * L.length := fun L => by
    simp [writeItems, List.length_flatMap, mul_comm]
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [readItems, hlen, Nat.mul_div_cancel_left _ (by norm_num)] at ih ⊢
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine List.cons_eq_cons.2 ⟨rfl, Eq.trans (List.map_congr_left fun i _ => ?_) ih⟩
    simp [writeItems, Nat.mul_succ, Function.comp]

/-- The digit of a written one. -/
theorem itemDigit_eq (tag : ℕ) (i : Fin 3) (x y : ℕ) : itemDigit (tag, (i : ℕ), x, y) = i := by
  fin_cases i <;> rfl

/-- The code of a written dart. -/
theorem itemCode_codeItem (tag : ℕ) (a : CutCode) : itemCode (codeItem tag a) = a :=
  Prod.ext (itemDigit_eq tag a.1 _ _) rfl

/-- Written purge data are read back. -/
theorem readPurgeData_writePurgeData (p : PurgeData) :
    readPurgeData (writePurgeData p) = p := by
  have hrec : ∀ (r : PurgeRecord) (acc : List PurgeRecord),
      (recordItems r).foldl addItem acc = r :: acc := by
    rintro ⟨node, out, lakes⟩ acc
    have hnode : ∀ (l n : List CutCode), (l.map (codeItem 2)).foldl addItem
        ((n, [], lakes) :: acc) = (n ++ l, [], lakes) :: acc := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro n
        rw [List.map_cons, List.foldl_cons, show addItem ((n, [], lakes) :: acc)
          (codeItem 2 a) = (n ++ [itemCode (codeItem 2 a)], [], lakes) :: acc from rfl,
          itemCode_codeItem, ih]
        simp
    have hout : ∀ (l o : List CutCode), (l.map (codeItem 3)).foldl addItem
        ((node, o, lakes) :: acc) = (node, o ++ l, lakes) :: acc := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro o
        rw [List.map_cons, List.foldl_cons, show addItem ((node, o, lakes) :: acc)
          (codeItem 3 a) = (node, o ++ [itemCode (codeItem 3 a)], lakes) :: acc from rfl,
          itemCode_codeItem, ih]
        simp
    simp only [recordItems, PurgeRecord.lakes, PurgeRecord.node, PurgeRecord.out, List.foldl_cons,
      List.foldl_append]
    rw [show addItem acc (1, (lakes : ℕ), 0, 0) =
      ([], [], itemDigit (1, (lakes : ℕ), 0, 0)) :: acc from rfl, itemDigit_eq, hnode,
      List.nil_append, hout, List.nil_append]
  simp only [readPurgeData, writePurgeData, readItems_writeItems]
  induction p with
  | nil => simp
  | cons r l ih => simp [List.flatMap_append, List.foldl_append, ih, hrec]

/-- The length of written purge data. -/
theorem length_writePurgeData (p : PurgeData) : (writePurgeData p).length =
    4 * (p.map fun r => r.node.length + r.out.length + 1).sum := by
  simp [writePurgeData, writeItems, List.length_flatMap, List.map_reverse, List.sum_reverse,
    recordItems, mul_comm]

/-- The numbers in written purge data are those of the codes, tags and digits. -/
theorem le_of_mem_writePurgeData (p : PurgeData) {B : ℕ} (hB : 3 ≤ B)
    (hp : ∀ a, (∃ r ∈ p, a ∈ r.node ∨ a ∈ r.out) → a.2.1 ≤ B ∧ a.2.2 ≤ B) {x : ℕ}
    (hx : x ∈ writePurgeData p) : x ≤ B := by
  simp only [writePurgeData, writeItems, List.mem_flatMap, List.mem_append, List.mem_map,
    recordItems, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hx
  obtain ⟨q, hq, hx⟩ := hx
  obtain ⟨tag, a, htag, ha, rfl⟩ | ⟨r, -, rfl⟩ :
      (∃ tag a, tag ≤ 3 ∧ (a.2.1 ≤ B ∧ a.2.2 ≤ B) ∧ q = codeItem tag a) ∨
      ∃ r : PurgeRecord, True ∧ q = (1, (r.lakes : ℕ), 0, 0) := by
    rcases hq with ⟨r, hr, rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩⟩
    · exact .inr ⟨r, trivial, rfl⟩
    · exact .inl ⟨2, a, by norm_num, hp a ⟨r, hr, .inl ha⟩, rfl⟩
    · exact .inl ⟨3, a, le_rfl, hp a ⟨r, hr, .inr ha⟩, rfl⟩
  · have := a.1.isLt
    simp only [codeItem] at hx
    omega
  · have := r.lakes.isLt
    simp only at hx
    omega

section PolyTime

variable {γ : Type} [PCode γ] {l : γ → List ℕ}

/-- The items are read in polynomial time. -/
theorem polyTime_readItems (hl : PolyTime l) : PolyTime fun c => readItems (l c) := by
  have hget : ∀ k, PolyTime fun x : γ × ℕ => (l x.1).getD (4 * x.2 + k) 0 := fun k =>
    PolyTime.listGetD_nat (hl.comp PolyTime.fst')
      (((polyTime_const 4).mul PolyTime.snd').add (polyTime_const k)) (polyTime_const 0)
  have hu : PolyTime fun c => List.replicate (min ((l c).length / 4) (l c).length) () :=
    (hl.natLength.natDiv (polyTime_const 4)).unaryMin hl.length
  refine (PolyTime.map (g := fun c i => ((l c).getD (4 * i + 0) 0, (l c).getD (4 * i + 1) 0,
    (l c).getD (4 * i + 2) 0, (l c).getD (4 * i + 3) 0))
    ((hget 0).prodMk ((hget 1).prodMk ((hget 2).prodMk (hget 3))))
    (PolyTime.listRange hu)).congr fun c => ?_
  simp [readItems, min_eq_left (Nat.div_le_self _ _)]

/-- The digit of an item is read in polynomial time. -/
theorem polyTime_itemDigit {q : γ → PurgeItem} (hq : PolyTime q) :
    PolyTime fun c => itemDigit (q c) :=
  PolyTime.listGetD_nat (polyTime_const _) hq.snd.fst (polyTime_const 0)

/-- The code of an item is read in polynomial time. -/
theorem polyTime_itemCode {q : γ → PurgeItem} (hq : PolyTime q) :
    PolyTime fun c => itemCode (q c) :=
  (polyTime_itemDigit hq).prodMk (hq.snd.snd.fst.prodMk hq.snd.snd.snd)

/-- Purge data are read in polynomial time. -/
theorem polyTime_readPurgeData (hl : PolyTime l) : PolyTime fun c => readPurgeData (l c) := by
  have hs : PolyTime fun x : γ × PurgeData × PurgeItem => x.2.1 := PolyTime.snd'.fst
  have hq : PolyTime fun x : γ × PurgeData × PurgeItem => x.2.2 := PolyTime.snd'.snd
  have hcode := polyTime_itemCode hq
  have hnew : PolyTime fun x : γ × PurgeData × PurgeItem =>
      (([], [], itemDigit x.2.2) :: x.2.1 : List PurgeRecord) :=
    ((polyTime_const []).prodMk ((polyTime_const []).prodMk (polyTime_itemDigit hq))).cons hs
  have hnode : PolyTime fun x : γ × PurgeData × PurgeItem =>
      x.2.1.head?.elim x.2.1 fun r =>
        (r.1 ++ [itemCode x.2.2], r.2.1, r.2.2) :: x.2.1.tail :=
    polyTime_optionElim (g := fun (x : γ × PurgeData × PurgeItem) (r : PurgeRecord) =>
        (r.1 ++ [itemCode x.2.2], r.2.1, r.2.2) :: x.2.1.tail)
      (((PolyTime.snd'.fst.append ((hcode.comp PolyTime.fst').cons (polyTime_const []))).prodMk
          (PolyTime.snd'.snd.fst.prodMk PolyTime.snd'.snd.snd)).cons
          (hs.tail.comp PolyTime.fst')) hs.head? hs
  have hout : PolyTime fun x : γ × PurgeData × PurgeItem =>
      x.2.1.head?.elim x.2.1 fun r =>
        (r.1, r.2.1 ++ [itemCode x.2.2], r.2.2) :: x.2.1.tail :=
    polyTime_optionElim (g := fun (x : γ × PurgeData × PurgeItem) (r : PurgeRecord) =>
        (r.1, r.2.1 ++ [itemCode x.2.2], r.2.2) :: x.2.1.tail)
      ((PolyTime.snd'.fst.prodMk ((PolyTime.snd'.snd.fst.append
          ((hcode.comp PolyTime.fst').cons (polyTime_const []))).prodMk
          PolyTime.snd'.snd.snd)).cons (hs.tail.comp PolyTime.fst')) hs.head? hs
  have hf : PolyTime fun x : γ × PurgeData × PurgeItem => addItem x.2.1 x.2.2 :=
    PolyTime.ite (PolyTime.natEq hq.fst (polyTime_const 1)) hnew
      (PolyTime.ite (PolyTime.natEq hq.fst (polyTime_const 2)) hnode hout)
  obtain ⟨qi, hqi⟩ := (polyTime_readItems hl).size_le
  refine PolyTime.foldl_of_size_le_add (f := fun _ : γ => addItem) (init := fun _ => [])
    hf (polyTime_const _) (polyTime_readItems hl) (qi + 8) fun c b a ha => ?_
  have h₁ := (size_le_of_mem ha).trans (hqi c)
  obtain ⟨tag, x, y, z⟩ := a
  have hd : ∀ i : Fin 3, size i = 1 := fun i => rfl
  simp only [size_prod, size_nat] at h₁
  simp only [Polynomial.eval_add, Polynomial.eval_ofNat, addItem]
  rcases b with _ | ⟨⟨node, out, lakes⟩, rs⟩ <;> split_ifs <;>
    simp only [List.head?_nil, List.head?_cons, List.tail_cons, Option.elim_none,
      Option.elim_some, size_prod, size_append, size_cons, size_nil, itemCode, hd, size_nat] <;>
    omega

end PolyTime

end NormalSurfaces.Knottedness
