/-
The five-term relation of five generic cosets in the extended pre-Bloch group.
-/
import Canon.Lemmas.Ptolemy.GenericTuple
import Canon.RingTheory.KTheory.ExtendedBloch
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

/-!
# Five-term relations of flattenings

The flattenings read off six logarithms satisfy the lifted five-term relation as soon as they
are defined, whatever the logarithms. Summed over the exponents this gives the five-term relation
for the classes of generic quadruples of cosets.

Route: the combinatorial identity of the source between the subsimplices of a simplex and those
of its faces, written for an arbitrary function on exponents, so that degenerate configurations
are covered by the same lemma.

## Main results

* `Ptolemy.sum_omit_eq_zero`: the identity for a function on exponents.
* `Ptolemy.cosetClass`: the class of four cosets.
* `Ptolemy.sum_cosetClass_eq_zero`: its five-term relation.
-/

noncomputable section

open Finset Matrix

namespace Ptolemy

/-! ### Six logarithms -/

/-- The pair of numbers given by six logarithms at the edges of a tetrahedron. -/
def pairFlattening (L : Fin 4 → Fin 4 → ℂ) : ℂ × ℂ :=
  (L 0 3 + L 1 2 - L 0 2 - L 1 3, L 0 1 + L 2 3 - L 0 2 - L 1 3)

/-- The pair lies on the cover of `ℂ ∖ {0, 1}`. -/
def IsFlat (w : ℂ × ℂ) : Prop :=
  Complex.exp w.1 + Complex.exp w.2 = 1

lemma isFlat_pairFlattening_iff (L : Fin 4 → Fin 4 → ℂ) : IsFlat (pairFlattening L) ↔
    Complex.exp (L 0 3) * Complex.exp (L 1 2) + Complex.exp (L 0 1) * Complex.exp (L 2 3) =
      Complex.exp (L 0 2) * Complex.exp (L 1 3) := by
  simp only [IsFlat, pairFlattening, Complex.exp_sub, Complex.exp_add]
  have := Complex.exp_ne_zero (L 0 2)
  have := Complex.exp_ne_zero (L 1 3)
  field_simp

/-- The class of a pair of numbers, zero off the cover. -/
def flatClass (w : ℂ × ℂ) : ExtendedBloch.PreBlochGroup :=
  open scoped Classical in
  if h : IsFlat w then ExtendedBloch.PreBlochGroup.mk (Finsupp.single ⟨w, h⟩ 1) else 0

lemma flatClass_eq {w : ℂ × ℂ} (h : IsFlat w) :
    flatClass w = ExtendedBloch.PreBlochGroup.mk (Finsupp.single ⟨w, h⟩ 1) :=
  dif_pos h

/-- Five flattenings read off ten logarithms have alternating sum zero. -/
lemma sum_flatClass_eq_zero (L : Fin 5 → Fin 5 → ℂ)
    (h : ∀ i : Fin 5, IsFlat (pairFlattening fun a b => L (i.succAbove a) (i.succAbove b))) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) •
      flatClass (pairFlattening fun a b => L (i.succAbove a) (i.succAbove b)) = 0 := by
  set w : Fin 5 → ExtendedBloch.Cover := fun i =>
    ⟨pairFlattening fun a b => L (i.succAbove a) (i.succAbove b), h i⟩ with hw
  have h2 : (w 2).1.1 = (w 1).1.1 - (w 0).1.1 := by
    simp [hw, pairFlattening, Fin.succAbove]; ring
  have h3 : (w 3).1.1 = (w 1).1.1 - (w 0).1.1 + (w 0).1.2 - (w 1).1.2 := by
    simp [hw, pairFlattening, Fin.succAbove]; ring
  have h4 : (w 4).1.1 = (w 0).1.2 - (w 1).1.2 := by
    simp [hw, pairFlattening, Fin.succAbove]; ring
  have k3 : (w 3).1.2 = (w 2).1.2 - (w 1).1.2 := by
    simp [hw, pairFlattening, Fin.succAbove]; ring
  have k4 : (w 4).1.2 = (w 2).1.2 - (w 1).1.2 + (w 0).1.1 := by
    simp [hw, pairFlattening, Fin.succAbove]; ring
  have e : ∀ i, Complex.exp (w i).1.1 + Complex.exp (w i).1.2 = 1 := fun i => (w i).2
  have ne_one : ∀ i, (w i).proj ≠ 1 := fun i hi => Complex.exp_ne_zero (w i).1.2 <| by
    have := e i
    rw [show Complex.exp (w i).1.1 = 1 from hi] at this
    simp at this
  have hp2 : (w 2).proj = (w 1).proj / (w 0).proj := by
    simp only [ExtendedBloch.Cover.proj, h2, Complex.exp_sub]
  have hrel : ExtendedBloch.IsLiftedFiveTerm w := by
    refine ⟨⟨(w 0).proj, (w 1).proj, Complex.exp_ne_zero _, ne_one 0, Complex.exp_ne_zero _,
      ne_one 1, fun hxy => ne_one 2 ?_, ?_⟩, h2, h3, h4, k3, k4⟩
    · rw [hp2, hxy]
      exact div_self (Complex.exp_ne_zero _)
    · have h0 := e 0
      have h1 := e 1
      have := Complex.exp_ne_zero (w 0).1.1
      have := Complex.exp_ne_zero (w 1).1.1
      have := Complex.exp_ne_zero (w 0).1.2
      have := Complex.exp_ne_zero (w 1).1.2
      have hy : 1 - (w 1).proj = Complex.exp (w 1).1.2 := by
        simp only [ExtendedBloch.Cover.proj]; linear_combination -h1
      have hx : 1 - (w 0).proj = Complex.exp (w 0).1.2 := by
        simp only [ExtendedBloch.Cover.proj]; linear_combination -h0
      intro i
      fin_cases i
      · rfl
      · rfl
      · exact hp2
      · simp only [Fin.reduceFinMk, Matrix.cons_val, ExtendedBloch.Cover.proj, h3,
          Complex.exp_sub, Complex.exp_add]
        rw [eq_div_iff]
        · field_simp
          linear_combination Complex.exp (w 0).1.2 * h1 - Complex.exp (w 1).1.2 * h0
        · intro h'
          exact ne_one 1 (inv_eq_one.1 (sub_eq_zero.1 h').symm)
      · simp only [Fin.reduceFinMk, Matrix.cons_val]
        rw [hx, hy, ExtendedBloch.Cover.proj, h4, Complex.exp_sub]
  have hmem : ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (w i) 1 ∈
      ExtendedBloch.fiveTermRelations := AddSubgroup.subset_closure ⟨w, hrel, rfl⟩
  have h0 : ExtendedBloch.PreBlochGroup.mk
      (∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (w i) 1) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 hmem
  simp only [map_sum, map_zsmul] at h0
  exact (Finset.sum_congr rfl fun i _ => by rw [flatClass_eq (h i)]).trans h0

/-- Three of five Ptolemy relations among ten numbers give the other two. -/
lemma isFlat_of_three (L : Fin 5 → Fin 5 → ℂ)
    (h0 : IsFlat (pairFlattening fun a b => L ((0 : Fin 5).succAbove a) ((0 : Fin 5).succAbove b)))
    (h1 : IsFlat (pairFlattening fun a b => L ((1 : Fin 5).succAbove a) ((1 : Fin 5).succAbove b)))
    (h3 : IsFlat (pairFlattening fun a b => L ((3 : Fin 5).succAbove a) ((3 : Fin 5).succAbove b)))
    (i : Fin 5) : IsFlat (pairFlattening fun a b => L (i.succAbove a) (i.succAbove b)) := by
  have r0 := (isFlat_pairFlattening_iff _).1 h0
  have r1 := (isFlat_pairFlattening_iff _).1 h1
  have r3 := (isFlat_pairFlattening_iff _).1 h3
  simp [Fin.succAbove] at r0 r1 r3
  have e24 := Complex.exp_ne_zero (L 2 4)
  have e14 := Complex.exp_ne_zero (L 1 4)
  fin_cases i
  · exact h0
  · exact h1
  · rw [isFlat_pairFlattening_iff]
    simp [Fin.succAbove]
    refine mul_left_cancel₀ e24 ?_
    linear_combination -Complex.exp (L 0 4) * r0 + Complex.exp (L 1 4) * r1 +
      Complex.exp (L 3 4) * r3
  · exact h3
  · rw [isFlat_pairFlattening_iff]
    simp [Fin.succAbove]
    refine mul_left_cancel₀ (mul_ne_zero e24 e14) ?_
    linear_combination -(Complex.exp (L 1 2) * Complex.exp (L 1 4)) * r1 +
      Complex.exp (L 2 3) * Complex.exp (L 1 4) * r3 +
      Complex.exp (L 0 2) * Complex.exp (L 1 4) * r0

/-! ### Functions on exponents -/

/-- The values of a function on exponents two steps above `α`. -/
def pairValue {k : ℕ} (L : (Fin k → ℕ) → ℂ) (α : Fin k → ℕ) (a b : Fin k) : ℂ :=
  L (α + Pi.single a 1 + Pi.single b 1)

/-- The pair of a function on exponents at the four labels `e`, based at `α`. -/
def pointFlattening {k : ℕ} (L : (Fin k → ℕ) → ℂ) (e : Fin 4 → Fin k) (α : Fin k → ℕ) : ℂ × ℂ :=
  pairFlattening fun a b => pairValue L α (e a) (e b)

/-- The tuples one below the sum `m`. -/
def predTuples (k m : ℕ) : Finset (Fin k → ℕ) :=
  (Finset.Nat.antidiagonalTuple k (m - 1)).filter fun β => ∑ i, β i + 1 = m

lemma mem_predTuples {k m : ℕ} {β : Fin k → ℕ} : β ∈ predTuples k m ↔ ∑ i, β i + 1 = m := by
  simp only [predTuples, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by omega, h⟩

lemma add_single_mem {k m : ℕ} {β : Fin k → ℕ} (hβ : β ∈ predTuples k m) (j : Fin k) :
    β + Pi.single j 1 ∈ Finset.Nat.antidiagonalTuple k m := by
  rw [mem_predTuples] at hβ
  simp [Finset.Nat.mem_antidiagonalTuple, Finset.sum_add_distrib, hβ]

/-- The tuples vanishing at `j` are what remains of all tuples after removing the shifts. -/
lemma sum_antidiagonalTuple_sub {A : Type*} [AddCommGroup A] {k m : ℕ} (j : Fin (k + 1))
    (f : (Fin (k + 1) → ℕ) → A) :
    ∑ α ∈ Finset.Nat.antidiagonalTuple (k + 1) m, f α -
        ∑ β ∈ predTuples (k + 1) m, f (β + Pi.single j 1) =
      ∑ α ∈ Finset.Nat.antidiagonalTuple k m, f (j.insertNth (0 : ℕ) α) := by
  rw [sub_eq_iff_eq_add, ← Finset.sum_filter_add_sum_filter_not _ (fun α => α j = 0)]
  congr 1
  · refine Finset.sum_nbij' (fun α => j.removeNth α) (fun α => j.insertNth (0 : ℕ) α)
      (fun α hα => ?_) (fun α hα => ?_) (fun α hα => ?_) 
      (fun α _ => Fin.removeNth_insertNth (α := fun _ => ℕ) j 0 α)
      (fun α hα => ?_)
    · simp only [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hα
      simp only [Finset.Nat.mem_antidiagonalTuple]
      rw [← hα.1, Fin.sum_univ_succAbove _ j, hα.2, zero_add]
      rfl
    · simp only [Finset.Nat.mem_antidiagonalTuple] at hα
      simp [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succAbove _ j, hα]
    · have hj := (Finset.mem_filter.1 hα).2
      simp [← hj]
    · have hj := (Finset.mem_filter.1 hα).2
      simp [← hj]
  · refine Finset.sum_nbij' (fun α => α - Pi.single j 1) (fun β => β + Pi.single j 1)
      (fun α hα => ?_) (fun β hβ => ?_) (fun α hα => ?_) (fun β _ => ?_) (fun α hα => ?_)
    · simp only [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hα
      rw [mem_predTuples, ← hα.1, Fin.sum_univ_succAbove _ j,
        Fin.sum_univ_succAbove (f := α) j]
      simp [Fin.succAbove_ne]
      omega
    · exact Finset.mem_filter.2 ⟨add_single_mem hβ j, by simp⟩
    rotate_left
    · funext x
      simp
    all_goals
      have hj := (Finset.mem_filter.1 hα).2
      have e : α - Pi.single j 1 + Pi.single j 1 = α := by
        funext x
        rcases eq_or_ne x j with rfl | hx
        · simp; omega
        · simp [hx]
      simp [e]

/-- The ten logarithms of five points in a plane, each pair standing for the other three. -/
def dualLog (L : (Fin 5 → ℕ) → ℂ) (β : Fin 5 → ℕ) (l m : Fin 5) : ℂ :=
  L fun x => β x + if x = l ∨ x = m then 0 else 1

lemma pairFlattening_dualLog (L : (Fin 5 → ℕ) → ℂ) (β : Fin 5 → ℕ) (i : Fin 5) :
    pairFlattening (fun a b => dualLog L β (i.succAbove a) (i.succAbove b)) =
      pointFlattening L i.succAbove (β + Pi.single i 1) := by
  have key : ∀ a b c d : Fin 4,
      (∀ y, (if y = a ∨ y = b then 0 else 1) = (if y = c then 1 else 0) + if y = d then 1 else 0) →
      dualLog L β (i.succAbove a) (i.succAbove b) =
        L (β + Pi.single i 1 + Pi.single (i.succAbove c) 1 + Pi.single (i.succAbove d) 1) := by
    intro a b c d hy
    refine congrArg L (funext fun x => ?_)
    rcases Fin.eq_self_or_eq_succAbove i x with rfl | ⟨y, rfl⟩
    · simp [Fin.ne_succAbove]
    · simp [Pi.single_apply, Fin.succAbove_ne, hy y, add_assoc]
  simp only [pairFlattening, pointFlattening, pairValue]
  rw [key 0 3 1 2 (by decide), key 1 2 0 3 (by decide), key 0 2 1 3 (by decide),
    key 1 3 0 2 (by decide), key 0 1 2 3 (by decide), key 2 3 0 1 (by decide)]
  exact Prod.ext (by ring) (by ring)

/-- The identity between the subsimplices of a simplex and those of its faces, for any choice
of the exponents. -/
theorem sum_omit_eq_zero {ι κ : Type} (L : (Fin 5 → ℕ) → ℂ) (A : Finset ι) (B : Finset κ)
    (a : ι → Fin 5 → ℕ) (b : κ → Fin 5 → ℕ)
    (hA : ∀ x ∈ A, ∀ i : Fin 5, IsFlat (pointFlattening L i.succAbove (a x)))
    (hB : ∀ y ∈ B, ∀ i : Fin 5, IsFlat (pointFlattening L i.succAbove (b y + Pi.single i 1))) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) •
      (∑ x ∈ A, flatClass (pointFlattening L i.succAbove (a x)) -
        ∑ y ∈ B, flatClass (pointFlattening L i.succAbove (b y + Pi.single i 1))) = 0 := by
  have hmul : ∀ {υ : Type} (z : ℤ) (S : Finset υ) (f : υ → ExtendedBloch.PreBlochGroup),
      z • ∑ x ∈ S, f x = ∑ x ∈ S, z • f x := fun z S f => map_sum (zsmulAddGroupHom z) f S
  simp only [zsmul_sub, hmul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (t := B), Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
  · intro y hy
    simp only [← pairFlattening_dualLog] at hB ⊢
    exact sum_flatClass_eq_zero _ (hB y hy)
  · intro x hx
    exact sum_flatClass_eq_zero (pairValue L (a x)) (hA x hx)

/-! ### Five blocks -/

variable {n : ℕ}

/-- The first `k` members of one sequence, then another. -/
def concatSeq {α : Type*} (k : ℕ) (U V : ℕ → α) (j : ℕ) : α :=
  if j < k then U j else V (j - k)

/-- The members of five sequences in lexicographic order. -/
def fiveCol {α : Type*} (c : Fin 5 → ℕ → α) (t : Fin 5 → ℕ) : ℕ → α :=
  concatSeq (t 0 + t 1 + t 2 + t 3)
    (blockCol (fun i => c i.castSucc) fun i => t i.castSucc) (c 4)

lemma fiveCol_merge_zero {α : Type*} (c : Fin 5 → ℕ → α) (t : Fin 5 → ℕ) (k : ℕ) :
    fiveCol c t k =
      blockCol ![concatSeq (t 0) (c 0) (c 1), c 2, c 3, c 4] ![t 0 + t 1, t 2, t 3, t 4] k := by
  simp [fiveCol, blockCol, concatSeq]
  split_ifs <;> first | rfl | omega

lemma fiveCol_merge_one {α : Type*} (c : Fin 5 → ℕ → α) (t : Fin 5 → ℕ) (k : ℕ) :
    fiveCol c t k =
      blockCol ![c 0, concatSeq (t 1) (c 1) (c 2), c 3, c 4] ![t 0, t 1 + t 2, t 3, t 4] k := by
  simp [fiveCol, blockCol, concatSeq]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

lemma fiveCol_merge_three {α : Type*} (c : Fin 5 → ℕ → α) (t : Fin 5 → ℕ) (k : ℕ) :
    fiveCol c t k =
      blockCol ![c 0, c 1, c 2, concatSeq (t 3) (c 3) (c 4)] ![t 0, t 1, t 2, t 3 + t 4] k := by
  simp [fiveCol, blockCol, concatSeq]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

lemma fiveCol_insertNth_zero {α : Type*} (c : Fin 5 → ℕ → α) (i : Fin 5) (p : Fin 4 → ℕ) {k : ℕ}
    (hk : k < ∑ l, p l) :
    fiveCol c (i.insertNth (0 : ℕ) p) k = blockCol (fun l => c (i.succAbove l)) p k := by
  rw [Fin.sum_univ_four] at hk
  fin_cases i <;>
    simp [fiveCol, blockCol, concatSeq, Fin.insertNth, Fin.succAboveCases, Fin.succAbove,
      Fin.castPred, Fin.castLT, Fin.pred, Fin.subNat] <;>
    split_ifs <;> first | rfl | omega

lemma insertNth_add_single {k : ℕ} (i : Fin (k + 1)) (c : ℕ) (α : Fin k → ℕ) (a b : Fin k) :
    Fin.insertNth (α := fun _ => ℕ) i c (α + Pi.single a 1 + Pi.single b 1) =
      Fin.insertNth (α := fun _ => ℕ) i c α + Pi.single (i.succAbove a) 1 +
        Pi.single (i.succAbove b) 1 := by
  funext x
  rcases Fin.eq_self_or_eq_succAbove i x with rfl | ⟨y, rfl⟩
  · simp [Fin.ne_succAbove]
  · simp [Pi.single_apply]

/-- A pair read off blocks that satisfy the Ptolemy relation is flat. -/
lemma isFlat_of_blockDet {k : ℕ} {L : (Fin k → ℕ) → ℂ} {e : Fin 4 → Fin k} {α : Fin k → ℕ}
    {α' : Fin 4 → ℕ} (c : Fin 4 → ℕ → Fin n → ℂ) (hα : ∑ l, α' l + 2 = n)
    (h : ∀ a b, a < b → Complex.exp (L (α + Pi.single (e a) 1 + Pi.single (e b) 1)) =
      blockDet c (α' + Pi.single a 1 + Pi.single b 1)) :
    IsFlat (pointFlattening L e α) := by
  simp only [pointFlattening, isFlat_pairFlattening_iff, pairValue]
  rw [ h 0 3 (by decide), h 1 2 (by decide),
    h 0 1 (by decide), h 2 3 (by decide), h 0 2 (by decide), h 1 3 (by decide)]
  exact blockDet_ptolemy c hα (h 0 1 (by decide) ▸ Complex.exp_ne_zero _)

/-! ### Cosets -/

/-- The class of four cosets: the flattenings of all subsimplices, with principal logarithms of
the coordinates. -/
def cosetClass (q : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) :
    ExtendedBloch.PreBlochGroup :=
  ∑ α ∈ Finset.Nat.antidiagonalTuple 4 (n - 2),
    flatClass (pointFlattening (fun t => Complex.log (cosetDet q t)) id α)

lemma sum_add_single_add_single {k m : ℕ} {α : Fin k → ℕ}
    (hα : α ∈ Finset.Nat.antidiagonalTuple k m) (a b : Fin k) :
    ∑ i, (α + Pi.single a 1 + Pi.single b 1 : Fin k → ℕ) i = m + 2 := by
  simp [Finset.sum_add_distrib, Finset.Nat.mem_antidiagonalTuple.1 hα]

lemma cosetClass_smul (hn : 2 ≤ n) (x : SpecialLinearGroup (Fin n) ℂ)
    (q : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) :
    cosetClass (fun i => x • q i) = cosetClass q := by
  refine Finset.sum_congr rfl fun α hα => congrArg flatClass ?_
  refine congrArg pairFlattening (funext₂ fun a b => ?_)
  simp only [pairValue]
  rw [cosetDet_smul x (by rw [sum_add_single_add_single hα]; omega)]

/-- The columns of representatives of five cosets. -/
def fiveCosetCols (q : Fin 5 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) :
    Fin 5 → ℕ → Fin n → ℂ :=
  fun i => colSeq ((q i).out : SpecialLinearGroup (Fin n) ℂ)

/-- Five cosets are generic: no minor of their columns vanishes. -/
def FiveGeneric (q : Fin 5 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) : Prop :=
  ∀ t : Fin 5 → ℕ, ∑ i, t i = n → seqDet (fiveCol (fiveCosetCols q) t) ≠ 0

/-- The five-term relation of five generic cosets. -/
theorem sum_cosetClass_eq_zero (hn : 2 ≤ n)
    {q : Fin 5 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n} (hq : FiveGeneric q) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • cosetClass (fun l => q (i.succAbove l)) = 0 := by
  set c : Fin 5 → ℕ → Fin n → ℂ := fiveCosetCols q
  set L : (Fin 5 → ℕ) → ℂ := fun t => Complex.log (seqDet (fiveCol c t))
  have hexp : ∀ {α : Fin 5 → ℕ}, α ∈ Finset.Nat.antidiagonalTuple 5 (n - 2) → ∀ a b,
      Complex.exp (L (α + Pi.single a 1 + Pi.single b 1)) =
        seqDet (fiveCol c (α + Pi.single a 1 + Pi.single b 1)) := fun hα a b =>
    Complex.exp_log (hq _ (by rw [sum_add_single_add_single hα]; omega))
  have hflat : ∀ α ∈ Finset.Nat.antidiagonalTuple 5 (n - 2), ∀ i : Fin 5,
      IsFlat (pointFlattening L i.succAbove α) := by
    intro α hα
    have hs := Finset.Nat.mem_antidiagonalTuple.1 hα
    rw [Fin.sum_univ_five] at hs
    suffices H : IsFlat (pointFlattening L (0 : Fin 5).succAbove α) ∧
        IsFlat (pointFlattening L (1 : Fin 5).succAbove α) ∧
        IsFlat (pointFlattening L (3 : Fin 5).succAbove α) by
      exact isFlat_of_three (pairValue L α) H.1 H.2.1 H.2.2
    refine ⟨?_, ?_, ?_⟩
    · refine isFlat_of_blockDet (L := L) (e := (0 : Fin 5).succAbove) (α := α)
        ![concatSeq (α 0) (c 0) (c 1), c 2, c 3, c 4]
        (α' := ![α 0 + α 1, α 2, α 3, α 4]) (by simp [Fin.sum_univ_four]; omega) fun a b _ => ?_
      rw [hexp hα]
      refine (seqDet_congr fun k _ => fiveCol_merge_zero c _ k).trans ?_
      refine congrArg₂ blockDet (by simp [Fin.succ_ne_zero]) ?_
      funext x
      fin_cases x <;> fin_cases a <;> fin_cases b <;>
        simp [Fin.succAbove, Matrix.vecHead, Matrix.vecTail] <;> omega
    · refine isFlat_of_blockDet (L := L) (e := (1 : Fin 5).succAbove) (α := α)
        ![c 0, concatSeq (α 1) (c 1) (c 2), c 3, c 4]
        (α' := ![α 0, α 1 + α 2, α 3, α 4]) (by simp [Fin.sum_univ_four]; omega) fun a b _ => ?_
      rw [hexp hα]
      refine (seqDet_congr fun k _ => fiveCol_merge_one c _ k).trans ?_
      refine congrArg₂ blockDet (by simp [Fin.ne_succAbove]) ?_
      funext x
      fin_cases x <;> fin_cases a <;> fin_cases b <;>
        simp [Fin.succAbove, Matrix.vecHead, Matrix.vecTail] <;> omega
    · refine isFlat_of_blockDet (L := L) (e := (3 : Fin 5).succAbove) (α := α)
        ![c 0, c 1, c 2, concatSeq (α 3) (c 3) (c 4)]
        (α' := ![α 0, α 1, α 2, α 3 + α 4]) (by simp [Fin.sum_univ_four]; omega) fun a b _ => ?_
      rw [hexp hα]
      refine (seqDet_congr fun k _ => fiveCol_merge_three c _ k).trans ?_
      refine congrArg₂ blockDet (by simp [Fin.ne_succAbove]) ?_
      funext x
      fin_cases x <;> fin_cases a <;> fin_cases b <;>
        simp [Fin.succAbove, Matrix.vecHead, Matrix.vecTail] <;> omega
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
    (sum_omit_eq_zero L _ _ id id hflat fun β hβ i => hflat _ (add_single_mem hβ i) i)
  simp only [id_eq]
  rw [sum_antidiagonalTuple_sub i fun α => flatClass (pointFlattening L i.succAbove α)]
  refine Finset.sum_congr rfl fun α hα => congrArg flatClass ?_
  refine congrArg pairFlattening (funext₂ fun a b => ?_)
  simp only [pairValue, id_eq, ← insertNth_add_single]
  refine congrArg Complex.log (seqDet_congr fun k hk => (fiveCol_insertNth_zero c i _ ?_).symm)
  have := sum_add_single_add_single hα a b
  omega

end Ptolemy

end
