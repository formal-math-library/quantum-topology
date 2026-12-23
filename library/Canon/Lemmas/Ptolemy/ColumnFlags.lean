/-
Sequences of vectors in general position and the determinants of their initial segments.
-/
import Canon.Lemmas.Ptolemy.BlockDeterminant
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Sequences of vectors in general position

Over a field, two or three sequences of `n` vectors whose initial segments are in general
position are determined by the determinants of initial segments, up to a common linear map and
unitriangular changes; and determinants can be prescribed.

## Main results

* `Ptolemy.blockDet_ptolemy`: the Ptolemy relation.
* `Ptolemy.eq_zero_of_lowering`: a linear map that lowers two opposite flags is zero.
* `Ptolemy.exists_matrix_pair`: two pairs with the same determinants differ by a linear map.
* `Ptolemy.sub_mem_span_of_tripleDet_eq`: a third sequence is determined.
* `Ptolemy.exists_pair`, `Ptolemy.exists_triple`: prescribed determinants.
-/

open Finset Matrix Submodule

namespace Ptolemy

variable {K : Type*} [Field K] {n : ℕ}

/-- The three-term relation for determinants sharing all columns but two. -/
lemma seqDet_plucker (hn : 1 < n) (U : ℕ → Fin n → K) (a b c d : Fin n → K)
    (h : seqDet (insertSeq 0 a (insertSeq 0 b U)) ≠ 0) :
    seqDet (insertSeq 0 a (insertSeq 0 b U)) * seqDet (insertSeq 0 c (insertSeq 0 d U)) +
        seqDet (insertSeq 0 a (insertSeq 0 d U)) * seqDet (insertSeq 0 b (insertSeq 0 c U)) =
      seqDet (insertSeq 0 a (insertSeq 0 c U)) * seqDet (insertSeq 0 b (insertSeq 0 d U)) := by
  obtain ⟨x, hx⟩ := exists_sum_eq_of_isUnit_seqDet (isUnit_iff_ne_zero.2 h) c
  set i₀ : Fin n := ⟨0, by omega⟩
  set i₁ : Fin n := ⟨1, hn⟩
  have hc : ∀ z : Fin n → K, seqDet (insertSeq 0 c (insertSeq 0 z U)) =
      x i₀ * seqDet (insertSeq 0 a (insertSeq 0 z U)) +
        x i₁ * seqDet (insertSeq 0 b (insertSeq 0 z U)) := by
    intro z
    simp only [← consDet_apply (show 0 < n by omega)]
    conv_lhs => rw [← hx, map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [Finset.sum_eq_add i₀ i₁ (by simp [i₀, i₁, Fin.ext_iff]) ?_ (by simp) (by simp)]
    · simp [i₀, i₁, insertSeq]
    intro k _ hk
    have h0 : (k : ℕ) ≠ 0 := fun h => hk.1 (Fin.ext h)
    have h1 : (k : ℕ) ≠ 1 := fun h => hk.2 (Fin.ext h)
    have e : insertSeq 0 a (insertSeq 0 b U) k = insertSeq 0 z U ((k : ℕ) - 1) := by
      simp [insertSeq, h0, show (k : ℕ) - 1 ≠ 0 by omega]
    rw [e, consDet_self _ _ (by omega), mul_zero]
  have haa : seqDet (insertSeq 0 a (insertSeq 0 a U)) = 0 :=
    seqDet_eq_zero (k := 0) (l := 1) (by omega) hn zero_ne_one (by simp [insertSeq])
  have hbb : seqDet (insertSeq 0 b (insertSeq 0 b U)) = 0 :=
    seqDet_eq_zero (k := 0) (l := 1) (by omega) hn zero_ne_one (by simp [insertSeq])
  have hca := hc a
  have hcb := hc b
  rw [haa, seqDet_cons_cons hn c a, seqDet_cons_cons hn b a] at hca
  rw [hbb, seqDet_cons_cons hn c b] at hcb
  rw [hc d]
  linear_combination seqDet (insertSeq 0 a (insertSeq 0 d U)) * (-hcb) +
    seqDet (insertSeq 0 b (insertSeq 0 d U)) * hca

/-- The Ptolemy relation. -/
lemma blockDet_ptolemy (c : Fin 4 → ℕ → Fin n → K) {α : Fin 4 → ℕ} (hα : ∑ l, α l + 2 = n)
    (h : blockDet c (α + Pi.single 0 1 + Pi.single 1 1) ≠ 0) :
    blockDet c (α + Pi.single 0 1 + Pi.single 3 1) *
          blockDet c (α + Pi.single 1 1 + Pi.single 2 1) +
        blockDet c (α + Pi.single 0 1 + Pi.single 1 1) *
          blockDet c (α + Pi.single 2 1 + Pi.single 3 1) =
      blockDet c (α + Pi.single 0 1 + Pi.single 2 1) *
        blockDet c (α + Pi.single 1 1 + Pi.single 3 1) := by
  have e := fun i j (hij : i < j) => blockDet_add_single_add_single c hα (i := i) (j := j) hij
  rw [e 0 1 (by decide)] at h
  have hP := seqDet_plucker (show 1 < n by omega) (blockCol c α) (c 0 (α 0)) (c 1 (α 1))
    (c 2 (α 2)) (c 3 (α 3)) (right_ne_zero_of_mul h)
  rw [e 0 3 (by decide), e 1 2 (by decide), e 0 1 (by decide), e 2 3 (by decide),
    e 0 2 (by decide), e 1 3 (by decide)]
  simp only [pow_add]
  linear_combination ((-1) ^ blockStart α 0 * (-1) ^ α 0 * ((-1) ^ blockStart α 1 * (-1) ^ α 1) *
    ((-1) ^ blockStart α 2 * (-1) ^ α 2) * ((-1) ^ blockStart α 3 * (-1) ^ α 3) : K) * hP

/-! ### Three sequences -/

variable (A B C : ℕ → Fin n → K)

/-- The determinant of the first `a`, `b` and `m` members of three sequences. -/
def tripleDet (a b m : ℕ) : K :=
  blockDet ![A, B, C, 0] ![a, b, m, 0]

lemma tripleDet_congr {A A' B B' C C' : ℕ → Fin n → K} {a b m : ℕ} (h : a + b + m = n)
    (hA : ∀ j < a, A j = A' j) (hB : ∀ j < b, B j = B' j) (hC : ∀ j < m, C j = C' j) :
    tripleDet A B C a b m = tripleDet A' B' C' a b m := by
  refine blockDet_congr (by simpa [Fin.sum_univ_four] using h) fun i j hj => ?_
  fin_cases i <;> simp_all

lemma tripleDet_all_left : tripleDet A B C n 0 0 = seqDet A :=
  seqDet_congr fun k hk => by simp [blockCol, hk]

lemma tripleDet_all_middle : tripleDet A B C 0 n 0 = seqDet B :=
  seqDet_congr fun k hk => by simp [blockCol, hk]

lemma tripleDet_all_right : tripleDet A B C 0 0 n = seqDet C :=
  seqDet_congr fun k hk => by simp [blockCol, hk]

lemma tripleDet_succ_right (hn : 0 < n) {a b m : ℕ} (h : a + b + m + 1 = n) :
    tripleDet A B C a b (m + 1) =
      (-1) ^ (a + b + m) * consDet hn (blockCol ![A, B, C, 0] ![a, b, m, 0]) (C m) := by
  have := blockDet_add_single hn ![A, B, C, 0] (t := ![a, b, m, 0])
    (by simpa [Fin.sum_univ_four] using h) 2
  rw [(blockStart_values _).2.2.1] at this
  have e : ![a, b, m + 1, 0] = ![a, b, m, 0] + Pi.single 2 1 := by funext i; fin_cases i <;> simp
  rw [tripleDet, e]
  simpa using this

lemma tripleDet_succ_middle (hn : 0 < n) {a b m : ℕ} (h : a + b + m + 1 = n) :
    tripleDet A B C a (b + 1) m =
      (-1) ^ (a + b) * consDet hn (blockCol ![A, B, C, 0] ![a, b, m, 0]) (B b) := by
  have := blockDet_add_single hn ![A, B, C, 0] (t := ![a, b, m, 0])
    (by simpa [Fin.sum_univ_four] using h) 1
  rw [(blockStart_values _).2.1] at this
  have e : ![a, b + 1, m, 0] = ![a, b, m, 0] + Pi.single 1 1 := by funext i; fin_cases i <;> simp
  rw [tripleDet, e]
  simpa using this

lemma tripleDet_succ_left (hn : 0 < n) {a b m : ℕ} (h : a + b + m + 1 = n) :
    tripleDet A B C (a + 1) b m =
      (-1) ^ a * consDet hn (blockCol ![A, B, C, 0] ![a, b, m, 0]) (A a) := by
  have := blockDet_add_single hn ![A, B, C, 0] (t := ![a, b, m, 0])
    (by simpa [Fin.sum_univ_four] using h) 0
  rw [(blockStart_values _).1, zero_add] at this
  have e : ![a + 1, b, m, 0] = ![a, b, m, 0] + Pi.single 0 1 := by funext i; fin_cases i <;> simp
  rw [tripleDet, e]
  simpa using this

lemma consDet_left_eq_zero (hn : 0 < n) {a b m j : ℕ} (h : a + b + m + 1 = n) (hj : j < a) :
    consDet hn (blockCol ![A, B, C, 0] ![a, b, m, 0]) (A j) = 0 := by
  have : blockCol ![A, B, C, 0] ![a, b, m, 0] j = A j := by simp [blockCol, hj]
  rw [← this]
  exact consDet_self hn _ (by omega)

lemma consDet_middle_eq_zero (hn : 0 < n) {a b m j : ℕ} (h : a + b + m + 1 = n) (hj : j < b) :
    consDet hn (blockCol ![A, B, C, 0] ![a, b, m, 0]) (B j) = 0 := by
  have : blockCol ![A, B, C, 0] ![a, b, m, 0] (a + j) = B j := by simp [blockCol, hj]
  rw [← this]
  exact consDet_self hn _ (by omega)

lemma consDet_right_eq_zero (hn : 0 < n) {a b m j : ℕ} (h : a + b + m + 1 = n) (hj : j < m) :
    consDet hn (blockCol ![A, B, C, 0] ![a, b, m, 0]) (C j) = 0 := by
  have : blockCol ![A, B, C, 0] ![a, b, m, 0] (a + b + j) = C j := by
    simp [blockCol, hj, show ¬a + b + j < a + b by omega, show ¬a + b + j < a by omega]
  rw [← this]
  exact consDet_self hn _ (by omega)

lemma exists_right_next (hn : 0 < n) {m : ℕ}
    (hgen : ∀ a b, a + b + m = n → tripleDet A B C a b m ≠ 0) (val : ℕ → K) :
    ∃ v, ∀ a b, a + b + m + 1 = n →
      consDet hn (blockCol ![A, B, C, 0] ![a, b, m, 0]) v = val b := by
  suffices ∀ j, ∃ v, ∀ a b, a + b + m + 1 = n → a < j →
      consDet hn (blockCol ![A, B, C, 0] ![a, b, m, 0]) v = val b by
    obtain ⟨v, hv⟩ := this n
    exact ⟨v, fun a b h => hv a b h (by omega)⟩
  intro j
  induction j with
  | zero => exact ⟨0, fun a b _ h => absurd h (Nat.not_lt_zero a)⟩
  | succ j ih =>
    obtain ⟨v, hv⟩ := ih
    by_cases hj : j + m + 1 ≤ n
    swap
    · exact ⟨v, fun a b h ha => hv a b h (by omega)⟩
    set b₀ := n - (j + m + 1) with hb₀
    set φ := consDet hn (blockCol ![A, B, C, 0] ![j, b₀, m, 0]) with hφ
    have hpivot : φ (B b₀) ≠ 0 := fun h0 => hgen j (b₀ + 1) (by omega) (by
      rw [tripleDet_succ_middle A B C hn (by omega), ← hφ, h0, mul_zero])
    refine ⟨v + ((val b₀ - φ v) / φ (B b₀)) • B b₀, fun a b h ha => ?_⟩
    rw [map_add, map_smul, smul_eq_mul]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | ha
    · rw [hv a b h ha, consDet_middle_eq_zero A B C hn h (j := b₀) (by omega), mul_zero, add_zero]
    · subst ha
      obtain rfl : b = b₀ := by omega
      rw [← hφ, div_mul_cancel₀ _ hpivot, add_sub_cancel]

/-- A vector killed by all the determinants with `m` members of the third sequence is a
combination of those members. -/
lemma mem_span_of_consDet_eq_zero (hn : 0 < n) {m : ℕ} (hm : m ≤ n)
    (hgen : ∀ a b, a + b + m = n → tripleDet A B C a b m ≠ 0) {w : Fin n → K}
    (hw : ∀ a b, a + b + m + 1 = n →
      consDet hn (blockCol ![A, B, C, 0] ![a, b, m, 0]) w = 0) :
    w ∈ span K (C '' Set.Iio m) := by
  have hspan : ∀ b, b ≤ n - m → w ∈ span K (B '' Set.Iio b ∪ C '' Set.Iio m) →
      w ∈ span K (C '' Set.Iio m) := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      intro hb hmem
      refine ih (by omega) ?_
      have e : B '' Set.Iio (b + 1) ∪ C '' Set.Iio m =
          insert (B b) (B '' Set.Iio b ∪ C '' Set.Iio m) := by
        rw [show Set.Iio (b + 1) = insert b (Set.Iio b) by ext; simp, Set.image_insert_eq,
          Set.insert_union]
      rw [e, mem_span_insert] at hmem
      obtain ⟨x, z, hz, rfl⟩ := hmem
      set a := n - (b + m + 1)
      set φ := consDet hn (blockCol ![A, B, C, 0] ![a, b, m, 0]) with hφ
      have hφz : φ z = 0 := by
        refine LinearMap.mem_ker.1 ((span_le (p := LinearMap.ker φ)).2 ?_ hz)
        rintro _ (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact consDet_middle_eq_zero A B C hn (by omega) hj
        · exact consDet_right_eq_zero A B C hn (by omega) hj
      have h0 := hw a b (by omega)
      rw [← hφ, map_add, map_smul, hφz, add_zero, smul_eq_mul] at h0
      have hpivot : φ (B b) ≠ 0 := fun h0' => hgen a (b + 1) (by omega) (by
        rw [tripleDet_succ_middle A B C hn (by omega), ← hφ, h0', mul_zero])
      rw [(mul_eq_zero.1 h0).resolve_right hpivot, zero_smul, zero_add]
      exact hz
  refine hspan (n - m) le_rfl ?_
  obtain ⟨x, rfl⟩ := exists_sum_eq_of_isUnit_seqDet
    (isUnit_iff_ne_zero.2 (hgen 0 (n - m) (by omega))) w
  refine sum_mem fun k _ => smul_mem _ _ (subset_span ?_)
  by_cases hk : (k : ℕ) < n - m
  · exact Or.inl ⟨k, hk, by simp [blockCol, hk]⟩
  · refine Or.inr ⟨k - (n - m), show (k : ℕ) - (n - m) < m by omega, ?_⟩
    simp [blockCol, hk, show (k : ℕ) < n - m + m by omega]

/-- The third sequence is determined by the determinants, up to unitriangular changes. -/
lemma sub_mem_span_of_tripleDet_eq {C' : ℕ → Fin n → K}
    (hgen : ∀ a b m, a + b + m = n → tripleDet A B C a b m ≠ 0)
    (heq : ∀ a b m, a + b + m = n → tripleDet A B C' a b m = tripleDet A B C a b m) :
    ∀ m < n, C' m - C m ∈ span K (C '' Set.Iio m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hn : 0 < n := by omega
    refine mem_span_of_consDet_eq_zero A B C hn hm.le (fun a b h => hgen a b m h)
      fun a b h => ?_
    have h1 : tripleDet A B (Function.update C m (C' m)) a b (m + 1) =
        tripleDet A B C' a b (m + 1) := by
      refine (blockDet_eq_of_sub_mem_span (by simp [Fin.sum_univ_four]; omega) ?_).symm
      intro i j hj
      fin_cases i
      · simp
      · simp
      · simp only [Fin.reduceFinMk, Matrix.cons_val] at hj ⊢
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [Function.update_of_ne hj.ne]
          refine span_mono ?_ (ih j hj (by omega))
          rintro _ ⟨l, hl, rfl⟩
          exact ⟨l, hl, Function.update_of_ne (Nat.ne_of_lt (lt_trans hl hj)) _ _⟩
        · simp
      · simp
    rw [heq a b (m + 1) (by omega), tripleDet_succ_right _ _ _ hn h,
      tripleDet_succ_right _ _ _ hn h, Function.update_self] at h1
    have e : consDet hn (blockCol ![A, B, Function.update C m (C' m), 0] ![a, b, m, 0]) (C' m) =
        consDet hn (blockCol ![A, B, C, 0] ![a, b, m, 0]) (C' m) := by
      refine seqDet_congr fun k hk => ?_
      simp only [insertSeq, Nat.not_lt_zero, if_false]
      split_ifs with hk0
      · rfl
      obtain ⟨i, j, hj, hkj⟩ := exists_start_add (t := ![a, b, m, 0]) (k := k - 1)
        (by simp [Fin.sum_univ_four]; omega)
      rw [hkj, blockCol_start_add _ hj, blockCol_start_add _ hj]
      fin_cases i <;> simp_all [Function.update_of_ne, Nat.ne_of_lt]
    rw [e] at h1
    rw [map_sub, sub_eq_zero]
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h1

/-- A third sequence with prescribed determinants. -/
lemma exists_triple (val : ℕ → ℕ → ℕ → K) (hval : ∀ a b m, a + b + m = n → val a b m ≠ 0)
    (hAB : ∀ a b, a + b = n → tripleDet A B 0 a b 0 = val a b 0) :
    ∃ C : ℕ → Fin n → K, ∀ a b m, a + b + m = n → tripleDet A B C a b m = val a b m := by
  suffices ∀ j, ∃ C : ℕ → Fin n → K,
      ∀ a b m, a + b + m = n → m ≤ j → tripleDet A B C a b m = val a b m by
    obtain ⟨C, hC⟩ := this n
    exact ⟨C, fun a b m h => hC a b m h (by omega)⟩
  intro j
  induction j with
  | zero => exact ⟨0, fun a b m h hm => by obtain rfl := Nat.le_zero.1 hm; exact hAB a b h⟩
  | succ j ih =>
    obtain ⟨C, hC⟩ := ih
    by_cases hj : j + 1 ≤ n
    swap
    · exact ⟨C, fun a b m h hm => hC a b m h (by omega)⟩
    have hn : 0 < n := by omega
    obtain ⟨v, hv⟩ := exists_right_next A B C hn (m := j)
      (fun a b h => hC a b j h le_rfl ▸ hval a b j h)
      (fun b => (-1) ^ (n - 1) * val (n - (b + j + 1)) b (j + 1))
    refine ⟨Function.update C j v, fun a b m h hm => ?_⟩
    rcases lt_or_eq_of_le hm with hm | rfl
    · rw [tripleDet_congr (C' := C) h (fun _ _ => rfl) (fun _ _ => rfl)
        (fun l hl => Function.update_of_ne (Nat.ne_of_lt (by omega)) _ _), hC a b m h (by omega)]
    · rw [tripleDet_succ_right _ _ _ hn (by omega), Function.update_self]
      have e : consDet hn (blockCol ![A, B, Function.update C j v, 0] ![a, b, j, 0]) v =
          consDet hn (blockCol ![A, B, C, 0] ![a, b, j, 0]) v := by
        refine seqDet_congr fun k hk => ?_
        simp only [insertSeq, Nat.not_lt_zero, if_false]
        split_ifs with hk0
        · rfl
        obtain ⟨i, l, hl, hkl⟩ := exists_start_add (t := ![a, b, j, 0]) (k := k - 1)
          (by simp [Fin.sum_univ_four]; omega)
        rw [hkl, blockCol_start_add _ hl, blockCol_start_add _ hl]
        fin_cases i <;> simp_all [Function.update_of_ne, Nat.ne_of_lt]
      rw [e, hv a b (by omega), show n - (b + j + 1) = a by omega,
        show a + b + j = n - 1 by omega, ← mul_assoc, ← mul_pow]
      simp

/-- A second sequence with prescribed determinants, along multiples of the first. -/
lemma exists_pair (val : ℕ → K) (hval : ∀ b ≤ n, val b ≠ 0) (h0 : seqDet A = val 0) :
    ∃ B : ℕ → Fin n → K, ∀ a b, a + b = n → tripleDet A B 0 a b 0 = val b := by
  suffices ∀ j, ∃ B : ℕ → Fin n → K,
      ∀ a b, a + b = n → b ≤ j → tripleDet A B 0 a b 0 = val b by
    obtain ⟨B, hB⟩ := this n
    exact ⟨B, fun a b h => hB a b h (by omega)⟩
  intro j
  induction j with
  | zero =>
    refine ⟨0, fun a b h hb => ?_⟩
    obtain rfl := Nat.le_zero.1 hb
    rw [show a = n by omega, tripleDet_all_left, h0]
  | succ j ih =>
    obtain ⟨B, hB⟩ := ih
    by_cases hj : j + 1 ≤ n
    swap
    · exact ⟨B, fun a b h hb => hB a b h (by omega)⟩
    have hn : 0 < n := by omega
    set a₀ := n - (j + 1)
    set φ := consDet hn (blockCol ![A, B, 0, 0] ![a₀, j, 0, 0]) with hφ
    have hpivot : φ (A a₀) ≠ 0 := fun h => hval j (by omega) (by
      rw [← hB (a₀ + 1) j (by omega) le_rfl, tripleDet_succ_left A B 0 hn (by omega), ← hφ, h,
        mul_zero])
    refine ⟨Function.update B j (((-1) ^ (a₀ + j) * val (j + 1) / φ (A a₀)) • A a₀),
      fun a b h hb => ?_⟩
    rcases lt_or_eq_of_le hb with hb | rfl
    · rw [tripleDet_congr (B' := B) (C' := 0) (by omega) (fun _ _ => rfl)
        (fun l hl => Function.update_of_ne (Nat.ne_of_lt (by omega)) _ _) (fun _ _ => rfl),
        hB a b h (by omega)]
    · obtain rfl : a = a₀ := by omega
      rw [tripleDet_succ_middle _ _ _ hn (by omega), Function.update_self]
      have e : ∀ v, consDet hn (blockCol ![A, Function.update B j v, 0, 0] ![a₀, j, 0, 0]) v =
          φ v := by
        intro v
        refine seqDet_congr fun k hk => ?_
        simp only [insertSeq, Nat.not_lt_zero, if_false]
        split_ifs with hk0
        · rfl
        obtain ⟨i, l, hl, hkl⟩ := exists_start_add (t := ![a₀, j, 0, 0]) (k := k - 1)
          (by simp [Fin.sum_univ_four]; omega)
        rw [hkl, blockCol_start_add _ hl, blockCol_start_add _ hl]
        fin_cases i <;> simp_all [Function.update_of_ne, Nat.ne_of_lt]
      rw [e, map_smul, smul_eq_mul, div_mul_cancel₀ _ hpivot, ← mul_assoc, ← mul_pow]
      simp

/-! ### Pairs -/

/-- A member of the second sequence, changed by the earlier ones into the span of the first. -/
lemma exists_mem_span_sub_mem_span (hgen : ∀ a b, a + b = n → tripleDet A B C a b 0 ≠ 0)
    {k : ℕ} (hk : k < n) :
    ∃ s ∈ span K (A '' Set.Iio (n - k)), B k - s ∈ span K (B '' Set.Iio k) := by
  obtain ⟨x, hx⟩ := exists_sum_eq_of_isUnit_seqDet
    (isUnit_iff_ne_zero.2 (hgen (n - k) k (by omega))) (B k)
  refine ⟨∑ l ∈ univ.filter (fun l : Fin n => (l : ℕ) < n - k),
      x l • blockCol ![A, B, C, 0] ![n - k, k, 0, 0] l,
    sum_mem fun l hl => smul_mem _ _ (subset_span ?_), ?_⟩
  · have hl' := (Finset.mem_filter.1 hl).2
    exact ⟨l, hl', by simp [blockCol, hl']⟩
  · nth_rw 1 [← hx]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun l : Fin n => (l : ℕ) < n - k),
      add_sub_cancel_left]
    refine sum_mem fun l hl => smul_mem _ _ (subset_span ?_)
    have hl' := (Finset.mem_filter.1 hl).2
    refine ⟨l - (n - k), show (l : ℕ) - (n - k) < k by omega, ?_⟩
    simp [blockCol, hl', show (l : ℕ) < n - k + k by omega]

/-- A linear map that lowers both of two opposite flags is zero. -/
lemma eq_zero_of_lowering (hgen : ∀ a b, a + b = n → tripleDet A B C a b 0 ≠ 0)
    (f : (Fin n → K) →ₗ[K] Fin n → K) (hA : ∀ j < n, f (A j) ∈ span K (A '' Set.Iio j))
    (hB : ∀ j < n, f (B j) ∈ span K (B '' Set.Iio j)) : f = 0 := by
  suffices h : ∀ k < n, f (B k) = 0 by
    refine LinearMap.ext fun v => ?_
    obtain ⟨x, rfl⟩ := exists_sum_eq_of_isUnit_seqDet
      (isUnit_iff_ne_zero.2 (tripleDet_all_middle A B C ▸ hgen 0 n (zero_add n))) v
    simp [h _ (Fin.is_lt _)]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    obtain ⟨s, hs, hBs⟩ := exists_mem_span_sub_mem_span A B C hgen hk
    have hker : span K (B '' Set.Iio k) ≤ LinearMap.ker f :=
      span_le.2 fun _ ⟨l, hl, hl'⟩ => hl' ▸ ih l hl (lt_trans hl hk)
    have hfs : f (B k) = f s := by
      have := LinearMap.mem_ker.1 (hker hBs)
      rwa [map_sub, sub_eq_zero] at this
    have h1 : f (B k) ∈ span K (A '' Set.Iio (n - k - 1)) := by
      rw [hfs]
      have : span K (A '' Set.Iio (n - k)) ≤
          Submodule.comap f (span K (A '' Set.Iio (n - k - 1))) := by
        refine span_le.2 ?_
        rintro _ ⟨l, hl, rfl⟩
        have hl' : l < n - k := hl
        exact span_mono (Set.image_mono (Set.Iio_subset_Iio (by omega))) (hA l (by omega))
      exact this hs
    have h2 := hB k hk
    have hli : LinearIndependent K fun l : Fin n =>
        blockCol ![A, B, C, 0] ![n - k, k, 0, 0] l :=
      linearIndependent_cols_of_det_ne_zero (hgen (n - k) k (by omega))
    have hd := hli.disjoint_span_image
      (s := {l : Fin n | (l : ℕ) < n - k}) (t := {l : Fin n | n - k ≤ (l : ℕ)})
      (Set.disjoint_left.2 fun l (h : (l : ℕ) < n - k) (h' : n - k ≤ (l : ℕ)) => absurd h (not_lt.2 h'))
    refine Submodule.disjoint_def.1 hd _ (span_mono ?_ h1) (span_mono ?_ h2)
    · rintro _ ⟨l, hl, rfl⟩
      have hl' : l < n - k - 1 := hl
      exact ⟨⟨l, by omega⟩, show l < n - k by omega, by simp [blockCol, show l < n - k by omega]⟩
    · rintro _ ⟨l, hl, rfl⟩
      have hl' : l < k := hl
      exact ⟨⟨n - k + l, by omega⟩, Nat.le_add_right _ _, by simp [blockCol, hl']⟩

/-- The leading coefficient of an adapted member. -/
lemma smul_sub_mem_span (hgen : ∀ a b, a + b = n → tripleDet A B C a b 0 ≠ 0) {k : ℕ}
    (hk : k < n) {s : Fin n → K} (hs : s ∈ span K (A '' Set.Iio (n - k)))
    (hBs : B k - s ∈ span K (B '' Set.Iio k)) :
    ((-1) ^ k * tripleDet A B C (n - k - 1) (k + 1) 0 / tripleDet A B C (n - k) k 0) •
        A (n - k - 1) - s ∈ span K (A '' Set.Iio (n - k - 1)) := by
  set j := n - k - 1 with hj
  have hjk : n - k = j + 1 := by omega
  rw [hjk] at hs ⊢
  rw [show Set.Iio (j + 1) = insert j (Set.Iio j) by ext; simp, Set.image_insert_eq,
    mem_span_insert] at hs
  obtain ⟨x, z, hz, rfl⟩ := hs
  have hn : 0 < n := by omega
  set φ := consDet hn (blockCol ![A, B, C, 0] ![j, k, 0, 0]) with hφ
  have hφz : φ z = 0 := by
    refine LinearMap.mem_ker.1 ((span_le (p := LinearMap.ker φ)).2 ?_ hz)
    rintro _ ⟨l, hl, rfl⟩
    exact consDet_left_eq_zero A B C hn (by omega) hl
  have hφB : φ (B k - (x • A j + z)) = 0 := by
    refine LinearMap.mem_ker.1 ((span_le (p := LinearMap.ker φ)).2 ?_ hBs)
    rintro _ ⟨l, hl, rfl⟩
    exact consDet_middle_eq_zero A B C hn (by omega) hl
  rw [map_sub, map_add, map_smul, hφz, add_zero, sub_eq_zero, smul_eq_mul] at hφB
  have hd := hgen (j + 1) k (by omega)
  rw [tripleDet_succ_left A B C hn (by omega), ← hφ] at hd
  have hx : (-1) ^ k * tripleDet A B C j (k + 1) 0 / tripleDet A B C (j + 1) k 0 = x := by
    rw [tripleDet_succ_middle A B C hn (by omega), tripleDet_succ_left A B C hn (by omega), ← hφ,
      hφB, div_eq_iff hd]
    have : ((-1 : K) ^ k) * (-1) ^ (j + k) = (-1) ^ j := by
      rw [pow_add, mul_left_comm, ← mul_pow]; simp
    linear_combination (x * φ (A j)) * this
  rw [hx]
  simpa using neg_mem hz

/-- Two pairs with the same determinants differ by a linear map. -/
lemma exists_matrix_pair {A' B' : ℕ → Fin n → K}
    (hgen : ∀ a b, a + b = n → tripleDet A B C a b 0 ≠ 0)
    (heq : ∀ a b, a + b = n → tripleDet A' B' C a b 0 = tripleDet A B C a b 0) :
    ∃ P : Matrix (Fin n) (Fin n) K,
      (∀ j < n, P.mulVec (A j) - A' j ∈ span K (A' '' Set.Iio j)) ∧
        ∀ j < n, P.mulVec (B j) - B' j ∈ span K (B' '' Set.Iio j) := by
  have hgen' : ∀ a b, a + b = n → tripleDet A' B' C a b 0 ≠ 0 := fun a b h =>
    heq a b h ▸ hgen a b h
  choose s hs hBs using fun k (hk : k < n) => exists_mem_span_sub_mem_span A B C hgen hk
  choose s' hs' hBs' using fun k (hk : k < n) => exists_mem_span_sub_mem_span A' B' C hgen' hk
  set S : Matrix (Fin n) (Fin n) K := Matrix.of fun r k => s k k.2 r with hS
  set S' : Matrix (Fin n) (Fin n) K := Matrix.of fun r k => s' k k.2 r with hS'
  have hdet : S.det ≠ 0 := by
    have e : seqDet (fun k => if hk : k < n then s k hk else 0) = seqDet B := by
      refine seqDet_eq_of_sub_mem_span fun k hk => ?_
      rw [dif_pos hk, ← neg_sub]
      exact neg_mem (hBs k hk)
    have : S.det = seqDet (fun k => if hk : k < n then s k hk else 0) := by
      rw [seqDet]
      congr 1
      ext r k
      simp [hS]
    rw [this, e, ← tripleDet_all_middle A B C]
    exact hgen 0 n (zero_add n)
  refine ⟨S' * S⁻¹, ?_⟩
  have hP : ∀ k (hk : k < n), (S' * S⁻¹).mulVec (s k hk) = s' k hk := by
    intro k hk
    have : s k hk = S.mulVec (Pi.single ⟨k, hk⟩ 1) := by simp [hS]; rfl
    rw [this, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.mul_one]
    simp [hS']; rfl
  have step : ∀ {X X' : ℕ → Fin n → K} {j : ℕ},
      (∀ l < j, (S' * S⁻¹).mulVec (X l) - X' l ∈ span K (X' '' Set.Iio l)) →
      ∀ v ∈ span K (X '' Set.Iio j), (S' * S⁻¹).mulVec v ∈ span K (X' '' Set.Iio j) := by
    intro X X' j h v hv
    refine (span_le (p := (span K (X' '' Set.Iio j)).comap (S' * S⁻¹).mulVecLin)).2 ?_ hv
    rintro _ ⟨l, hl, rfl⟩
    have hl' : l < j := hl
    have := add_mem (span_mono (Set.image_mono (Set.Iio_subset_Iio hl'.le)) (h l hl'))
      (subset_span (s := X' '' Set.Iio j) ⟨l, hl, rfl⟩)
    simpa using this
  constructor
  · intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have hk : n - 1 - j < n := by omega
      have h1 := smul_sub_mem_span A B C hgen hk (hs _ hk) (hBs _ hk)
      have h2 := smul_sub_mem_span A' B' C hgen' hk (hs' _ hk) (hBs' _ hk)
      rw [heq _ _ (by omega), heq _ _ (by omega)] at h2
      rw [show n - (n - 1 - j) - 1 = j by omega] at h1 h2
      set x : K := (-1) ^ (n - 1 - j) * tripleDet A B C j (n - 1 - j + 1) 0 /
        tripleDet A B C (n - (n - 1 - j)) (n - 1 - j) 0 with hx
      have hx0 : x ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
        (hgen _ _ (by omega))) (hgen _ _ (by omega))
      have h3 := step (fun l hl => ih l hl (hl.trans hj)) _ h1
      rw [mulVec_sub, mulVec_smul, hP] at h3
      have h4 := smul_mem (span K (A' '' Set.Iio j)) x⁻¹ (sub_mem h3 h2)
      convert h4 using 1
      rw [sub_sub_sub_cancel_right, ← smul_sub, smul_smul, inv_mul_cancel₀ hx0, one_smul]
  · intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have h3 := step (fun l hl => ih l hl (hl.trans hj)) _ (hBs j hj)
      rw [mulVec_sub, hP] at h3
      have := sub_mem h3 (hBs' j hj)
      simpa using this

end Ptolemy
