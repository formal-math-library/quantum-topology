/-
Swaps of consecutive entries of standard Young tableaux, and connectedness.
-/
import Canon.Lemmas.Young.Standard
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Relation

/-!
# Swaps of consecutive entries of standard Young tableaux

The contents of the cells of a standard tableau, read in the order of the entries, determine
the tableau; consecutive contents are distinct, and so are contents two steps apart. Exchanging
the entries `i + 1` and `i + 2` gives a standard tableau exactly when their contents differ by
at least `2`, that is, when their cells are not adjacent; and any two standard tableaux of the
same shape are joined by such exchanges.

* `YoungDiagram.IsStdSeq.exists_lt_of_lt`, `YoungDiagram.IsStdSeq.le_of_le`: in a standard
  sequence every cell below a cell of the sequence comes earlier.
* `YoungDiagram.Std.content_zero`, `content_succ_ne`, `content_succ_succ_ne`,
  `content_injective`: the properties of content sequences.
* `YoungDiagram.Std.isStdSeq_comp_swap_iff`, `YoungDiagram.Std.swap`: the exchange of two
  consecutive entries.
* `YoungDiagram.Std.connected`: two standard tableaux of the same shape that agree on their
  first `k` entries are joined by exchanges at positions from `k` on.
-/

namespace YoungDiagram

variable {m : ℕ}

/-- In a standard sequence, every cell strictly below a cell of the sequence, in the product
order, occurs earlier in the sequence. -/
theorem IsStdSeq.exists_lt_of_lt {b : Fin m → ℕ × ℕ} (h : IsStdSeq b) {j : Fin m} {x : ℕ × ℕ}
    (hx : x < b j) : ∃ i, i < j ∧ b i = x := by
  have key : ∀ (n : ℕ) (j : Fin m), j.val = n → ∀ x : ℕ × ℕ, x < b j →
      ∃ i, i < j ∧ b i = x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hn x hx
      have hle : x.1 ≤ (b j).1 ∧ x.2 ≤ (b j).2 := hx.le
      by_cases h1 : x.1 < (b j).1
      · obtain ⟨i, hij, hi⟩ := h.2.1 j (by omega)
        have hxi : x ≤ b i := by
          rw [hi]
          exact ⟨by simp only; omega, hle.2⟩
        rcases hxi.eq_or_lt with heq | hlt
        · exact ⟨i, hij, heq.symm⟩
        · obtain ⟨i', hi'i, hi'⟩ := ih i.val (hn ▸ hij) i rfl x hlt
          exact ⟨i', hi'i.trans hij, hi'⟩
      · have h2 : x.2 < (b j).2 := by
          by_contra h2
          exact hx.ne (Prod.ext (by omega) (by omega))
        obtain ⟨i, hij, hi⟩ := h.2.2 j (by omega)
        have hxi : x ≤ b i := by
          rw [hi]
          exact ⟨hle.1, by simp only; omega⟩
        rcases hxi.eq_or_lt with heq | hlt
        · exact ⟨i, hij, heq.symm⟩
        · obtain ⟨i', hi'i, hi'⟩ := ih i.val (hn ▸ hij) i rfl x hlt
          exact ⟨i', hi'i.trans hij, hi'⟩
  exact key _ j rfl x hx

/-- In a standard sequence, a cell below another one, in the product order, comes first. -/
theorem IsStdSeq.le_of_le {b : Fin m → ℕ × ℕ} (h : IsStdSeq b) {i j : Fin m}
    (hij : b i ≤ b j) : i ≤ j := by
  rcases hij.eq_or_lt with heq | hlt
  · exact (h.1 heq).le
  · obtain ⟨i', hi'j, hi'⟩ := h.exists_lt_of_lt hlt
    exact (h.1 hi' ▸ hi'j).le

/-- Two cells whose contents `column - row` differ by at most one are comparable in the product
order. -/
theorem le_or_le_of_abs_content_sub_le_one {x y : ℕ × ℕ}
    (h : |((y.2 : ℤ) - (y.1 : ℤ)) - ((x.2 : ℤ) - (x.1 : ℤ))| ≤ 1) : x ≤ y ∨ y ≤ x := by
  rw [abs_le] at h
  by_cases h1 : x.1 < y.1
  · exact Or.inl ⟨h1.le, by omega⟩
  · by_cases h2 : y.1 < x.1
    · exact Or.inr ⟨h2.le, by omega⟩
    · rcases le_total x.2 y.2 with h3 | h3
      · exact Or.inl ⟨by omega, h3⟩
      · exact Or.inr ⟨by omega, h3⟩

namespace Std

/-- In a standard tableau, a cell below another one, in the product order, has the smaller
entry. -/
theorem le_of_box_le (T : Std m) {i j : Fin m} (h : T.box i ≤ T.box j) : i ≤ j :=
  T.isStdSeq.le_of_le h

/-- The first cell of a standard tableau has content `0`. -/
theorem content_zero (T : Std (m + 1)) : T.content 0 = 0 := by
  have h1 : (T.box 0).1 = 0 := by simpa using T.isStdSeq.fst_le 0
  have h2 : (T.box 0).2 = 0 := by simpa using T.isStdSeq.snd_le 0
  simp [content, h1, h2]

/-- Two consecutive entries of a standard tableau have different contents. -/
theorem content_succ_ne (T : Std m) (i : Fin m) (h : i.val + 1 < m) :
    T.content ⟨i.val + 1, h⟩ ≠ T.content i := by
  intro heq
  have hc : ((T.box ⟨i.val + 1, h⟩).2 : ℤ) - ((T.box ⟨i.val + 1, h⟩).1 : ℤ) =
      ((T.box i).2 : ℤ) - ((T.box i).1 : ℤ) := heq
  rcases le_or_le_of_abs_content_sub_le_one (x := T.box i) (y := T.box ⟨i.val + 1, h⟩)
    (by rw [hc]; simp) with hle | hle
  · have h1 : (T.box i).1 ≤ (T.box ⟨i.val + 1, h⟩).1 := hle.1
    have hne : T.box i ≠ T.box ⟨i.val + 1, h⟩ := fun e => by
      have := congrArg Fin.val (T.isStdSeq.1 e)
      simp at this
    have hlt : (T.box i).1 < (T.box ⟨i.val + 1, h⟩).1 := by
      by_contra hcon
      exact hne (Prod.ext (by omega) (by omega))
    obtain ⟨k, hkj, hk⟩ := T.isStdSeq.2.1 ⟨i.val + 1, h⟩ (by omega)
    have hik : i ≤ k := T.le_of_box_le (by
      rw [hk]
      exact ⟨by simp only; omega, hle.2⟩)
    have hki : k = i := by
      apply Fin.ext
      have h3 : k.val < i.val + 1 := hkj
      have h4 : i.val ≤ k.val := hik
      omega
    rw [hki] at hk
    have h5 : (T.box i).2 = (T.box ⟨i.val + 1, h⟩).2 := by rw [hk]
    omega
  · have h3 : i.val + 1 ≤ i.val := T.le_of_box_le hle
    omega

/-- Two entries of a standard tableau that are two steps apart have different contents. -/
theorem content_succ_succ_ne (T : Std m) (i : Fin m) (h : i.val + 2 < m) :
    T.content ⟨i.val + 2, h⟩ ≠ T.content i := by
  intro heq
  have hc : ((T.box ⟨i.val + 2, h⟩).2 : ℤ) - ((T.box ⟨i.val + 2, h⟩).1 : ℤ) =
      ((T.box i).2 : ℤ) - ((T.box i).1 : ℤ) := heq
  rcases le_or_le_of_abs_content_sub_le_one (x := T.box i) (y := T.box ⟨i.val + 2, h⟩)
    (by rw [hc]; simp) with hle | hle
  · have h1 : (T.box i).1 ≤ (T.box ⟨i.val + 2, h⟩).1 := hle.1
    have h2 : (T.box i).2 ≤ (T.box ⟨i.val + 2, h⟩).2 := hle.2
    have hne : T.box i ≠ T.box ⟨i.val + 2, h⟩ := fun e => by
      have := congrArg Fin.val (T.isStdSeq.1 e)
      simp at this
    have hlt : (T.box i).1 < (T.box ⟨i.val + 2, h⟩).1 := by
      by_contra hcon
      exact hne (Prod.ext (by omega) (by omega))
    -- the upper and the left neighbour of the later cell both sit strictly between the two
    obtain ⟨k, hkj, hk⟩ := T.isStdSeq.2.1 ⟨i.val + 2, h⟩ (by omega)
    obtain ⟨l, hlj, hl⟩ := T.isStdSeq.2.2 ⟨i.val + 2, h⟩ (by omega)
    have hik : i ≤ k := T.le_of_box_le (by
      rw [hk]
      exact ⟨by simp only; omega, h2⟩)
    have hil : i ≤ l := T.le_of_box_le (by
      rw [hl]
      exact ⟨h1, by simp only; omega⟩)
    have hki : k ≠ i := fun e => by
      rw [e] at hk
      have h5 : (T.box i).2 = (T.box ⟨i.val + 2, h⟩).2 := by rw [hk]
      omega
    have hli : l ≠ i := fun e => by
      rw [e] at hl
      have h5 : (T.box i).1 = (T.box ⟨i.val + 2, h⟩).1 := by rw [hl]
      omega
    have hkl : k = l := by
      apply Fin.ext
      have h3 : k.val < i.val + 2 := hkj
      have h4 : i.val ≤ k.val := hik
      have h5 : l.val < i.val + 2 := hlj
      have h6 : i.val ≤ l.val := hil
      have h7 : k.val ≠ i.val := fun e => hki (Fin.ext e)
      have h8 : l.val ≠ i.val := fun e => hli (Fin.ext e)
      omega
    rw [hkl, hl] at hk
    have h9 := congrArg Prod.fst hk
    simp only at h9
    omega
  · have h3 : i.val + 2 ≤ i.val := T.le_of_box_le hle
    omega

/-- The contents of the cells, in the order of the entries, determine a standard tableau. -/
theorem content_injective : Function.Injective (content : Std m → Fin m → ℤ) := by
  intro T T' hc
  have key : ∀ (n : ℕ) (j : Fin m), j.val = n → T.box j = T'.box j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hn
      have hcj : T.content j = T'.content j := congrFun hc j
      -- two tableaux with the same earlier cells and the same content at `j`
      have aux : ∀ S S' : Std m, (∀ i : Fin m, i < j → S.box i = S'.box i) →
          S.content j = S'.content j → S.box j ≤ S'.box j → S.box j = S'.box j := by
        intro S S' hpre hcont hle
        by_contra hne
        have hc' : ((S.box j).2 : ℤ) - ((S.box j).1 : ℤ) =
            ((S'.box j).2 : ℤ) - ((S'.box j).1 : ℤ) := hcont
        have h1 : (S.box j).1 ≤ (S'.box j).1 := hle.1
        have hlt : (S.box j).1 < (S'.box j).1 := by
          by_contra hcon
          exact hne (Prod.ext (by omega) (by omega))
        obtain ⟨i, hij, hi⟩ := S'.isStdSeq.2.1 j (by omega)
        have hle' : S.box j ≤ S.box i := by
          rw [hpre i hij, hi]
          exact ⟨by simp only; omega, hle.2⟩
        exact absurd hij (not_lt.2 (S.le_of_box_le hle'))
      rcases le_or_le_of_abs_content_sub_le_one (x := T.box j) (y := T'.box j) (by
        have hc' : ((T.box j).2 : ℤ) - ((T.box j).1 : ℤ) =
            ((T'.box j).2 : ℤ) - ((T'.box j).1 : ℤ) := hcj
        rw [hc']; simp) with hle | hle
      · exact aux T T' (fun i hi => ih i.val (hn ▸ hi) i rfl) hcj hle
      · exact (aux T' T (fun i hi => (ih i.val (hn ▸ hi) i rfl).symm) hcj.symm hle).symm
  exact Std.ext fun j => key _ j rfl

/-- The transposition of two consecutive positions preserves the order of two positions,
unless they are the two positions themselves. -/
private theorem swap_lt_swap {i j : Fin m} (hj : j.val = i.val + 1) {k a : Fin m}
    (hka : k < a) (hne : ¬(k = i ∧ a = j)) : Equiv.swap i j k < Equiv.swap i j a := by
  have hka' : k.val < a.val := hka
  have hne' : ¬(k.val = i.val ∧ a.val = j.val) := fun e => hne ⟨Fin.ext e.1, Fin.ext e.2⟩
  rw [Fin.lt_def]
  simp only [Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> simp_all <;> omega

/-- Exchanging the entries `i + 1` and `i + 2` of a standard tableau gives a standard tableau
if and only if their contents differ by at least `2`. -/
theorem isStdSeq_comp_swap_iff (T : Std m) (i : Fin m) (h : i.val + 1 < m) :
    IsStdSeq (T.box ∘ Equiv.swap i ⟨i.val + 1, h⟩) ↔
      2 ≤ |T.content ⟨i.val + 1, h⟩ - T.content i| := by
  constructor
  · intro hstd
    by_contra hcon
    have hd : |T.content ⟨i.val + 1, h⟩ - T.content i| ≤ 1 := by
      have := not_le.1 hcon
      omega
    rcases le_or_le_of_abs_content_sub_le_one (x := T.box i) (y := T.box ⟨i.val + 1, h⟩) hd
      with hle | hle
    · -- in the exchanged sequence the smaller cell comes later
      have hle' : (T.box ∘ Equiv.swap i ⟨i.val + 1, h⟩) ⟨i.val + 1, h⟩ ≤
          (T.box ∘ Equiv.swap i ⟨i.val + 1, h⟩) i := by
        simpa using hle
      have h3 : i.val + 1 ≤ i.val := hstd.le_of_le hle'
      omega
    · have h3 : i.val + 1 ≤ i.val := T.le_of_box_le hle
      omega
  · intro hd
    refine ⟨T.isStdSeq.1.comp (Equiv.injective _), fun a h0 => ?_, fun a h0 => ?_⟩
    · obtain ⟨k, hk, hkb⟩ := T.isStdSeq.2.1 (Equiv.swap i ⟨i.val + 1, h⟩ a) h0
      refine ⟨Equiv.swap i ⟨i.val + 1, h⟩ k, ?_, by simpa using hkb⟩
      have hlt := swap_lt_swap (i := i) (j := ⟨i.val + 1, h⟩) rfl hk (fun e => ?_)
      · simpa using hlt
      · -- the cells would be adjacent, one above the other
        rw [e.1, e.2] at hkb
        have hc : T.content ⟨i.val + 1, h⟩ - T.content i = -1 := by
          have h0' : 0 < (T.box ⟨i.val + 1, h⟩).1 := by rw [← e.2]; exact h0
          simp only [content, hkb]
          omega
        rw [hc, abs_neg, abs_one] at hd
        omega
    · obtain ⟨k, hk, hkb⟩ := T.isStdSeq.2.2 (Equiv.swap i ⟨i.val + 1, h⟩ a) h0
      refine ⟨Equiv.swap i ⟨i.val + 1, h⟩ k, ?_, by simpa using hkb⟩
      have hlt := swap_lt_swap (i := i) (j := ⟨i.val + 1, h⟩) rfl hk (fun e => ?_)
      · simpa using hlt
      · -- the cells would be adjacent, side by side
        rw [e.1, e.2] at hkb
        have hc : T.content ⟨i.val + 1, h⟩ - T.content i = 1 := by
          have h0' : 0 < (T.box ⟨i.val + 1, h⟩).2 := by rw [← e.2]; exact h0
          simp only [content, hkb]
          omega
        rw [hc, abs_one] at hd
        omega

/-- The standard tableau obtained by exchanging the entries `i + 1` and `i + 2`, whose contents
differ by at least `2`. -/
def swap (T : Std m) (i : Fin m) (h : i.val + 1 < m)
    (hd : 2 ≤ |T.content ⟨i.val + 1, h⟩ - T.content i|) : Std m where
  box := T.box ∘ Equiv.swap i ⟨i.val + 1, h⟩
  isStdSeq := (T.isStdSeq_comp_swap_iff i h).2 hd

@[simp]
theorem swap_box (T : Std m) (i : Fin m) (h : i.val + 1 < m)
    (hd : 2 ≤ |T.content ⟨i.val + 1, h⟩ - T.content i|) (a : Fin m) :
    (T.swap i h hd).box a = T.box (Equiv.swap i ⟨i.val + 1, h⟩ a) := rfl

@[simp]
theorem swap_content (T : Std m) (i : Fin m) (h : i.val + 1 < m)
    (hd : 2 ≤ |T.content ⟨i.val + 1, h⟩ - T.content i|) (a : Fin m) :
    (T.swap i h hd).content a = T.content (Equiv.swap i ⟨i.val + 1, h⟩ a) := rfl

/-- Exchanging the same two entries twice gives the tableau back. -/
theorem swap_swap (T : Std m) (i : Fin m) (h : i.val + 1 < m)
    (hd : 2 ≤ |T.content ⟨i.val + 1, h⟩ - T.content i|)
    (hd' : 2 ≤ |(T.swap i h hd).content ⟨i.val + 1, h⟩ - (T.swap i h hd).content i|) :
    (T.swap i h hd).swap i h hd' = T :=
  Std.ext fun j => by simp

/-- Exchanging two entries does not change the shape. -/
theorem shape_swap (T : Std m) (i : Fin m) (h : i.val + 1 < m)
    (hd : 2 ≤ |T.content ⟨i.val + 1, h⟩ - T.content i|) : (T.swap i h hd).shape = T.shape := by
  refine YoungDiagram.ext (Finset.ext fun x => ?_)
  rw [mem_cells, mem_cells, mem_shape, mem_shape]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨_, hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨Equiv.swap i ⟨i.val + 1, h⟩ j, by simpa using hj⟩

/-- An entry whose content differs by at least `2` from the contents of all the entries at the
positions from `k` on before it can be moved to the position `k` by exchanges at positions
from `k` on; the earlier entries and the shape do not change. -/
theorem exists_reflTransGen_swap_box_eq (T : Std m) (k : ℕ) (p : Fin m) (hkp : k ≤ p.val)
    (hd : ∀ i : Fin m, k ≤ i.val → i < p → 2 ≤ |T.content p - T.content i|) :
    ∃ T' : Std m,
      Relation.ReflTransGen (fun A B => ∃ i h hd, k ≤ i.val ∧ B = A.swap i h hd) T T' ∧
      T'.box ⟨k, lt_of_le_of_lt hkp p.isLt⟩ = T.box p ∧
      (∀ j : Fin m, j.val < k → T'.box j = T.box j) ∧ T'.shape = T.shape := by
  induction hn : p.val - k generalizing T p with
  | zero =>
    have hpk : (⟨k, lt_of_le_of_lt hkp p.isLt⟩ : Fin m) = p := Fin.ext (by simp only; omega)
    exact ⟨T, Relation.ReflTransGen.refl, by rw [hpk], fun _ _ => rfl, rfl⟩
  | succ n ih =>
    -- exchange the entry at `p` with the one before it, at the position `q`, and go on
    obtain ⟨q, hqv⟩ : ∃ q : Fin m, q.val = p.val - 1 :=
      ⟨⟨p.val - 1, by have := p.isLt; omega⟩, rfl⟩
    have hq : q.val + 1 < m := by have := p.isLt; omega
    have hqp : (⟨q.val + 1, hq⟩ : Fin m) = p := Fin.ext (by simp only; omega)
    have hdq : 2 ≤ |T.content ⟨q.val + 1, hq⟩ - T.content q| := by
      rw [hqp]
      exact hd q (by omega) (by rw [Fin.lt_def]; omega)
    have hd' : ∀ i : Fin m, k ≤ i.val → i < q →
        2 ≤ |(T.swap q hq hdq).content q - (T.swap q hq hdq).content i| := by
      intro i hki hiq
      have hiq' : i.val < q.val := hiq
      rw [swap_content, swap_content, Equiv.swap_apply_left, hqp, Equiv.swap_apply_of_ne_of_ne]
      · exact hd i hki (by rw [Fin.lt_def]; omega)
      · exact fun e => by rw [e] at hiq'; omega
      · exact fun e => by rw [e] at hiq'; omega
    obtain ⟨T', hR, hbox, hpre, hshape⟩ := ih (T.swap q hq hdq) q (by omega) hd' (by omega)
    refine ⟨T', Relation.ReflTransGen.head ⟨q, hq, hdq, by omega, rfl⟩ hR, ?_, fun j hj => ?_,
      hshape.trans (T.shape_swap q hq hdq)⟩
    · rw [hbox, swap_box, Equiv.swap_apply_left, hqp]
    · rw [hpre j hj, swap_box, Equiv.swap_apply_of_ne_of_ne]
      · exact fun e => by rw [e] at hj; omega
      · exact fun e => by rw [e] at hj; simp only at hj; omega

/-- Two standard tableaux of the same shape that agree on their first `k` entries are joined by
a chain of exchanges of consecutive entries at positions from `k` on. -/
theorem connected (T T' : Std m) (k : ℕ) (hs : T.shape = T'.shape)
    (hk : ∀ j : Fin m, j.val < k → T.box j = T'.box j) :
    Relation.ReflTransGen (fun A B => ∃ i h hd, k ≤ i.val ∧ B = A.swap i h hd) T T' := by
  induction hn : m - k generalizing k T with
  | zero =>
    have hTT' : T = T' := Std.ext fun j => hk j (by have := j.isLt; omega)
    rw [hTT']
  | succ n ih =>
    have hkm : k < m := by omega
    -- the cell of `T'` at the position `k` is a cell of `T`, at a position `p` from `k` on
    obtain ⟨p, hp⟩ : ∃ p, T.box p = T'.box ⟨k, hkm⟩ :=
      mem_shape.1 (hs ▸ mem_shape.2 ⟨_, rfl⟩)
    have hkp : k ≤ p.val := by
      by_contra hcon
      have h1 := congrArg Fin.val (T'.isStdSeq.1 ((hk p (by omega)).symm.trans hp))
      simp only at h1
      omega
    -- a cell between the positions `k` and `p` is not comparable with the cell at `p`
    have hd : ∀ i : Fin m, k ≤ i.val → i < p → 2 ≤ |T.content p - T.content i| := by
      intro i hki hip
      by_contra hcon
      have hd : |T.content p - T.content i| ≤ 1 := by
        have := not_le.1 hcon
        omega
      rcases le_or_le_of_abs_content_sub_le_one (x := T.box i) (y := T.box p) hd with hle | hle
      · have hne : T.box i ≠ T'.box ⟨k, hkm⟩ := fun e => hip.ne (T.isStdSeq.1 (e.trans hp.symm))
        obtain ⟨j, hjk, hj⟩ := T'.isStdSeq.exists_lt_of_lt (lt_of_le_of_ne (hp ▸ hle) hne)
        have hjk' : j.val < k := hjk
        have h1 := congrArg Fin.val (T.isStdSeq.1 ((hk j hjk').trans hj))
        omega
      · exact absurd hip (not_lt.2 (T.le_of_box_le hle))
    obtain ⟨T'', hR, hbox, hpre, hshape⟩ := T.exists_reflTransGen_swap_box_eq k p hkp hd
    refine hR.trans (Relation.ReflTransGen.mono ?_ _ _
      (ih T'' (k + 1) (hshape.trans hs) (fun j hj => ?_) (by omega)))
    · rintro A B ⟨i, h, hd, hki, rfl⟩
      exact ⟨i, h, hd, by omega, rfl⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · exact (hpre j hj).trans (hk j hj)
      · have hjk : j = ⟨k, hkm⟩ := Fin.ext hj
        rw [hjk, hbox, hp]

/-- Two standard tableaux with the same truncation whose last cells have the same content are
equal. -/
theorem ext_trunc_content {U V : Std (m + 1)} (h : U.trunc = V.trunc)
    (hc : U.content (Fin.last m) = V.content (Fin.last m)) : U = V := by
  apply content_injective
  funext j
  refine Fin.lastCases hc (fun i => ?_) j
  rw [← trunc_content, ← trunc_content, h]

end Std

end YoungDiagram
