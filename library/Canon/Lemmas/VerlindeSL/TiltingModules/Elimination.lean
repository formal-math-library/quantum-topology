/-
Moving the letters of words in pairs of indices from one column to another.
-/
import Mathlib.Data.List.Count
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Tactic.Module

/-!
# Elimination of letters

Let `t` be a matrix over an algebra and write `∏ w` for the product of its entries along a word `w`
in pairs of indices.  Suppose that the elements `S r w` arise from `∏ w` by moving `r` letters of
column `c` to column `c'`, up to units, as in `IsColumnShift`.  Then, modulo the products along
words that contain the letter `(a, c)`, the element `S r w` is zero if `w` contains this letter
more than `r` times, and a multiple of `∏ w'` if `w` contains it `r` times, where `w'` arises from
`w` by replacing each `(a, c)` by `(a, c')`.

## Main results

* `Bialgebra.IsColumnShift.mem_offSpan`, `Bialgebra.IsColumnShift.mem_offSpan_of_lt_count`,
  `Bialgebra.IsColumnShift.exists_sub_mem_offSpan`.
-/

namespace Bialgebra

variable {k B ι : Type*} [CommRing k] [Ring B] [Algebra k B] {t : ι × ι → B}

variable (k t) in
/-- The span of the products along the words with a letter outside a set. -/
def offSpan (A : Set (ι × ι)) : Submodule k B :=
  Submodule.span k {f | ∃ w : List (ι × ι), (∃ p ∈ w, p ∉ A) ∧ (w.map t).prod = f}

variable (k t) in
/-- The elements `S r w` arise from the products along words by moving `r` letters of the column `c`
to the column `c'`, up to units. -/
structure IsColumnShift (c c' : ι) (S : ℕ → List (ι × ι) → B) : Prop where
  zero : ∀ w, S 0 w = (w.map t).prod
  nil : ∀ r, S (r + 1) [] = 0
  cons_of_ne : ∀ r a b w, b ≠ c →
    ∃ u : kˣ, S (r + 1) ((a, b) :: w) = (u : k) • (t (a, b) * S (r + 1) w)
  cons : ∀ r a w, ∃ u v : kˣ, S (r + 1) ((a, c) :: w) =
    (u : k) • (t (a, c) * S (r + 1) w) + (v : k) • (t (a, c') * S r w)

/-- Multiplication by an entry keeps the span. -/
theorem mul_mem_offSpan {A : Set (ι × ι)} (p : ι × ι) {f : B} (hf : f ∈ offSpan k t A) :
    t p * f ∈ offSpan k t A := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w, ⟨x, hx, hA⟩, rfl⟩ := hf
    exact Submodule.subset_span ⟨p :: w, ⟨x, List.mem_cons_of_mem _ hx, hA⟩, by simp⟩
  | zero => simp
  | add f g _ _ hf hg => rw [mul_add]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hf

/-- Multiplication by an entry outside the set sends combinations of products into the span. -/
theorem mul_mem_offSpan_of_notMem {A : Set (ι × ι)} {p : ι × ι} (hp : p ∉ A) {f : B}
    (hf : f ∈ Algebra.adjoin k (Set.range t)) : t p * f ∈ offSpan k t A := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hf
    obtain ⟨w, rfl⟩ := (Set.range_list_map t).ge hl
    exact Submodule.subset_span ⟨p :: w, ⟨p, List.mem_cons_self, hp⟩, by simp⟩
  | zero => simp
  | add f g _ _ hf hg => rw [mul_add]; exact Submodule.add_mem _ hf hg
  | smul c f _ hf => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hf

namespace IsColumnShift

variable {c c' : ι} {S : ℕ → List (ι × ι) → B} (h : IsColumnShift k t c c' S)
include h

/-- The shifted elements are combinations of products along words. -/
theorem mem_adjoin (r : ℕ) (w : List (ι × ι)) : S r w ∈ Algebra.adjoin k (Set.range t) := by
  have ht : ∀ p, t p ∈ Algebra.adjoin k (Set.range t) := fun p => Algebra.subset_adjoin ⟨p, rfl⟩
  induction w generalizing r with
  | nil =>
    rcases r with _ | r
    · rw [h.zero]
      exact one_mem _
    · rw [h.nil]
      exact zero_mem _
  | cons p w ih =>
    obtain ⟨a, b⟩ := p
    rcases r with _ | r
    · rw [h.zero, List.map_cons, List.prod_cons, ← h.zero]
      exact mul_mem (ht _) (ih 0)
    · by_cases hb : b = c
      · subst hb
        obtain ⟨u, v, huv⟩ := h.cons r a w
        rw [huv]
        exact add_mem (Subalgebra.smul_mem _ (mul_mem (ht _) (ih _)) _)
          (Subalgebra.smul_mem _ (mul_mem (ht _) (ih _)) _)
      · obtain ⟨u, hu⟩ := h.cons_of_ne r a b w hb
        rw [hu]
        exact Subalgebra.smul_mem _ (mul_mem (ht _) (ih _)) _

/-- If a word has a letter outside `A`, then its shifts are in the span for `A` without the letter
`(a, c)`, provided that `A` contains with each letter of the column `c'` the one of `c`. -/
theorem mem_offSpan {A : Set (ι × ι)} (hA : ∀ a, (a, c') ∈ A → (a, c) ∈ A) (a₀ : ι) (r : ℕ)
    {w : List (ι × ι)} (hw : ∃ p ∈ w, p ∉ A) : S r w ∈ offSpan k t (A \ {(a₀, c)}) := by
  induction w generalizing r with
  | nil => simp at hw
  | cons p w ih =>
    obtain ⟨a, b⟩ := p
    rcases r with _ | r
    · rw [h.zero]
      obtain ⟨p, hp, hpA⟩ := hw
      exact Submodule.subset_span ⟨_, ⟨p, hp, fun h => hpA h.1⟩, rfl⟩
    · have key : ∀ b' r, ((a, b) ∉ A → (a, b') ∉ A) → t (a, b') * S r w ∈
          offSpan k t (A \ {(a₀, c)}) := by
        intro b' r hb'
        obtain ⟨p, hp, hpA⟩ := hw
        rcases List.mem_cons.1 hp with rfl | hp
        · exact mul_mem_offSpan_of_notMem (fun h => hb' hpA h.1) (h.mem_adjoin r w)
        · exact mul_mem_offSpan _ (ih r ⟨p, hp, hpA⟩)
      by_cases hb : b = c
      · subst hb
        obtain ⟨u, v, huv⟩ := h.cons r a w
        rw [huv]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (key _ _ id))
          (Submodule.smul_mem _ _ (key _ _ (mt (hA a))))
      · obtain ⟨u, hu⟩ := h.cons_of_ne r a b w hb
        rw [hu]
        exact Submodule.smul_mem _ _ (key _ _ id)

variable [DecidableEq ι]

/-- If a word contains a letter `(a, c)` outside `A` more than `r` times, then its shift by `r`
letters is in the span for `A`. -/
theorem mem_offSpan_of_lt_count {A : Set (ι × ι)} {a₀ : ι} (hA : (a₀, c) ∉ A) {r : ℕ}
    {w : List (ι × ι)} (hw : r < w.count (a₀, c)) : S r w ∈ offSpan k t A := by
  induction w generalizing r with
  | nil => simp at hw
  | cons p w ih =>
    obtain ⟨a, b⟩ := p
    rcases r with _ | r
    · rw [h.zero]
      exact Submodule.subset_span ⟨_, ⟨_, List.count_pos_iff.1 hw, hA⟩, rfl⟩
    · by_cases hb : b = c
      · subst hb
        obtain ⟨u, v, huv⟩ := h.cons r a w
        rw [huv]
        by_cases ha : a = a₀
        · subst ha
          rw [List.count_cons_self] at hw
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (mul_mem_offSpan_of_notMem hA (h.mem_adjoin _ w)))
            (Submodule.smul_mem _ _ (mul_mem_offSpan _ (ih (by omega))))
        · rw [List.count_cons_of_ne (by simpa using ha)] at hw
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (mul_mem_offSpan _ (ih hw)))
            (Submodule.smul_mem _ _ (mul_mem_offSpan _ (ih (by omega))))
      · obtain ⟨u, hu⟩ := h.cons_of_ne r a b w hb
        rw [hu]
        rw [List.count_cons_of_ne (by simp [hb])] at hw
        exact Submodule.smul_mem _ _ (mul_mem_offSpan _ (ih hw))

/-- If a word contains a letter `(a, c)` outside `A` exactly `r` times, then its shift by `r`
letters is, up to a unit and modulo the span for `A`, the product along the word in which this
letter is replaced by `(a, c')`. -/
theorem exists_sub_mem_offSpan {A : Set (ι × ι)} {a₀ : ι} (hA : (a₀, c) ∉ A)
    (w : List (ι × ι)) : ∃ u : kˣ, S (w.count (a₀, c)) w -
      (u : k) • ((w.map fun p => if p = (a₀, c) then (a₀, c') else p).map t).prod ∈
        offSpan k t A := by
  induction w with
  | nil => exact ⟨1, by simp [h.zero]⟩
  | cons p w ih =>
    obtain ⟨a, b⟩ := p
    obtain ⟨u', hu'⟩ := ih
    by_cases hab : (a, b) = (a₀, c)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      obtain ⟨u, v, huv⟩ := h.cons (w.count (a, b)) a w
      refine ⟨v * u', ?_⟩
      rw [List.count_cons_self, huv, List.map_cons, if_pos rfl, List.map_cons, List.prod_cons]
      have h1 := mul_mem_offSpan_of_notMem hA (h.mem_adjoin (w.count (a, b) + 1) w)
      have h2 := mul_mem_offSpan (a, c') hu'
      rw [mul_sub, mul_smul_comm] at h2
      have h3 := Submodule.add_mem _ (Submodule.smul_mem _ (u : k) h1)
        (Submodule.smul_mem _ (v : k) h2)
      convert h3 using 1
      rw [Units.val_mul]
      module
    · have h2 := mul_mem_offSpan (a, b) hu'
      rw [mul_sub, mul_smul_comm] at h2
      rw [List.count_cons_of_ne hab, List.map_cons, if_neg hab, List.map_cons, List.prod_cons]
      rcases hr : w.count (a₀, c) with _ | r
      · refine ⟨u', ?_⟩
        rw [hr, h.zero] at h2
        rwa [h.zero, List.map_cons, List.prod_cons]
      · rw [hr] at h2
        by_cases hb : b = c
        · subst hb
          obtain ⟨u, v, huv⟩ := h.cons r a w
          refine ⟨u * u', ?_⟩
          have h1 := mul_mem_offSpan (a, c')
            (h.mem_offSpan_of_lt_count hA (hr.symm ▸ r.lt_succ_self : r < w.count (a₀, b)))
          convert Submodule.add_mem _ (Submodule.smul_mem _ (u : k) h2)
            (Submodule.smul_mem _ (v : k) h1) using 1
          rw [huv, Units.val_mul]
          module
        · obtain ⟨u, hu⟩ := h.cons_of_ne r a b w hb
          refine ⟨u * u', ?_⟩
          convert Submodule.smul_mem _ (u : k) h2 using 1
          rw [hu, Units.val_mul]
          module

end IsColumnShift

end Bialgebra
