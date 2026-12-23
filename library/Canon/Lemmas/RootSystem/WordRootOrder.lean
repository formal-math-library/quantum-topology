/-
The order of the roots of a reduced word: distinctness, convexity, the positive roots; the
longest element.
-/
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# The order of the roots of a reduced word

For a reduced word `w = [i_1, …, i_t]` of a Cartan datum, with roots
`γ_r = s_{i_1} ⋯ s_{i_{r-1}} (α_{i_r})`:

* `CartanDatum.IsReducedWord.wordProd_reverse_take_wordRoot_nonneg`,
  `CartanDatum.IsReducedWord.wordProd_reverse_take_wordRoot_nonpos`: the inverse of the initial
  segment of length `k` sends `γ_m` to a combination of simple roots with coefficients `≤ 0`
  when `m` lies in the segment, and with coefficients `≥ 0` otherwise;
* `CartanDatum.IsReducedWord.wordRoot_injective`: the roots of a reduced word are pairwise
  distinct;
* `CartanDatum.IsReducedWord.lt_and_lt_of_wordRoot_add_eq`: convexity of their order: if
  `γ_r + γ_s = γ_m` with `r < s`, then `r < m < s`;
* `CartanDatum.IsLongestWord.exists_wordRoot_eq`, `CartanDatum.IsLongestWord.range_wordRoot`:
  the roots of a longest reduced word are exactly the positive roots, that is, the images of
  simple roots under words that have coefficients `≥ 0`;
* `CartanDatum.IsLongestWord.exists_wordRoot_eq_single_of_last`: the last root of a longest
  reduced word is a simple root;
* `CartanDatum.IsLongestWord.wordProd_eq`, `CartanDatum.IsLongestWord.wordProd_wordProd`: all
  longest reduced words spell the same element, the longest element, and it is an involution.
-/

namespace QuantumGroup
namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The root of a word at the position that follows an initial segment `a`. -/
theorem wordRoot_eq_wordProd_of_eq {w a b : List I} {i : I} (hw : w = a ++ i :: b)
    (r : Fin w.length) (hr : (r : ℕ) = a.length) :
    C.wordRoot w r = C.wordProd a (Finsupp.single i 1) := by
  subst hw
  obtain ⟨r, hr'⟩ := r
  simp only at hr
  subst hr
  simp [wordRoot]

/-- In a reduced word, the letters before a letter `i` send the simple root `α_i` to a
combination of simple roots with coefficients `≥ 0`. -/
theorem IsReducedWord.wordProd_single_nonneg_of_append {a : List I} {i : I} {b : List I}
    (h : C.IsReducedWord (a ++ i :: b)) : 0 ≤ C.wordProd a (Finsupp.single i 1) := by
  have h1 := IsReducedWord.wordRoot_nonneg C h ⟨a.length, by simp⟩
  rwa [C.wordRoot_eq_wordProd_of_eq rfl _ rfl] at h1

/-- The inverse of an initial segment of a reduced word sends the roots of the later letters to
combinations of simple roots with coefficients `≥ 0`. -/
theorem IsReducedWord.wordProd_reverse_take_wordRoot_nonneg {w : List I}
    (hw : C.IsReducedWord w) (m : Fin w.length) {k : ℕ} (hk : k ≤ m) :
    0 ≤ C.wordProd (w.take k).reverse (C.wordRoot w m) := by
  have h1 : w.take m = w.take k ++ (w.take m).drop k := by
    conv_lhs => rw [← List.take_append_drop k (w.take m)]
    rw [List.take_take, min_eq_left hk]
  have h2 : w = w.take k ++ ((w.take m).drop k ++ w.get m :: w.drop (m + 1)) := by
    conv_lhs => rw [eq_take_append_get_append_drop w m, h1]
    simp
  have h3 : C.wordRoot w m = C.wordProd (w.take k)
      (C.wordProd ((w.take m).drop k) (Finsupp.single (w.get m) 1)) := by
    conv_lhs => rw [wordRoot, h1, wordProd_append, AddMonoidHom.comp_apply]
  rw [h3, C.wordProd_reverse_apply]
  rw [h2] at hw
  exact IsReducedWord.wordProd_single_nonneg_of_append C (IsReducedWord.of_append_right C hw)

/-- The inverse of an initial segment of a reduced word sends the roots of the letters of the
segment to combinations of simple roots with coefficients `≤ 0`. -/
theorem IsReducedWord.wordProd_reverse_take_wordRoot_nonpos {w : List I}
    (hw : C.IsReducedWord w) (m : Fin w.length) {k : ℕ} (hk : (m : ℕ) < k) :
    C.wordProd (w.take k).reverse (C.wordRoot w m) ≤ 0 := by
  have h1 : w.take k = w.take m ++ w.get m :: (w.drop (m + 1)).take (k - (m + 1)) := by
    conv_lhs => rw [eq_take_append_get_append_drop w m]
    have hm := m.2
    rw [List.take_append, List.take_of_length_le (by simp; omega)]
    rw [List.length_append, List.length_take, List.length_singleton, min_eq_left hm.le,
      List.append_assoc, List.singleton_append]
  have h2 : C.IsReducedWord (w.get m :: (w.drop (m + 1)).take (k - (m + 1))) := by
    have h3 : w = w.take m ++ ((w.get m :: (w.drop (m + 1)).take (k - (m + 1))) ++
        (w.drop (m + 1)).drop (k - (m + 1))) := by
      conv_lhs => rw [eq_take_append_get_append_drop w m]
      simp
    rw [h3] at hw
    exact IsReducedWord.of_append_left C (IsReducedWord.of_append_right C hw)
  have h4 := IsReducedWord.reverse C h2
  rw [List.reverse_cons] at h4
  have h5 := IsReducedWord.wordProd_single_nonneg_of_append C h4
  rw [h1, List.reverse_append, List.reverse_cons, wordProd_append, wordProd_append_singleton,
    wordRoot, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, C.wordProd_reverse_apply,
    rootLatticeReflection_single_self, Finsupp.single_neg, map_neg]
  exact neg_nonpos.mpr h5

/-- In a reduced word the root of a letter differs from the roots of the later letters. -/
theorem IsReducedWord.wordRoot_ne_of_lt {w : List I} (hw : C.IsReducedWord w)
    {r s : Fin w.length} (hrs : r < s) : C.wordRoot w r ≠ C.wordRoot w s := by
  intro h
  have h1 := IsReducedWord.wordProd_reverse_take_wordRoot_nonpos C hw r (k := r + 1)
    (Nat.lt_succ_self _)
  have h2 := IsReducedWord.wordProd_reverse_take_wordRoot_nonneg C hw s (k := r + 1) hrs
  rw [h] at h1
  exact C.wordRoot_ne_zero w s
    (C.wordProd_injective _ ((le_antisymm h1 h2).trans (map_zero _).symm))

/-- The roots of a reduced word are pairwise distinct. -/
theorem IsReducedWord.wordRoot_injective {w : List I} (hw : C.IsReducedWord w) :
    Function.Injective (C.wordRoot w) := by
  intro r s h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact IsReducedWord.wordRoot_ne_of_lt C hw hlt h
  · exact IsReducedWord.wordRoot_ne_of_lt C hw hlt h.symm

/-- **Convexity** of the order of the roots of a reduced word: if the sum of the roots at the
positions `r < s` is the root at the position `m`, then `m` lies strictly between `r` and
`s`. -/
theorem IsReducedWord.lt_and_lt_of_wordRoot_add_eq {w : List I} (hw : C.IsReducedWord w)
    {r s m : Fin w.length} (hrs : r < s) (h : C.wordRoot w r + C.wordRoot w s = C.wordRoot w m) :
    r < m ∧ m < s := by
  constructor
  · by_contra hm
    rcases eq_or_lt_of_le (not_lt.mp hm) with heq | hlt
    · subst heq
      exact C.wordRoot_ne_zero w s (by simpa using h)
    · have h1 := IsReducedWord.wordProd_reverse_take_wordRoot_nonneg C hw r (k := r) le_rfl
      have h2 := IsReducedWord.wordProd_reverse_take_wordRoot_nonneg C hw s (k := r) hrs.le
      have h3 := IsReducedWord.wordProd_reverse_take_wordRoot_nonpos C hw m (k := r) hlt
      rw [← h, map_add] at h3
      exact C.wordRoot_ne_zero w r (C.wordProd_injective _
        ((le_antisymm ((le_add_of_nonneg_right h2).trans h3) h1).trans (map_zero _).symm))
  · by_contra hm
    rcases eq_or_lt_of_le (not_lt.mp hm) with heq | hlt
    · subst heq
      exact C.wordRoot_ne_zero w r (by simpa using h)
    · have h1 := IsReducedWord.wordProd_reverse_take_wordRoot_nonpos C hw r (k := s + 1)
        (Nat.lt_succ_of_lt hrs)
      have h2 := IsReducedWord.wordProd_reverse_take_wordRoot_nonpos C hw s (k := s + 1)
        (Nat.lt_succ_self _)
      have h3 := IsReducedWord.wordProd_reverse_take_wordRoot_nonneg C hw m (k := s + 1) hlt
      rw [← h, map_add] at h3
      exact C.wordRoot_ne_zero w s (C.wordProd_injective _
        ((le_antisymm h2 (h3.trans (add_le_of_nonpos_left h1))).trans (map_zero _).symm))

/-- Every positive root, that is, every image of a simple root under a word that is a
combination of simple roots with coefficients `≥ 0`, is a root of a longest reduced word. -/
theorem IsLongestWord.exists_wordRoot_eq {w : List I} (hw : C.IsLongestWord w) (x : List I)
    (i : I) (hpos : 0 ≤ C.wordProd x (Finsupp.single i 1)) :
    ∃ r : Fin w.length, C.wordRoot w r = C.wordProd x (Finsupp.single i 1) := by
  have hroot : ∀ y : List I, C.wordProd y (C.wordProd x (Finsupp.single i 1)) =
      C.wordProd (y ++ x) (Finsupp.single i 1) := fun y => by
    rw [wordProd_append]
    rfl
  have h0 : ¬ C.wordProd (w.take 0).reverse (C.wordProd x (Finsupp.single i 1)) ≤ 0 := by
    intro h
    simp only [List.take_zero, List.reverse_nil, wordProd_nil, AddMonoidHom.id_apply] at h
    exact C.wordProd_single_ne_zero x i (le_antisymm h hpos)
  have ht : C.wordProd (w.take w.length).reverse (C.wordProd x (Finsupp.single i 1)) ≤ 0 := by
    rw [List.take_length]
    exact IsLongestWord.wordProd_nonpos C (IsLongestWord.reverse C hw) hpos
  obtain ⟨k, hk, hk1, hk2⟩ := exists_lt_not_and_succ
    (P := fun k => C.wordProd (w.take k).reverse (C.wordProd x (Finsupp.single i 1)) ≤ 0) h0 ht
  have hpos' : 0 ≤ C.wordProd ((w.take k).reverse ++ x) (Finsupp.single i 1) :=
    (C.wordProd_single_nonneg_or_nonpos _ i).resolve_right (by rwa [← hroot])
  have htake : (w.take (k + 1)).reverse = w[k] :: (w.take k).reverse := by
    rw [← List.take_append_getElem hk, List.reverse_append]
    rfl
  have hneg : C.rootLatticeReflection w[k]
      (C.wordProd ((w.take k).reverse ++ x) (Finsupp.single i 1)) ≤ 0 := by
    have h1 : C.wordProd (w.take (k + 1)).reverse (C.wordProd x (Finsupp.single i 1)) ≤ 0 := hk2
    rw [htake, wordProd_cons, AddMonoidHom.comp_apply, hroot] at h1
    exact h1
  have h2 := C.wordProd_single_eq_single_of_nonneg_of_nonpos _ i w[k] hpos' hneg
  refine ⟨⟨k, hk⟩, ?_⟩
  have h3 := C.wordProd_apply_reverse (w.take k) (C.wordProd x (Finsupp.single i 1))
  rw [hroot, h2] at h3
  exact h3

/-- The roots of a longest reduced word are exactly the positive roots: the images of simple
roots under words that are combinations of simple roots with coefficients `≥ 0`. -/
theorem IsLongestWord.range_wordRoot {w : List I} (hw : C.IsLongestWord w) :
    Set.range (C.wordRoot w) =
      {β | 0 ≤ β ∧ ∃ (x : List I) (i : I), C.wordProd x (Finsupp.single i 1) = β} := by
  ext β
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨IsReducedWord.wordRoot_nonneg C hw.1 r, w.take r, w.get r, rfl⟩
  · rintro ⟨hpos, x, i, rfl⟩
    exact IsLongestWord.exists_wordRoot_eq C hw x i hpos

/-- The last root of a longest reduced word is a simple root. -/
theorem IsLongestWord.exists_wordRoot_eq_single_of_last {w : List I} (hw : C.IsLongestWord w)
    (r : Fin w.length) (hr : (r : ℕ) + 1 = w.length) :
    ∃ j : I, C.wordRoot w r = Finsupp.single j 1 := by
  classical
  obtain ⟨a, i, hwa, hroot⟩ : ∃ (a : List I) (i : I), w = a ++ [i] ∧
      C.wordRoot w r = C.wordProd a (Finsupp.single i 1) := by
    refine ⟨w.take r, w.get r, ?_, rfl⟩
    conv_lhs => rw [eq_take_append_get_append_drop w r]
    rw [List.drop_of_length_le (by omega), List.append_nil]
  rw [hroot]
  clear hroot hr r
  subst hwa
  have hβ0 : 0 ≤ C.wordProd a (Finsupp.single i 1) :=
    IsReducedWord.wordProd_single_nonneg_of_append C hw.1
  have hβne := C.wordProd_single_ne_zero a i
  have hrev := IsLongestWord.reverse C hw
  have h2 : C.wordProd (a ++ [i]).reverse (C.wordProd a (Finsupp.single i 1)) =
      -Finsupp.single i 1 := by
    have h3 := C.wordProd_reverse_apply (a ++ [i]) (Finsupp.single i 1)
    rw [wordProd_append_singleton, AddMonoidHom.comp_apply, rootLatticeReflection_single_self,
      Finsupp.single_neg, map_neg, map_neg] at h3
    exact neg_eq_iff_eq_neg.mp h3
  obtain ⟨j, hj⟩ : ∃ j, 0 < C.wordProd a (Finsupp.single i 1) j := by
    by_contra hcon
    push Not at hcon
    exact hβne (le_antisymm (Finsupp.le_def.mpr fun k => by simpa using hcon k) hβ0)
  refine ⟨j, ?_⟩
  have hδ : 0 ≤ C.wordProd a (Finsupp.single i 1) - Finsupp.single j 1 := by
    refine Finsupp.le_def.mpr fun k => ?_
    have hk := Finsupp.le_def.mp hβ0 k
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs with hjk
    · rw [← hjk]
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    · simpa using hk
  have hc1 := IsLongestWord.wordProd_single_nonpos C hrev j
  have hc1ne := C.wordProd_single_ne_zero (a ++ [i]).reverse j
  have hc2 := IsLongestWord.wordProd_nonpos C hrev hδ
  have hsum : C.wordProd (a ++ [i]).reverse (Finsupp.single j 1) +
      C.wordProd (a ++ [i]).reverse
        (C.wordProd a (Finsupp.single i 1) - Finsupp.single j 1) = -Finsupp.single i 1 := by
    rw [← map_add, add_sub_cancel, h2]
  have hoff : ∀ k, k ≠ i → C.wordProd (a ++ [i]).reverse (Finsupp.single j 1) k = 0 ∧
      C.wordProd (a ++ [i]).reverse
        (C.wordProd a (Finsupp.single i 1) - Finsupp.single j 1) k = 0 := by
    intro k hk
    have h4 := DFunLike.congr_fun hsum k
    have h5 := Finsupp.le_def.mp hc1 k
    have h6 := Finsupp.le_def.mp hc2 k
    rw [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.single_apply, if_neg (Ne.symm hk)] at h4
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h5 h6
    constructor <;> omega
  have hzero : C.wordProd (a ++ [i]).reverse
      (C.wordProd a (Finsupp.single i 1) - Finsupp.single j 1) = 0 := by
    ext k
    by_cases hk : k = i
    · rw [hk]
      have h4 := DFunLike.congr_fun hsum i
      have h5 := Finsupp.le_def.mp hc1 i
      have h6 := Finsupp.le_def.mp hc2 i
      have h7 : C.wordProd (a ++ [i]).reverse (Finsupp.single j 1) i ≠ 0 := by
        intro h8
        apply hc1ne
        ext l
        by_cases hl : l = i
        · rw [hl]
          simpa using h8
        · simpa using (hoff l hl).1
      rw [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.single_eq_same] at h4
      simp only [Finsupp.coe_zero, Pi.zero_apply] at h5 h6 ⊢
      omega
    · simpa using (hoff k hk).2
  exact sub_eq_zero.mp (C.wordProd_injective _ (hzero.trans (map_zero _).symm))

/-! ### The longest element -/

/-- A word that sends every simple root to a combination of simple roots with coefficients
`≥ 0` spells the identity. -/
theorem wordProd_eq_id_of_forall_nonneg (x : List I)
    (h : ∀ j, 0 ≤ C.wordProd x (Finsupp.single j 1)) : C.wordProd x = AddMonoidHom.id _ := by
  obtain ⟨y, hy, hprod, -⟩ := C.exists_isReducedWord x
  rw [← hprod]
  rcases List.eq_nil_or_concat' y with rfl | ⟨y', l, rfl⟩
  · rfl
  · exfalso
    have h1 : 0 ≤ C.wordProd y' (Finsupp.single l 1) :=
      IsReducedWord.wordProd_single_nonneg_of_append C hy
    have h2 := h l
    rw [← hprod, wordProd_append_singleton, AddMonoidHom.comp_apply,
      rootLatticeReflection_single_self, Finsupp.single_neg, map_neg] at h2
    exact C.wordProd_single_ne_zero y' l (le_antisymm (neg_nonneg.mp h2) h1)

/-- All longest reduced words spell the same element, the longest element of the Weyl group. -/
theorem IsLongestWord.wordProd_eq {w w' : List I} (hw : C.IsLongestWord w)
    (hw' : C.IsLongestWord w') : C.wordProd w = C.wordProd w' := by
  have h1 : C.wordProd (w'.reverse ++ w) = AddMonoidHom.id _ := by
    refine C.wordProd_eq_id_of_forall_nonneg _ fun j => ?_
    have h2 := IsLongestWord.wordProd_nonpos C (IsLongestWord.reverse C hw')
      (neg_nonneg.mpr (IsLongestWord.wordProd_single_nonpos C hw j))
    rw [map_neg] at h2
    rw [wordProd_append, AddMonoidHom.comp_apply]
    exact neg_nonpos.mp h2
  refine AddMonoidHom.ext fun μ => ?_
  have h3 := DFunLike.congr_fun h1 μ
  rw [wordProd_append, AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at h3
  rw [← C.wordProd_apply_reverse w' (C.wordProd w μ), h3]

/-- The longest element of the Weyl group is an involution. -/
theorem IsLongestWord.wordProd_wordProd {w : List I} (hw : C.IsLongestWord w) (μ : I →₀ ℤ) :
    C.wordProd w (C.wordProd w μ) = μ := by
  have h1 := C.wordProd_reverse_apply w μ
  rwa [← IsLongestWord.wordProd_eq C hw (IsLongestWord.reverse C hw)] at h1

end CartanDatum
end QuantumGroup
