/-
The middle letters of values in which no slide lowers the size.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.NielsenReduction
import Canon.Lemmas.StableMappingClass.Generation.Blocks

/-!
# Middle letters

A reduced word of odd length has a middle letter; in a word of even length it is chosen by
comparing the codes of its first half and of the first half of its inverse, compatibly with
inversion.  If two elements are a good pair, the middle letters of both survive in the product.
So in a good sequence of factors the product keeps a letter of each, and if it has no more
letters than there are factors the pieces between the middle letters cancel.

## Main results

* `StableMappingClass.Generation.GoodPair.overlap_le`
* `StableMappingClass.Generation.exists_word_of_goodPair`
-/

open FreeGroup

namespace StableMappingClass.Generation

variable {α : Type*} [DecidableEq α] {B : ℕ} (e : α × Bool → Fin B)

/-- The position of the middle letter. -/
def middle (v : FreeGroup α) : ℕ :=
  if wordCode e (v.toWord.take (norm v / 2)) < wordCode e (v⁻¹.toWord.take (norm v / 2)) then
    norm v / 2 else (norm v - 1) / 2

/-- The word before the middle letter. -/
def preMiddle (v : FreeGroup α) : List (α × Bool) := v.toWord.take (middle e v)

/-- Two factors of which neither cancels more than half of the other, a half only into a smaller
code. -/
structure GoodPair (u w : FreeGroup α) : Prop where
  /-- The product is at least as long as the first. -/
  left_le : norm u ≤ norm (u * w)
  /-- The product is at least as long as the second. -/
  right_le : norm w ≤ norm (u * w)
  /-- Where the product is as long as the first, the code does not fall. -/
  left_code : norm (u * w) = norm u →
    wordCode e (firstHalf u⁻¹) ≤ wordCode e (firstHalf (u * w)⁻¹)
  /-- Where the product is as long as the second, the code does not fall. -/
  right_code : norm (u * w) = norm w → wordCode e (firstHalf w) ≤ wordCode e (firstHalf (u * w))

variable {e}

/-- The word before the middle letter is reduced. -/
theorem isReduced_preMiddle (v : FreeGroup α) : IsReduced (preMiddle e v) :=
  isReduced_toWord.infix (List.take_prefix _ _).isInfix

/-- The mirror image of a good pair. -/
theorem GoodPair.mirror {u w : FreeGroup α} (h : GoodPair e u w) : GoodPair e w⁻¹ u⁻¹ := by
  have h' : w⁻¹ * u⁻¹ = (u * w)⁻¹ := (mul_inv_rev u w).symm
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [h', norm_inv_eq, inv_inv]
  exacts [h.right_le, h.left_le, h.right_code, h.left_code]

/-- The overlap of the mirror image. -/
theorem overlap_mirror (u w : FreeGroup α) : overlap w⁻¹ u⁻¹ = overlap u w := by
  simp only [overlap, ← mul_inv_rev, norm_inv_eq, add_comm]

omit [DecidableEq α] in
/-- The first letters of a mirror image are the mirror image of the last letters. -/
theorem take_invRev (L : List (α × Bool)) (k : ℕ) :
    (invRev L).take k = invRev (L.drop (L.length - k)) := by
  simp [invRev, List.take_reverse, List.map_drop]

/-- A word of even length whose two halves are mirror images is trivial. -/
theorem eq_one_of_take_eq {v : FreeGroup α} {k : ℕ} (hk : norm v = 2 * k)
    (h : v.toWord.take k = v⁻¹.toWord.take k) : v = 1 := by
  have hdrop : v⁻¹.toWord.take k = invRev (v.toWord.drop k) := by
    rw [toWord_inv, take_invRev, show v.toWord.length - k = k by simp only [norm] at hk; omega]
  rw [hdrop] at h
  rw [← mk_toWord (x := v), ← List.take_append_drop k v.toWord, h, ← mul_mk, ← inv_mk,
    inv_mul_cancel]

/-- The middle position is inside. -/
theorem middle_lt {v : FreeGroup α} (hv : v ≠ 1) : middle e v < norm v := by
  have : norm v ≠ 0 := norm_eq_zero.not.2 hv
  simp only [middle]
  split_ifs <;> omega

/-- The middle positions of inverse elements are mirror images. -/
theorem middle_inv (he : Function.Injective e) {v : FreeGroup α} (hv : v ≠ 1) :
    middle e v + middle e v⁻¹ + 1 = norm v := by
  have hn : norm v ≠ 0 := norm_eq_zero.not.2 hv
  simp only [middle, norm_inv_eq, inv_inv]
  rcases Nat.even_or_odd' (norm v) with ⟨k, hk | hk⟩
  · have hlen : ∀ u : FreeGroup α, norm u = norm v →
        (u.toWord.take (norm v / 2)).length = norm v / 2 := fun u hu => by
      rw [List.length_take]
      simp only [norm] at hu hn ⊢
      omega
    have hne : wordCode e (v.toWord.take (norm v / 2)) ≠
        wordCode e (v⁻¹.toWord.take (norm v / 2)) := fun h => by
      have := eq_of_wordCode_eq he ((hlen v rfl).trans (hlen v⁻¹ norm_inv_eq).symm) h
      rw [show norm v / 2 = k by omega] at this
      exact hv (eq_one_of_take_eq hk this)
    split_ifs <;> omega
  · split_ifs <;> omega

/-- A word is its part before the middle, the middle letter and the mirror image of that part of
the inverse. -/
theorem exists_middle (he : Function.Injective e) {v : FreeGroup α} (hv : v ≠ 1) :
    ∃ c, v.toWord = preMiddle e v ++ c :: invRev (preMiddle e v⁻¹) := by
  have hm := middle_inv he hv
  have hlt := middle_lt (e := e) hv
  have hlen : v.toWord.length = norm v := rfl
  refine ⟨v.toWord[middle e v]'(hlen ▸ hlt), ?_⟩
  have h : invRev (preMiddle e v⁻¹) = v.toWord.drop (middle e v + 1) := by
    rw [preMiddle, toWord_inv]
    simp only [invRev, List.map_reverse, List.take_reverse,
      List.reverse_reverse]
    simp only [List.length_map, hlen, List.map_drop]
    rw [show norm v - middle e v⁻¹ = middle e v + 1 by omega]
    simp [Function.comp_def]
  rw [h, preMiddle, List.getElem_cons_drop, List.take_append_drop]

/-- In a good pair the cancellation stops before the middle letter of the second factor. -/
theorem GoodPair.overlap_le (he : Function.Injective e) {u w : FreeGroup α} (h : GoodPair e u w)
    (hw : w ≠ 1) : overlap u w ≤ middle e w := by
  obtain ⟨hku, hkw, hnorm, htake, hprod⟩ := toWord_mul_eq u w
  have hn : norm w ≠ 0 := norm_eq_zero.not.2 hw
  have h₁ := h.left_le
  have h₂ := h.right_le
  by_cases hlt : 2 * overlap u w < norm w
  · simp only [middle]
    split_ifs <;> omega
  have hk : norm w = 2 * overlap u w := by omega
  have huw : norm (u * w) = norm u := by omega
  set k := overlap u w with hkdef
  set U := u.toWord.take (norm u - k) with hU
  have hu' : u⁻¹.toWord = w.toWord.take k ++ invRev U := by
    rw [toWord_inv, htake, hU]
    conv_lhs => rw [← List.take_append_drop (norm u - k) u.toWord]
    simp [invRev]
  have hw' : w⁻¹.toWord.take k = invRev (w.toWord.drop k) := by
    rw [toWord_inv, take_invRev, show w.toWord.length - k = k by simp only [norm] at hk; omega]
  have huw' : (u * w)⁻¹.toWord = w⁻¹.toWord.take k ++ invRev U := by
    rw [toWord_inv, hprod, hw', invRev_append]
  have hcode := h.left_code huw
  simp only [firstHalf, norm_inv_eq, huw, hu', huw'] at hcode
  have hL : (w.toWord.take k).length = k := by
    rw [List.length_take]
    simp only [norm] at hkw
    omega
  have hL' : (w⁻¹.toWord.take k).length = k := by
    rw [hw', invRev_length, List.length_drop]
    simp only [norm] at hk
    omega
  rw [List.take_append, List.take_append, hL, hL',
    List.take_of_length_le (l := w.toWord.take k) (by omega),
    List.take_of_length_le (l := w⁻¹.toWord.take k) (by omega), wordCode_append,
    wordCode_append] at hcode
  have hle : wordCode e (w.toWord.take k) ≤ wordCode e (w⁻¹.toWord.take k) := by
    have hB : 0 < B ^ ((invRev U).take ((norm u + 1) / 2 - k)).length := by
      refine Nat.pow_pos ?_
      by_contra hB
      rcases hx : w.toWord with - | ⟨x, L⟩
      · simp [norm, hx] at hn
      · exact absurd (e x).2 (by omega)
    have := Nat.le_of_add_le_add_right hcode
    exact Nat.le_of_mul_le_mul_right this hB
  have hne : wordCode e (w.toWord.take k) ≠ wordCode e (w⁻¹.toWord.take k) := fun hc =>
    hw (eq_one_of_take_eq hk (eq_of_wordCode_eq he (hL.trans hL'.symm) hc))
  rw [middle, show norm w / 2 = k by omega, if_pos (lt_of_le_of_ne hle hne)]

/-- Between the middle letters of a good pair there is a reduced piece. -/
theorem GoodPair.exists_gap (he : Function.Injective e) {u w : FreeGroup α}
    (h : GoodPair e u w) {cu cw : α × Bool} {Pu Qu Pw Qw : List (α × Bool)}
    (hu : u.toWord = Pu ++ cu :: Qu) (hw : w.toWord = Pw ++ cw :: Qw)
    (hQu : Qu.length = middle e u⁻¹) (hPw : Pw.length = middle e w) :
    ∃ g, FreeGroup.mk Qu * FreeGroup.mk Pw = FreeGroup.mk g ∧ IsReduced (cu :: (g ++ [cw])) := by
  have hu1 : u ≠ 1 := fun h => by simp [h] at hu
  have hw1 : w ≠ 1 := fun h => by simp [h] at hw
  have hk₁ := h.overlap_le he hw1
  have hk₂ := h.mirror.overlap_le he (inv_ne_one.2 hu1)
  rw [overlap_mirror] at hk₂
  obtain ⟨-, -, -, htake, hprod⟩ := toWord_mul_eq u w
  set k := overlap u w with hk
  have hnu : norm u = Pu.length + (Qu.length + 1) := by simp [norm, hu]
  have hdrop : u.toWord.drop (norm u - k) = Qu.drop (Qu.length - k) := by
    rw [hu, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show norm u - k - Pu.length = (Qu.length - k) + 1 by omega, List.drop_succ_cons]
  have htakeU : u.toWord.take (norm u - k) = Pu ++ cu :: Qu.take (Qu.length - k) := by
    rw [hu, List.take_append, List.take_of_length_le (by omega),
      show norm u - k - Pu.length = (Qu.length - k) + 1 by omega, List.take_succ_cons]
  have htakeW : w.toWord.take k = Pw.take k := by
    rw [hw, List.take_append, show k - Pw.length = 0 by omega, List.take_zero, List.append_nil]
  have hdropW : w.toWord.drop k = Pw.drop k ++ cw :: Qw := by
    rw [hw, List.drop_append, show k - Pw.length = 0 by omega, List.drop_zero]
  refine ⟨Qu.take (Qu.length - k) ++ Pw.drop k, ?_, ?_⟩
  · conv_lhs => rw [← List.take_append_drop (Qu.length - k) Qu, ← List.take_append_drop k Pw]
    rw [htakeW] at htake
    rw [hdrop] at htake
    rw [htake, ← mul_mk, ← mul_mk, ← mul_mk, ← inv_mk]
    group
  · have hred := isReduced_toWord (x := u * w)
    rw [hprod, htakeU, hdropW] at hred
    exact hred.infix ⟨Pu, Qw, by simp⟩

/-- The pieces of neighbouring factors between their middle letters cancel. -/
def Glued (e : α × Bool → Fin B) : List (FreeGroup α) → Prop
  | u :: w :: L => preMiddle e w = preMiddle e u⁻¹ ∧ Glued e (w :: L)
  | _ => True

/-- A sequence of good pairs keeps all middle letters. -/
theorem exists_word_of_goodPair (he : Function.Injective e) {c : FreeGroup α → α × Bool}
    (hc : ∀ v, v ≠ 1 → v.toWord = preMiddle e v ++ c v :: invRev (preMiddle e v⁻¹)) :
    ∀ (L : List (FreeGroup α)) (v : FreeGroup α), (∀ u ∈ v :: L, u ≠ 1) →
      (v :: L).IsChain (GoodPair e) →
      ∃ S, (v :: L).prod = mk (preMiddle e v ++ c v :: S) ∧
        IsReduced (preMiddle e v ++ c v :: S) ∧ L.length ≤ S.length ∧
        (S.length = L.length → S = L.map c ∧ Glued e (v :: L))
  | [], v, hne, _ => by
    have hv := hne v (by simp)
    refine ⟨invRev (preMiddle e v⁻¹), ?_, ?_, Nat.zero_le _,
      fun h => ⟨List.eq_nil_of_length_eq_zero h, trivial⟩⟩
    · rw [← hc v hv, mk_toWord, List.prod_cons, List.prod_nil, mul_one]
    · rw [← hc v hv]
      exact isReduced_toWord
  | w :: L, v, hne, hgood => by
    rw [List.isChain_cons_cons] at hgood
    obtain ⟨S, hprod, hred, hle, heq⟩ :=
      exists_word_of_goodPair he hc L w (fun u hu => hne u (List.mem_cons_of_mem _ hu)) hgood.2
    have hv := hne v (by simp)
    have hw := hne w (by simp)
    have hlen : ∀ u : FreeGroup α, u ≠ 1 → (preMiddle e u).length = middle e u := fun u hu => by
      have := middle_lt (e := e) hu
      simp only [norm] at this
      rw [preMiddle, List.length_take]
      omega
    obtain ⟨g, hg, hgred⟩ := hgood.1.exists_gap he (hc v hv) (hc w hw)
      (by rw [invRev_length, hlen _ (inv_ne_one.2 hv)]) (hlen w hw)
    have h₁ : IsReduced (preMiddle e v ++ [c v]) := by
      have := isReduced_toWord (x := v)
      rw [hc v hv] at this
      exact this.infix ⟨[], invRev (preMiddle e v⁻¹), by simp⟩
    have h₂ : IsReduced (preMiddle e v ++ [c v] ++ (g ++ [c w])) :=
      IsReduced.append_overlap h₁ (by simpa using hgred) (by simp)
    have h₃ : IsReduced ([c w] ++ S) := hred.infix ⟨preMiddle e w, [], by simp⟩
    refine ⟨g ++ c w :: S, ?_, ?_, by simp; omega, fun h => ?_⟩
    · rw [List.prod_cons, hprod]
      conv_lhs => rw [← mk_toWord (x := v), hc v hv]
      rw [← List.singleton_append (x := c v), ← List.singleton_append (x := c v)
        (l := g ++ c w :: S)]
      simp only [← mul_mk, mul_assoc]
      congr 2
      rw [← mul_assoc (mk (invRev (preMiddle e v⁻¹))), hg]
    · have := IsReduced.append_overlap (L₁ := preMiddle e v ++ [c v] ++ g) (L₂ := [c w]) (L₃ := S)
        (by simpa using h₂) h₃ (by simp)
      simpa using this
    · simp only [List.length_append, List.length_cons] at h
      obtain rfl : g = [] := List.eq_nil_of_length_eq_zero (by omega)
      obtain ⟨hS, hglue⟩ := heq (by omega)
      refine ⟨by simp [hS], ?_, hglue⟩
      have h₀ : mk (preMiddle e w) = mk (preMiddle e v⁻¹) := by
        rw [← inv_mk (L := preMiddle e v⁻¹), ← one_eq_mk] at hg
        exact (inv_mul_eq_one.1 hg).symm
      have := congrArg toWord h₀
      rwa [toWord_mk, toWord_mk, (isReduced_preMiddle w).reduce_eq,
        (isReduced_preMiddle v⁻¹).reduce_eq] at this

end StableMappingClass.Generation
