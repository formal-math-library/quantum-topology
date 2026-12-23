import Canon.Lemmas.Soergel.Singular.CableModel
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Move
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WordWeb

/-!
# Neighbouring levels of a letter

If the level of a letter grows by one, then one index is moved from the second strand in the middle
of the letter to the first one.

## Main definitions

* `WebsterWilliamson.Web.ofIntervals.move`: one interval of a partition grows by one index.
* `WebsterWilliamson.wordWeb μ w I`, `WebsterWilliamson.openWordWeb μ w I`: the closed web and the
  open web of a word at the levels `I`.
* `WebsterWilliamson.wordWeb.move`, `WebsterWilliamson.openWordWeb.move`: the level of one letter
  grows by one.
-/

noncomputable section

namespace WebsterWilliamson

variable {N n : ℕ}

/-- If a start moves across an index, then the partition of the other indices does not change. -/
theorem intervals_insert_eq_iff {A : Set ℕ} {c i j : Fin N} (hi : i ≠ c) (hj : j ≠ c) :
    intervals (insert (c : ℕ) A) i = intervals (insert (c : ℕ) A) j ↔
      intervals (insert ((c : ℕ) + 1) A) i = intervals (insert ((c : ℕ) + 1) A) j := by
  have key {p : Fin N} (hp : p ≠ c) : (c : ℕ) ≤ p ↔ (c : ℕ) + 1 ≤ p := by
    rw [Nat.succ_le_iff, le_iff_lt_or_eq, or_iff_left fun h ↦ hp (Fin.ext h.symm)]
  rw [intervals_eq_iff, intervals_eq_iff, Set.forall_mem_insert, Set.forall_mem_insert, key hi,
    key hj]

/-- In webs of intervals, a start moves across an index at one vertex. So the index is moved to
another strand. -/
@[simps center index]
def Web.ofIntervals.move {V E : Type} {l r : V → E} {K K' : V → Set ℕ} {a : V} (h₀ : l a ≠ r a)
    {A : Set ℕ} {c : Fin N} (hK : K a = insert (c : ℕ) A) (hK' : K' a = insert ((c : ℕ) + 1) A)
    (h : ∀ b ≠ a, K b = K' b)
    (hr : ∀ b ≠ a, l b = r a ∨ r b = r a → ∀ d ∈ K b, d ≤ c → ∃ d' ∈ A, d ≤ d' ∧ d' ≤ c) :
    (ofIntervals (N := N) l r K).Move (ofIntervals l r K') where
  vertex := .refl _
  edge := .refl _
  left_vertex _ := rfl
  right_vertex _ := rfl
  center := a
  index := c
  left_ne_right := h₀
  vertex_eq_iff b i j hb := by
    change intervals (K b) i = intervals (K b) j ↔ intervals (K' b) i = intervals (K' b) j
    obtain rfl | hb' := eq_or_ne b a
    · rw [hK, hK']
      exact intervals_insert_eq_iff (hb rfl).1 (hb rfl).2
    · rw [h b hb']
  edge_eq_iff x i j hx := by
    let S (K : V → Set ℕ) : Set ℕ := {d | ∃ b, (l b = x ∨ r b = x) ∧ d ∈ K b}
    change intervals (S K) i = intervals (S K) j ↔ intervals (S K') i = intervals (S K') j
    by_cases ha : l a = x ∨ r a = x
    · let B : Set ℕ := A ∪ {d | ∃ b, b ≠ a ∧ (l b = x ∨ r b = x) ∧ d ∈ K b}
      have key {K₁ : V → Set ℕ} {e : ℕ} (h₁ : K₁ a = insert e A) (h₂ : ∀ b ≠ a, K b = K₁ b) :
          S K₁ = insert e B := by
        ext d
        constructor
        · rintro ⟨b, hb, hd⟩
          obtain rfl | hb' := eq_or_ne b a
          · exact (h₁.subset hd).imp_right .inl
          · exact .inr (.inr ⟨b, hb', hb, (h₂ b hb').symm.subset hd⟩)
        · rintro (hd | hd | ⟨b, hb', hb, hd⟩)
          · exact ⟨a, ha, h₁.symm.subset (.inl hd)⟩
          · exact ⟨a, ha, h₁.symm.subset (.inr hd)⟩
          · exact ⟨b, hb, (h₂ b hb').subset hd⟩
      have hij := hx (ha.imp Eq.symm Eq.symm)
      rw [key hK fun _ _ ↦ rfl, key hK' h]
      exact intervals_insert_eq_iff hij.1 hij.2
    · have : S K = S K' := by
        ext d
        refine exists_congr fun b ↦ and_congr_right fun hb ↦ ?_
        rw [h b fun hb' ↦ ha (hb' ▸ hb)]
      rw [this]
  edge_right_eq i hi := by
    have hi' := intervals_eq_iff.1 hi
    have hic : i ≤ c := Fin.le_def.2 <| Nat.lt_succ_iff.1 <| lt_of_not_ge fun h ↦
      (Nat.lt_irrefl _) ((hi' _ (hK'.symm.subset (.inl rfl))).1 h)
    refine intervals_eq_iff.2 fun d ⟨b, hb, hd⟩ ↦ ⟨fun h ↦ h.trans hic, fun hdc ↦ ?_⟩
    obtain rfl | hb' := eq_or_ne b a
    · exact (hi' d hd).2 hdc
    · obtain ⟨d', hd', h₁, h₂⟩ := hr b hb' hb d ((h b hb').symm.subset hd) hdc
      exact h₁.trans ((hi' d' (hK'.symm.subset (.inr hd'))).2 h₂)

open Soergel Braid.BraidGroup

section Letter

variable {ν : Fin n → ℕ} {j : Fin (n - 1)} {i : ℕ}

/-- The starts of the strands, except for the second strand of a letter. -/
def otherStarts (ν : Fin n → ℕ) (j : Fin (n - 1)) : Set ℕ :=
  {d | ∃ r ≠ hi n j, ∑ r' ∈ Finset.Iio r, ν r' = d}

theorem sum_levelColours (hi' : i ≤ ν (lo n j) + ν (hi n j)) {r : Fin n} (hr : r ≠ hi n j) :
    ∑ r' ∈ Finset.Iio r, levelColours ν j i r' = ∑ r' ∈ Finset.Iio r, ν r' := by
  obtain h | h := hr.lt_or_gt
  · refine Finset.sum_congr rfl fun r' hr' ↦ levelColours_of_ne ν j i ?_ ?_
    · rintro rfl
      exact (Finset.mem_Iio.1 hr').not_ge (Fin.le_def.2 (Nat.lt_succ_iff.1 (Fin.lt_def.1 h)))
    · exact ((Finset.mem_Iio.1 hr').trans h).ne
  · have h₁ : hi n j ∈ Finset.Iio r := Finset.mem_Iio.2 h
    have h₂ : lo n j ∈ (Finset.Iio r).erase (hi n j) :=
      Finset.mem_erase.2 ⟨(lo_lt_hi j).ne, Finset.mem_Iio.2 ((lo_lt_hi j).trans h)⟩
    rw [levelColours, Finset.sum_update_of_mem h₁, Finset.sdiff_singleton_eq_erase,
      Finset.sum_update_of_mem h₂, Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase _ ν h₁,
      ← Finset.add_sum_erase _ ν h₂]
    omega

theorem colourStarts_levelColours (hi' : i ≤ ν (lo n j) + ν (hi n j)) :
    colourStarts (levelColours ν j i) =
      insert (∑ r ∈ Finset.Iio (lo n j), ν r + i) (otherStarts ν j) := by
  have h : ∑ r ∈ Finset.Iio (hi n j), levelColours ν j i r =
      ∑ r ∈ Finset.Iio (lo n j), ν r + i := by
    rw [sum_Iio_hi, levelColours_lo, sum_levelColours hi' (lo_lt_hi j).ne]
  ext d
  constructor
  · rintro ⟨r, rfl⟩
    obtain rfl | hr := eq_or_ne r (hi n j)
    · exact .inl h
    · exact .inr ⟨r, hr, (sum_levelColours hi' hr).symm⟩
  · rintro (rfl | ⟨r, hr, rfl⟩)
    exacts [⟨_, h⟩, ⟨r, sum_levelColours hi' hr⟩]

theorem colourStarts_adjSwap_le (hi' : i < ν (hi n j)) {d : ℕ}
    (hd : d ∈ colourStarts (ν ∘ adjSwap n j)) (h : d ≤ ∑ r ∈ Finset.Iio (lo n j), ν r + i) :
    d ≤ ∑ r ∈ Finset.Iio (lo n j), ν r := by
  obtain ⟨r, rfl : ∑ r' ∈ Finset.Iio r, (ν ∘ adjSwap n j) r' = d⟩ := hd
  have hlo : ∑ r ∈ Finset.Iio (lo n j), (ν ∘ adjSwap n j) r = ∑ r ∈ Finset.Iio (lo n j), ν r :=
    sum_Iio_lo j fun _ hr hr' ↦ congrArg ν (Singular.adjSwap_apply_of_ne j hr hr')
  obtain hr | hr := le_or_gt r (lo n j)
  · exact (Finset.sum_le_sum_of_subset (Finset.Iio_subset_Iio hr)).trans_eq hlo
  · have := Finset.sum_le_sum_of_subset (f := ν ∘ adjSwap n j)
      (Finset.Iio_subset_Iio (a := hi n j) (b := r) (Fin.le_def.2 (Nat.succ_le_of_lt hr)))
    rw [sum_Iio_hi, hlo, Singular.colour_swap_lo] at this
    omega

/-- In the middle of a letter, the level grows by one. -/
def Web.ofIntervals.levelMove {V E : Type} {l r : V → E} {K K' : V → Set ℕ} {a : V}
    (h₀ : l a ≠ r a) (hN : ∑ r, ν r = N) (hlo : i < ν (lo n j)) (hhi : i < ν (hi n j))
    (hK : K a = colourStarts (levelColours ν j i))
    (hK' : K' a = colourStarts (levelColours ν j (i + 1))) (h : ∀ b ≠ a, K b = K' b)
    (hr : ∀ b ≠ a, l b = r a ∨ r b = r a → K b = colourStarts (ν ∘ adjSwap n j)) :
    (ofIntervals (N := N) l r K).Move (ofIntervals l r K') :=
  ofIntervals.move (A := otherStarts ν j) (c := ⟨∑ r ∈ Finset.Iio (lo n j), ν r + i, by
      have := Finset.sum_le_sum_of_subset (f := ν) (Finset.subset_univ (Finset.Iic (lo n j)))
      rw [sum_Iic] at this
      omega⟩) h₀
    (hK.trans (colourStarts_levelColours (by omega)))
    (hK'.trans (colourStarts_levelColours (by omega))) h
    fun b hb hb' _ hd hdc ↦ ⟨_, ⟨lo n j, (lo_lt_hi j).ne, rfl⟩,
      colourStarts_adjSwap_le hhi ((hr b hb hb').subset hd) hdc, Nat.le_add_right _ _⟩

end Letter

section Word

variable (μ : Fin n → ℕ) (w : List (Fin (n - 1) × Bool))

/-- The closed web of a word at the levels `I`. -/
def wordWeb (I : Fin w.length → ℕ) : Web (∑ r, μ r) :=
  closedWeb fun a ↦ colourStarts (wordColours μ w I a)

/-- The open web of a word at the levels `I`. -/
def openWordWeb (I : Fin w.length → ℕ) : Web (∑ r, μ r) :=
  openWeb fun a ↦ colourStarts (wordColours μ w I a)

variable {μ w} {I J : Fin w.length → ℕ} {t : Fin w.length}

theorem wordColours_of_ne (h : ∀ s ≠ t, J s = I s) {a : Fin (2 * w.length + 1)}
    (ha : a ≠ letterMiddle w t) : wordColours μ w I a = wordColours μ w J a := by
  rw [wordColours, wordColours]
  refine dite_congr rfl (fun h' ↦ ?_) fun _ ↦ rfl
  change levelColours _ _ (I _) = levelColours _ _ (J _)
  rw [h]
  rintro rfl
  exact ha (Fin.ext (by simp [letterMiddle]; omega))

/-- In webs of a word, the level of one letter grows by one. -/
def Web.ofIntervals.wordMove {E : Type} {l r : Fin (2 * w.length + 1) → E}
    (h₀ : l (letterMiddle w t) ≠ r (letterMiddle w t))
    (hl : ∀ b, l b = r (letterMiddle w t) → b = letterStart w t.succ) (hr : Function.Injective r)
    (hI : I t < maxLevel μ w t) (ht : J t = I t + 1) (h : ∀ s ≠ t, J s = I s) :
    (ofIntervals (N := ∑ r, μ r) l r fun a ↦ colourStarts (wordColours μ w I a)).Move
      (ofIntervals l r fun a ↦ colourStarts (wordColours μ w J a)) :=
  levelMove h₀ (Singular.sum_endColours μ rfl _) (hI.trans_le (min_le_left _ _))
    (hI.trans_le (min_le_right _ _)) (congrArg colourStarts (wordColours_letterMiddle μ w I t))
    (congrArg colourStarts ((wordColours_letterMiddle μ w J t).trans (by rw [ht])))
    (fun b hb ↦ congrArg colourStarts (wordColours_of_ne h hb))
    fun b hb hb' ↦ congrArg colourStarts <| by
      obtain rfl := hl b (hb'.resolve_right (hr.ne hb))
      exact (wordColours_letterStart μ w I t.succ).trans (endColours_take_succ μ t)

theorem letterMiddle_ne : letterMiddle w t ≠ letterStart w t.succ := fun h ↦ by
  have := congr(($h : ℕ))
  simp [letterMiddle, letterStart] at this
  omega

/-- In the closed web of a word, the level of one letter grows by one. -/
def wordWeb.move (hI : I t < maxLevel μ w t) (ht : J t = I t + 1) (h : ∀ s ≠ t, J s = I s) :
    (wordWeb μ w I).Move (wordWeb μ w J) :=
  Web.ofIntervals.wordMove (fun h ↦ letterMiddle_ne (h.trans (letterMiddle_add_one t)))
    (fun _ h ↦ h.trans (letterMiddle_add_one t)) (add_left_injective 1) hI ht h

/-- In the open web of a word, the level of one letter grows by one. -/
def openWordWeb.move (hI : I t < maxLevel μ w t) (ht : J t = I t + 1) (h : ∀ s ≠ t, J s = I s) :
    (openWordWeb μ w I).Move (openWordWeb μ w J) :=
  Web.ofIntervals.wordMove Fin.castSucc_lt_succ.ne (fun _ h ↦ Fin.ext congr(($h : ℕ)))
    (Fin.succ_injective _) hI ht h

end Word

end WebsterWilliamson
