import Canon.Lyubashenko.Proofs.Contraction.InterchangeStrand
import Canon.Lyubashenko.Proofs.Contraction.MovesStrand

/-!
# A minimum commutes with a remote crossing or maximum

When the minimum closes an arc the remote event passes the legs of the coend and the element put
in; otherwise the minimum takes the same colour in either order.

## Main results

* `Lyubashenko.Contraction.sim_cup_cross`, `Lyubashenko.Contraction.sim_cup_cap`.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

section Lists

variable {β : Type u}

/-- Two lists agree if they do at `i`, at `i + 1` and at the places away from these. -/
theorem ext_ins2 {L L' : List β} (i : ℕ) (h₀ : L[i]? = L'[i]?) (h₁ : L[i + 1]? = L'[i + 1]?)
    (h : ∀ n, L[ins2 i n]? = L'[ins2 i n]?) : L = L' := by
  refine List.ext_getElem? fun n => ?_
  rcases eq_or_ne n i with rfl | e₀
  · exact h₀
  rcases eq_or_ne n (i + 1) with rfl | e₁
  · exact h₁
  rw [← ins2_del2 e₀ e₁]
  exact h _

theorem swapAt_insert2 {i k k' : ℕ} {L : List β} (a b : β)
    (h : k + 1 < i ∧ k' = k ∨ i ≤ k' ∧ k = k' + 2) (hi : i ≤ L.length)
    (hk : k' + 1 < L.length) :
    swapAt (insert2 L i a b) k = insert2 (swapAt L k') i a b := by
  have hl := length_insert2 hi a b
  have hi' : i ≤ (swapAt L k').length := by rwa [length_swapAt]
  have hk₀ : k + 1 < (insert2 L i a b).length := by omega
  refine ext_ins2 i ?_ ?_ fun n => ?_ <;> rw [getElem?_swapAt _ _ _ hk₀]
  · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), getElem?_insert2_left hi,
      getElem?_insert2_left hi']
  · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), getElem?_insert2_right hi,
      getElem?_insert2_right hi']
  · rw [ins2_swap h, getElem?_insert2 hi, getElem?_insert2 hi', getElem?_swapAt _ _ _ hk]

theorem erase2_insert2 {i i' k k' : ℕ} {L : List β} (a b : β)
    (h : k + 1 < i ∧ k' = k ∧ i = i' + 2 ∨ i ≤ k' ∧ k = k' + 2 ∧ i' = i) (hi : i ≤ L.length)
    (hk : k' + 1 < L.length) :
    erase2 (insert2 L i a b) k = insert2 (erase2 L k') i' a b := by
  have hl := length_insert2 hi a b
  have hi' : i' ≤ (erase2 L k').length := by rw [length_erase2 hk]; omega
  refine ext_ins2 i' ?_ ?_ fun n => ?_ <;> rw [getElem?_erase2 (by omega)]
  · rw [(ins2_remote h).1, getElem?_insert2_left hi, getElem?_insert2_left hi']
  · rw [(ins2_remote h).2, getElem?_insert2_right hi, getElem?_insert2_right hi']
  · rw [← ins2_comm h, getElem?_insert2 hi, getElem?_insert2 hi', getElem?_erase2 hk]

theorem map_erase2 {γ : Type*} (f : β → γ) (L : List β) (i : ℕ) :
    (erase2 L i).map f = erase2 (L.map f) i := by
  simp [erase2, List.map_take, List.map_drop]

end Lists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- A minimum that closes an arc, at any place. -/
theorem zv_cup_closeV {w : List Ev} {i : ℕ} (d : Bool) (L : List (TangleEnd C))
    (h : mate w i = i + 1) : zv j α (.cup i d :: w) L = closeV j α i d (zv j α w) L := by
  simp [zv, h]

/-- A minimum that continues an arc, read at its place. -/
theorem zv_cup_read (w : List Ev) (d : Bool) {k : ℕ} {l r L : List (TangleEnd C)} {c : C}
    (hk : k = l.length) (hL : L = l ++ r) (hc : mate w k ≠ k + 1) (hcol : joinColour w L k = c) :
    zv j α (.cup k d :: w) L = pullW [⟨l, .cup (c, d), r⟩] (zv j α w) L := by
  subst hk hL hcol
  exact zv_cup_join w d l r hc

/-- A minimum and a remote crossing commute. -/
theorem sim_cup_cross (hj : IsRightDualCoend F j) {a : List Ev} {D : List Bool} {i k k' : ℕ}
    {o d : Bool} (h : k + 1 < i ∧ k' = k ∨ i ≤ k' ∧ k = k' + 2)
    (hV : Valid (.cup i d :: .cross k o :: a) D) :
    Sim j α D (.cup i d :: .cross k o :: a) (.cross k' o :: .cup i d :: a) := by
  obtain ⟨hi, hk, ha⟩ := hV
  have hl := length_insert2 hi d (!d)
  have hk' : k' + 1 < D.length := by omega
  have ha' : Valid a (insert2 (swapAt D k') i d !d) := by rwa [← swapAt_insert2 _ _ h hi hk']
  have hl' : (insert2 (swapAt D k') i d !d).length = D.length + 2 := by
    rw [length_insert2 (by rwa [length_swapAt]), length_swapAt]
  have hne : mate a i ≠ i := ha'.mate.ne (by omega)
  obtain ⟨hiff, hcol⟩ := mate_cross_remote (k := k) (k' := k') o h hne
  refine ⟨⟨hi, hk, ha⟩, ⟨hk', by rwa [length_swapAt], ha'⟩,
    fun n hn => mate_cup_cross ha'.mate o d h (by omega) (by omega) (hl'.symm ▸ ins2_lt i hn),
    fun L hL hf => ?_⟩
  subst hL
  have hkL : k' + 1 < L.length := by simpa using hk'
  have hiL : i ≤ L.length := by simpa using hi
  have hjc : mate a i ≠ i + 1 →
      joinColour (.cross k o :: a) L i = joinColour a (swapAt L k') i := fun hc => by
    simp only [joinColour, hcol hc, endAt, List.getD_eq_getElem?_getD,
      getElem?_swapAt _ _ _ hkL]
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · obtain ⟨l, x, y, r₀, rfl, rfl⟩ := exists_split_two hkL
    obtain ⟨m, r, rfl, rfl⟩ : ∃ m r, r₀ = m ++ r ∧ l.length + 2 + m.length = i :=
      ⟨r₀.take (i - (l.length + 2)), r₀.drop (i - (l.length + 2)),
        (List.take_append_drop _ _).symm, by simp at hiL ⊢; omega⟩
    have p : IsPath (l ++ x :: y :: (m ++ r)) [(⟨l, .crossing x y o, m ++ r⟩ : Sl C)]
        (l ++ y :: x :: (m ++ r)) := ⟨rfl, rfl⟩
    by_cases hc : mate a (l.length + 2 + m.length) = l.length + 2 + m.length + 1
    · obtain ⟨H, hH⟩ := exists_isLift_zv (α := α) hj (w := a) (l := l ++ ([y, x] ++ m)) (r := r)
        (d := d) (by
          rw [← map_swapAt, swapAt_append, show l ++ y :: x :: (m ++ r) =
              (l ++ ([y, x] ++ m)) ++ r by simp, List.map_append,
            show l.length + 2 + m.length = ((l ++ ([y, x] ++ m)).map Prod.snd).length by
              simp; omega, insert2_append] at ha'
          exact ha')
        (by simpa [add_assoc, add_comm, add_left_comm] using hc)
      rw [zv_cup_closeV _ _ (hiff.2 hc), zv_cross_read _ o rfl rfl]
      refine Eq.trans ?_ (pullW_congr p (zv_cup_closeV (j := j) (α := α) d _ hc).symm)
      have e := closeV_slice_left (α := α) hj (.crossing x y o) l m r d (K := zv j α a)
        (K₀ := zv j α (.cross l.length o :: a))
        (fun X => zv_cross_read _ o rfl (by simp [Generator.src])) hH
      simpa [Generator.src, Generator.tgt, add_assoc, add_comm, add_left_comm] using e
    · exact (zv_interchange (.crossing x y o)
        (.cup (joinColour (.cross l.length o :: a) (l ++ x :: y :: (m ++ r))
          (l.length + 2 + m.length), d)) l m r
        (zv_cross_read _ o rfl rfl)
        (zv_cup_read _ d (by simp [Generator.tgt]; omega) (by simp [Generator.src, Generator.tgt])
          hc (by rw [hjc hc]; simp [Generator.src, Generator.tgt, swapAt_append]))
        (zv_cup_read _ d (by simp [Generator.src]; omega) (by simp [Generator.src])
          (fun e => hc (hiff.1 e)) rfl)
        (zv_cross_read _ o rfl (by simp [Generator.src]))).symm
  · obtain ⟨l₀, x, y, r, rfl, rfl⟩ := exists_split_two hkL
    obtain ⟨l, m, rfl, rfl⟩ : ∃ l m, l₀ = l ++ m ∧ l.length = i :=
      ⟨l₀.take i, l₀.drop i, (List.take_append_drop _ _).symm, by simp; omega⟩
    have hs : swapAt (l ++ m ++ x :: y :: r) (l ++ m).length = l ++ (m ++ y :: x :: r) := by
      rw [swapAt_append]; simp
    have p : IsPath (l ++ m ++ x :: y :: r) [(⟨l ++ m, .crossing x y o, r⟩ : Sl C)]
        (l ++ (m ++ y :: x :: r)) :=
      ⟨by simp [Slice.src, Generator.src], by simp [IsPath, Slice.tgt, Generator.tgt]⟩
    by_cases hc : mate a l.length = l.length + 1
    · obtain ⟨H, hH⟩ := exists_isLift_zv (α := α) hj (w := a) (l := l) (r := m ++ y :: x :: r)
        (d := d) (by
          rw [← map_swapAt, hs, List.map_append,
            show l.length = (l.map Prod.snd).length by simp, insert2_append] at ha'
          exact ha') hc
      rw [zv_cup_closeV _ _ (hiff.2 hc), zv_cross_read _ o rfl rfl]
      refine Eq.trans ?_ (pullW_congr p (zv_cup_closeV (j := j) (α := α) d _ hc).symm)
      have e := closeV_slice_right (α := α) hj (.crossing x y o) l m r d (K := zv j α a)
        (K₀ := zv j α (.cross ((l ++ m).length + 2) o :: a))
        (fun X => zv_cross_read _ o (by simp [pairLine_self]; omega)
          (by simp [Generator.src])) hH
      rw [List.append_assoc l m]
      simpa [Generator.src, Generator.tgt] using e
    · rw [List.append_assoc]
      exact zv_interchange
        (.cup (joinColour (.cross ((l ++ m).length + 2) o :: a) (l ++ (m ++ x :: y :: r))
          l.length, d)) (.crossing x y o) l m r
        (zv_cup_read _ d rfl rfl (fun e => hc (hiff.1 e)) rfl)
        (zv_cross_read (a := x) (b := y) _ o (by simp [Generator.tgt]; omega)
          (by simp [Generator.src, Generator.tgt]))
        (zv_cross_read _ o (by simp [Generator.src]) (by simp [Generator.src]))
        (zv_cup_read _ d rfl (by simp [Generator.src]) hc (by
          have e := hjc hc
          rw [hs] at e
          simpa [Generator.src, Generator.tgt] using e.symm))

/-- A minimum and a remote maximum commute. -/
theorem sim_cup_cap (hj : IsRightDualCoend F j) {a : List Ev} {D : List Bool} {i i' k k' : ℕ}
    {d : Bool} (h : k + 1 < i ∧ k' = k ∧ i = i' + 2 ∨ i ≤ k' ∧ k = k' + 2 ∧ i' = i)
    (hV : Valid (.cup i d :: .cap k :: a) D) :
    Sim j α D (.cup i d :: .cap k :: a) (.cap k' :: .cup i' d :: a) := by
  obtain ⟨hi, hk, hd, ha⟩ := hV
  have e : ins2 i k' = k ∧ ins2 i (k' + 1) = k + 1 :=
    ins2_far (h.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩)
  have hk' : k' + 1 < D.length := by
    rwa [length_insert2 hi, ← e.2, ins2_lt_iff hi] at hk
  have hi' : i' + 2 ≤ D.length := by
    rcases h with ⟨-, -, h⟩ | ⟨h, -, h'⟩
    · exact h ▸ hi
    · exact h' ▸ (Nat.add_le_add_right h 2).trans hk'
  have hd' : D[k' + 1]? = D[k']?.map (!·) := by
    rwa [← getElem?_insert2 hi d (!d) k', ← getElem?_insert2 hi d (!d) (k' + 1), e.1, e.2]
  have ha' : Valid a (insert2 (erase2 D k') i' d !d) := by rwa [← erase2_insert2 _ _ h hi hk']
  have hil : i' ≤ (erase2 D k').length := by
    rw [length_erase2 hk']
    exact Nat.le_sub_of_add_le hi'
  have hl' : (insert2 (erase2 D k') i' d !d).length = D.length := by
    rw [length_insert2 hil, length_erase2 hk', Nat.sub_add_cancel (Nat.le_of_add_left_le hi')]
  have hne : mate a i' ≠ i' := ha'.mate.ne (hl' ▸ Nat.lt_of_succ_lt hi')
  obtain ⟨hiff, hcol⟩ := mate_cap_remote (k := k) (k' := k') h hne
  have hB : Valid (.cap k' :: .cup i' d :: a) D := ⟨hk', hd', hil, ha'⟩
  have hmate : ∀ n < D.length,
      mate (.cup i d :: .cap k :: a) n = mate (.cap k' :: .cup i' d :: a) n := fun n hn =>
    mate_cup_cap ha'.mate d h (hl' ▸ hi') (by
      by_cases h₀ : n = k'
      · exact Or.inl h₀
      by_cases h₁ : n = k' + 1
      · exact Or.inr (Or.inl h₁)
      refine Or.inr (Or.inr ?_)
      have e' : D.length - 2 + 2 = D.length := Nat.sub_add_cancel (Nat.le_of_add_left_le hi')
      rw [hl', ← e']
      exact ins2_lt i' (del2_lt (Nat.le_sub_of_add_le hk') (e'.symm ▸ hn) h₀ h₁))
  refine ⟨⟨hi, hk, hd, ha⟩, hB, hmate, fun L hL hf => ?_⟩
  subst hL
  have hflip := Fit.cap hB (hf.congr fun n hn => hmate n (by simpa using hn))
  have hkL : k' + 1 < L.length := by simpa using hk'
  have hiL : i ≤ L.length := by simpa using hi
  have hjc : mate a i' ≠ i' + 1 →
      joinColour (.cap k :: a) L i = joinColour a (erase2 L k') i' := fun hc => by
    simp only [joinColour, hcol hc, endAt, List.getD_eq_getElem?_getD, getElem?_erase2 hkL]
  rcases h with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
  · obtain ⟨l, x, y, r₀, rfl, rfl⟩ := exists_split_two hkL
    obtain rfl : y = x.flip := by simpa using hflip
    obtain ⟨m, r, rfl, hm⟩ : ∃ m r, r₀ = m ++ r ∧ l.length + m.length = i' :=
      ⟨r₀.take (i' - l.length), r₀.drop (i' - l.length),
        (List.take_append_drop _ _).symm, by simp at hiL ⊢; omega⟩
    subst hm
    have hs : erase2 (l ++ x :: x.flip :: (m ++ r)) l.length = l ++ (m ++ r) := erase2_append ..
    have p : IsPath (l ++ x :: x.flip :: (m ++ r)) [(⟨l, .cap x, m ++ r⟩ : Sl C)]
        (l ++ (m ++ r)) := ⟨rfl, rfl⟩
    by_cases hc : mate a (l.length + m.length) = l.length + m.length + 1
    · obtain ⟨H, hH⟩ := exists_isLift_zv (α := α) hj (w := a) (l := l ++ ([] ++ m)) (r := r)
        (d := d) (by
          rw [← map_erase2, hs, show l ++ (m ++ r) = (l ++ ([] ++ m)) ++ r by simp,
            List.map_append, show l.length + m.length = ((l ++ ([] ++ m)).map Prod.snd).length by
              simp, insert2_append] at ha'
          exact ha') (by simpa using hc)
      rw [zv_cup_closeV _ _ (hiff.2 hc), zv_cap_read _ rfl rfl]
      refine Eq.trans ?_ (pullW_congr p (zv_cup_closeV (j := j) (α := α) d _ hc).symm)
      have e := closeV_slice_left (α := α) hj (.cap x) l m r d (K := zv j α a)
        (K₀ := zv j α (.cap l.length :: a))
        (fun X => zv_cap_read (b := x.flip) _ rfl (by simp [Generator.src])) hH
      simpa [Generator.src, Generator.tgt, add_assoc, add_comm, add_left_comm] using e
    · exact (zv_interchange (.cap x)
        (.cup (joinColour (.cap l.length :: a) (l ++ x :: x.flip :: (m ++ r))
          (l.length + m.length + 2), d)) l m r
        (zv_cap_read (b := x.flip) _ rfl rfl)
        (zv_cup_read _ d (by simp [Generator.tgt]) (by simp [Generator.src, Generator.tgt])
          hc (by rw [hjc hc, hs]; simp [Generator.src, Generator.tgt]))
        (zv_cup_read _ d (by simp [Generator.src]; omega) (by simp [Generator.src])
          (fun e => hc (hiff.1 e)) rfl)
        (zv_cap_read (b := x.flip) _ rfl (by simp [Generator.src]))).symm
  · obtain ⟨l₀, x, y, r, rfl, rfl⟩ := exists_split_two hkL
    obtain rfl : y = x.flip := by simpa using hflip
    obtain ⟨l, m, rfl, rfl⟩ : ∃ l m, l₀ = l ++ m ∧ l.length = i' :=
      ⟨l₀.take i', l₀.drop i', (List.take_append_drop _ _).symm, by simp; omega⟩
    have hs : erase2 (l ++ m ++ x :: x.flip :: r) (l ++ m).length = l ++ (m ++ r) := by
      rw [erase2_append]; simp
    have p : IsPath (l ++ m ++ x :: x.flip :: r) [(⟨l ++ m, .cap x, r⟩ : Sl C)]
        (l ++ (m ++ r)) :=
      ⟨by simp [Slice.src, Generator.src], by simp [IsPath, Slice.tgt, Generator.tgt]⟩
    by_cases hc : mate a l.length = l.length + 1
    · obtain ⟨H, hH⟩ := exists_isLift_zv (α := α) hj (w := a) (l := l) (r := m ++ r)
        (d := d) (by
          rw [← map_erase2, hs, List.map_append,
            show l.length = (l.map Prod.snd).length by simp, insert2_append] at ha'
          exact ha') hc
      rw [zv_cup_closeV _ _ (hiff.2 hc), zv_cap_read _ rfl rfl]
      refine Eq.trans ?_ (pullW_congr p (zv_cup_closeV (j := j) (α := α) d _ hc).symm)
      have e := closeV_slice_right (α := α) hj (.cap x) l m r d (K := zv j α a)
        (K₀ := zv j α (.cap ((l ++ m).length + 2) :: a))
        (fun X => zv_cap_read (b := x.flip) _ (by simp [pairLine_self]; omega)
          (by simp [Generator.src])) hH
      rw [List.append_assoc l m]
      simpa [Generator.src, Generator.tgt] using e
    · rw [List.append_assoc]
      exact zv_interchange
        (.cup (joinColour (.cap ((l ++ m).length + 2) :: a) (l ++ (m ++ x :: x.flip :: r))
          l.length, d)) (.cap x) l m r
        (zv_cup_read _ d rfl rfl (fun e => hc (hiff.1 e)) rfl)
        (zv_cap_read (a := x) (b := x.flip) _ (by simp [Generator.tgt]; omega)
          (by simp [Generator.src, Generator.tgt]))
        (zv_cap_read (b := x.flip) _ (by simp [Generator.src]) (by simp [Generator.src]))
        (zv_cup_read _ d rfl (by simp [Generator.src]) hc (by
          have e := hjc hc
          rw [hs] at e
          simpa [Generator.src, Generator.tgt] using e.symm))

end Lyubashenko.Contraction
