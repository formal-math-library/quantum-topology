import Canon.Other.Proofs.Knot.Tangle.BraidTangle
import Canon.Other.Proofs.Lemmas.Braid.BlockCable
import Canon.Other.Proofs.Lemmas.Knot.Tangle.RoundClosureCode
import Canon.Lyubashenko.Proofs.Contraction.Double

/-!
# The events of a closed braid and of its cable

The events of the diagram of a closed braid are nested minima, the crossings of the letters and
nested maxima.  When the diagram is doubled on some labels they are those of the closed cable.

## Main definitions

* `Lyubashenko.Contraction.closedEvs`: the events of a closed word of numbered letters.

## Main results

* `Lyubashenko.Contraction.evs_closeUp`, `Lyubashenko.Contraction.evs_doubleWord_closeUp`
-/

open Canon Canon.SlicedTangle Canon.BraidWord Canon.BraidGroup Canon.CableFormula

noncomputable section

namespace Lyubashenko.Contraction

universe w

/-- Crossings at the places of numbered letters. -/
def crossEvs (v : List (ℕ × Bool)) : List Ev := v.map fun a => .cross a.1 a.2

/-- Nested minima, the crossings of numbered letters and nested maxima. -/
def closedEvs (n : ℕ) (v : List (ℕ × Bool)) : List Ev :=
  (List.range' 0 n).map (Ev.cup · true) ++ (crossEvs v ++ ((List.range' 0 n).map Ev.cap).reverse)

variable {κ : Type w} {δ : Type w}

theorem evs_cupsWord : ∀ (S l r : List (TangleEnd κ)), (∀ a ∈ S, a.2 = true) →
    evs ((cupsWord S).map (Slice.whisker · l r)) =
      (List.range' l.length S.length).map (Ev.cup · true)
  | [], _, _, _ => rfl
  | a :: S, l, r, h => by
    have ih := evs_cupsWord S (l ++ [a]) ([a.flip] ++ r) fun b hb => h b (by simp [hb])
    simp only [List.length_append, List.length_singleton] at ih
    simp only [cupsWord, List.map_cons, List.map_map, List.length_cons, List.range'_succ]
    refine congrArg₂ List.cons ?_ ?_
    · simp [evOf, Slice.whisker, h a List.mem_cons_self]
    · rw [← ih]
      simp [evs, Function.comp_def, Slice.whisker]

theorem evs_capsWord : ∀ (S l r : List (TangleEnd κ)),
    evs ((capsWord S).map (Slice.whisker · l r)) =
      ((List.range' l.length S.length).map Ev.cap).reverse
  | [], _, _ => rfl
  | a :: S, l, r => by
    have ih := evs_capsWord S (l ++ [a]) ([a.flip] ++ r)
    simp only [List.length_append, List.length_singleton] at ih
    simp only [List.length_cons, List.range'_succ, List.map_cons, List.reverse_cons, ← ih]
    simp [capsWord, evs, evOf, Function.comp_def, Slice.whisker]

theorem evs_wordSlices {n : ℕ} (r : List (TangleEnd κ)) :
    ∀ (v : BraidWord (n + 1)) (c : Fin (n + 1) → κ),
      evs ((wordSlices c v).map (Slice.whisker · [] r)) = crossEvs (natLetters v)
  | [], _ => rfl
  | (p, o) :: v, c => by
    have ih := evs_wordSlices r v (coloursAbove c p)
    simp only [evs, crossEvs, natLetters, wordSlices, List.map_cons] at ih ⊢
    refine congrArg₂ List.cons ?_ ih
    simp [evOf, Slice.whisker, letterSlice, upEnds_eq_ofFn]
    omega

/-- The events of the diagram of a closed word. -/
theorem evs_closeUp {n : ℕ} (c : Fin (n + 1) → κ) (v : BraidWord (n + 1))
    (h : topColours c v = c) :
    evs (closeUp (cutClosure (Coupon := NoCoupon κ) c v h)).slices =
      closedEvs (n + 1) (natLetters v) := by
  rw [slices_closeUp_cutClosure, evs_append, evs_append, evs_cupsWord, evs_wordSlices,
    evs_capsWord]
  · simp [closedEvs, upEnds_eq_ofFn]
  · simp [upEnds_eq_ofFn]

variable (A U : δ → κ)

theorem doubleWord_cupsWord : ∀ S l r : List (TangleEnd (δ ⊕ κ)),
    doubleWord A U ((cupsWord S).map (Slice.whisker · l r)) =
      (cupsWord (doubleLine A U S)).map (Slice.whisker · (doubleLine A U l) (doubleLine A U r))
  | [], _, _ => rfl
  | a :: S, l, r => by
    have ih := doubleWord_cupsWord S (l ++ [a]) ([a.flip] ++ r)
    rw [show doubleLine A U (a :: S) = doubleEnd A U a ++ doubleLine A U S from rfl,
      cupsWord_append, List.map_append]
    simp only [cupsWord, List.map_cons, List.map_map, Function.comp_def, doubleWord_cons]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · simp [doubleSlice, Slice.whisker]
    · simp only [Slice.whisker] at ih ⊢
      simpa [doubleLine, List.flatMap_append, doubleEnd_flip] using ih

theorem doubleWord_capsWord : ∀ S l r : List (TangleEnd (δ ⊕ κ)),
    doubleWord A U ((capsWord S).map (Slice.whisker · l r)) =
      (capsWord (doubleLine A U S)).map (Slice.whisker · (doubleLine A U l) (doubleLine A U r))
  | [], _, _ => rfl
  | a :: S, l, r => by
    have ih := doubleWord_capsWord S (l ++ [a]) ([a.flip] ++ r)
    rw [show doubleLine A U (a :: S) = doubleEnd A U a ++ doubleLine A U S from rfl,
      capsWord_append, List.map_append]
    simp only [capsWord, List.map_append, List.map_map, Function.comp_def]
    rw [doubleWord, List.flatMap_append]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · simp only [doubleWord, Slice.whisker] at ih ⊢
      simpa [doubleLine, List.flatMap_append, doubleEnd_flip] using ih
    · simp [doubleSlice, Slice.whisker]

omit A U in
theorem blockStart_eq_sum_take {m : ℕ} (s : Fin m → ℕ) (p : Fin m) :
    blockStart s p = ((List.ofFn s).take p).sum := by
  rw [List.sum_take_ofFn, blockStart]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext q
  simp

theorem length_doubleLine_upEnds {m : ℕ} (c : Fin m → δ ⊕ κ) {s : Fin m → ℕ}
    (hs : ∀ q, s q = (doubleEnd A U (c q, true)).length) :
    (doubleLine A U (upEnds c)).length = ∑ q, s q := by
  simp [doubleLine, upEnds_eq_ofFn, List.length_flatMap, List.map_ofFn, List.sum_ofFn, hs]

/-- The doubled letters are those of the cable. -/
theorem evs_doubleWord_wordSlices {n : ℕ} :
    ∀ (v : BraidWord (n + 1)) (c : Fin (n + 1) → δ ⊕ κ) (s : Fin (n + 1) → ℕ)
      (r : List (TangleEnd (δ ⊕ κ))), (∀ q, s q = (doubleEnd A U (c q, true)).length) →
      evs (doubleWord A U ((wordSlices c v).map (Slice.whisker · [] r))) =
        crossEvs (blockLetters v s)
  | [], _, _, _, _ => rfl
  | (p, o) :: v, c, s, r, hs => by
    have ih := evs_doubleWord_wordSlices v (coloursAbove c p)
      (s ∘ Equiv.swap (left (p : Fin (n + 1 - 1))) (right (p : Fin (n + 1 - 1)))) r
      fun q => hs _
    simp only [wordSlices, List.map_cons, doubleWord_cons, evs_append, ih, blockLetters_cons]
    rw [crossEvs, crossEvs, List.map_append]
    refine congrArg (· ++ _) ?_
    have hL : blockStart s (left (p : Fin (n + 1 - 1))) =
        (doubleLine A U ((upEnds c).take p)).length := by
      rw [blockStart_eq_sum_take]
      simp [doubleLine, upEnds_eq_ofFn, List.length_flatMap, List.map_take, List.map_ofFn,
        funext hs, Function.comp_def, left]
    have h0 := hs p.castSucc
    have h1 := hs p.succ
    simp only [letterSlice, Slice.whisker, List.nil_append, doubleSlice, blockGrid]
    rw [hL, show s (left (p : Fin (n + 1 - 1))) = s p.castSucc from rfl,
      show s (right (p : Fin (n + 1 - 1))) = s p.succ from rfl, h0, h1]
    rcases c p.castSucc with x | x <;> rcases c p.succ with y | y <;>
      simp [doubleEnd, evs, evOf, braidWord, passRight, gridLetters, rowLetters, List.range_succ,
        Slice.whisker]

/-- The events of the doubled diagram of a closed word are those of its closed cable. -/
theorem evs_doubleWord_closeUp {n N : ℕ} (c : Fin (n + 1) → δ ⊕ κ) (v : BraidWord (n + 1))
    (h : topColours c v = c) {s : Fin (n + 1) → ℕ}
    (hs : ∀ q, s q = (doubleEnd A U (c q, true)).length) (hN : ∑ q, s q = N) :
    evs (doubleWord A U (closeUp (cutClosure (Coupon := NoCoupon (δ ⊕ κ)) c v h)).slices) =
      closedEvs N (blockLetters v s) := by
  rw [slices_closeUp_cutClosure, doubleWord, List.flatMap_append, List.flatMap_append,
    ← doubleWord, ← doubleWord, ← doubleWord, evs_append, evs_append, doubleWord_cupsWord,
    doubleWord_capsWord, evs_doubleWord_wordSlices A U v c s _ hs, evs_cupsWord, evs_capsWord,
    length_doubleLine_upEnds A U c hs, hN]
  · rfl
  · intro a ha
    obtain ⟨⟨b, d⟩, hb, ha⟩ := List.mem_flatMap.1 ha
    obtain rfl : d = true := by
      simp [upEnds_eq_ofFn] at hb
      rcases hb with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
    cases b <;> simp [doubleEnd] at ha <;> rcases ha with rfl | rfl <;> rfl

end Lyubashenko.Contraction
