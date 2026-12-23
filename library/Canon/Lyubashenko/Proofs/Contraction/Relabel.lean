import Canon.Lyubashenko.Proofs.Contraction.Reversal

/-!
# Diagrams with finer labels

A word of slices can be given finer labels that continue any labelling of its bottom line in
which the two ends of each arc have one label.

## Main results

* `Lyubashenko.Contraction.exists_relabel`: finer labels continue to a diagram.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe w w'

variable {κ : Type w} {κ' : Type w'}

/-- An end with a new label. -/
abbrev relabelEnd (π : κ' → κ) : TangleEnd κ' → TangleEnd κ := Prod.map π _root_.id

theorem map_snd_relabelEnd (π : κ' → κ) (R : List (TangleEnd κ')) :
    (R.map (relabelEnd π)).map Prod.snd = R.map Prod.snd := by
  simp [Function.comp_def]

/-- A labelling of the bottom line that has one label at both ends of each arc continues to the
word, over any refinement of the labels that has them all. -/
theorem exists_relabel (π : κ' → κ) {σ : κ → κ'} (hσ : ∀ x, π (σ x) = x) :
    ∀ {w : List (Slice κ (NoCoupon κ))} {S : List (TangleEnd κ)}, IsPath S w [] →
      ∀ {R : List (TangleEnd κ')}, R.map (relabelEnd π) = S → Fit (mate (evs w)) R →
        ∃ w' : List (Slice κ' (NoCoupon κ')),
          IsPath R w' [] ∧ w'.map (Slice.colourStrands (Coupon := NoCoupon κ) π) = w
  | [], _, h, R, hR, _ => ⟨[], by obtain rfl := h; simpa [IsPath] using hR, rfl⟩
  | ⟨l, x, r⟩ :: w, _, ⟨rfl, h⟩, R, hR, hf => by
    have hV : Valid (evs (⟨l, x, r⟩ :: w)) (R.map Prod.snd) := by
      rw [← map_snd_relabelEnd π R, hR]; exact valid_evs ⟨rfl, h⟩
    cases x with
    | coupon box => exact nomatch box
    | crossing a b o =>
      simp only [Slice.src, Generator.src, List.cons_append, List.nil_append] at hR
      obtain ⟨l', t, rfl, hl', ht⟩ := List.map_eq_append_iff.1 hR
      obtain ⟨A, t, rfl, hA, ht⟩ := List.map_eq_cons_iff.1 ht
      obtain ⟨B, r', rfl, hB, hr'⟩ := List.map_eq_cons_iff.1 ht
      have hll : l'.length = l.length := by simpa using congrArg List.length hl'
      have hf' : Fit (mate (evs w)) (l' ++ B :: A :: r') := by
        have := hf.swapAt (i := l.length) (w := evs w) o (by simp [← hll])
        rwa [← hll, swapAt_append] at this
      obtain ⟨w', hp, hw⟩ := exists_relabel π hσ h (R := l' ++ B :: A :: r')
        (by simp [Slice.tgt, Generator.tgt, hl', hA, hB, hr']) hf'
      refine ⟨⟨l', .crossing A B o, r'⟩ :: w', ⟨rfl, hp⟩, ?_⟩
      simp [Slice.colourStrands, Generator.colourStrands, hw, ← hl', ← hr', ← hA, ← hB]
    | cap a =>
      simp only [Slice.src, Generator.src, List.cons_append, List.nil_append] at hR
      obtain ⟨l', t, rfl, hl', ht⟩ := List.map_eq_append_iff.1 hR
      obtain ⟨A, t, rfl, hA, ht⟩ := List.map_eq_cons_iff.1 ht
      obtain ⟨B, r', rfl, hB, hr'⟩ := List.map_eq_cons_iff.1 ht
      have hll : l'.length = l.length := by simpa using congrArg List.length hl'
      have hflip := Fit.cap (i := l.length) (w := evs w) hV hf
      obtain rfl : B = A.flip := by
        rw [← hll] at hflip
        simpa using hflip
      have hf' : Fit (mate (evs w)) (l' ++ r') := by
        have := hf.erase2 (i := l.length) (w := evs w) (by simp [← hll])
        rwa [← hll, erase2_append] at this
      obtain ⟨w', hp, hw⟩ := exists_relabel π hσ h (R := l' ++ r')
        (by simp [Slice.tgt, Generator.tgt, hl', hr']) hf'
      refine ⟨⟨l', .cap A, r'⟩ :: w', ⟨rfl, hp⟩, ?_⟩
      simp [Slice.colourStrands, Generator.colourStrands, hw, ← hl', ← hr', ← hA]
    | cup a =>
      simp only [Slice.src, Generator.src, List.nil_append] at hR
      obtain ⟨l', r', rfl, hl', hr'⟩ := List.map_eq_append_iff.1 hR
      have hll : l'.length = l.length := by simpa using congrArg List.length hl'
      obtain ⟨hi, hV'⟩ := hV
      have hins : ∀ y, insert2 (l' ++ r') l.length (y, a.2) (y, !a.2) =
          l' ++ (y, a.2) :: (y, !a.2) :: r' := fun y => by
        rw [← hll, insert2_append]
      obtain ⟨y, hy, hf'⟩ : ∃ y, π y = a.1 ∧
          Fit (mate (evs w)) (l' ++ (y, a.2) :: (y, !a.2) :: r') := by
        by_cases hc : mate (evs w) l.length = l.length + 1
        · refine ⟨σ a.1, hσ _, ?_⟩
          rw [← hins]
          exact hf.insert2_close a.2 _ (by simpa using hi) hc hV'
        have hq : del2 l.length (mate (evs w) l.length) < (l' ++ r').length := by
          have := del2_mate_lt hi hV' hc
          rw [List.length_map] at this
          exact this
        obtain ⟨⟨y, d₀⟩, hy⟩ : ∃ e, (l' ++ r')[del2 l.length (mate (evs w) l.length)]? =
            some e := ⟨_, List.getElem?_eq_getElem hq⟩
        refine ⟨y, ?_, ?_⟩
        · have hS := fit_evs h l.length (by simp [Slice.tgt, Generator.tgt])
          simp only [Slice.tgt, Generator.tgt] at hS
          rw [show l ++ ([a, a.flip] ++ r) = insert2 (l ++ r) l.length a a.flip from
            (insert2_append l r a a.flip).symm] at hS
          have hi' : l.length ≤ ((l' ++ r').map Prod.snd).length := hi
          have hne : mate (evs w) l.length ≠ l.length := hV'.mate.ne (by
            have := length_insert2 hi' a.2 !a.2
            omega)
          rw [← ins2_del2 hne hc, getElem?_insert2 (by simp),
            getElem?_insert2_left (by simp)] at hS
          have hm := congrArg (fun L => L[del2 l.length (mate (evs w) l.length)]?) hR
          simp only [List.getElem?_map, hy] at hm
          rw [← hm] at hS
          simpa using hS
        · rw [← hins]
          exact hf.insert2_join a.2 y (by simpa using hi) hc hV' (by rw [hy]; rfl)
      obtain ⟨w', hp, hw⟩ := exists_relabel π hσ h
        (R := l' ++ (y, a.2) :: (y, !a.2) :: r')
        (by simp [Slice.tgt, Generator.tgt, hl', hr', TangleEnd.flip, hy]) hf'
      refine ⟨⟨l', .cup (y, a.2), r'⟩ :: w', ⟨rfl, hp⟩, ?_⟩
      simp [Slice.colourStrands, Generator.colourStrands, hw, ← hl', ← hr', hy]

end Lyubashenko.Contraction
