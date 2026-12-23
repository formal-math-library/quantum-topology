import Canon.Lyubashenko.Proofs.Contraction.ReversalLines

/-!
# Reversed components do not change the contraction

When the element put in is fixed by the endomorphisms by which the reversed legs differ, the word
of a diagram with the strands of chosen labels reversed has the same contraction.

## Main results

* `Lyubashenko.Contraction.fit_evs`: the arcs of a diagram keep the labels.
* `Lyubashenko.Contraction.zv_redirect`: the contraction of a redirected diagram.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe w' w v u

variable {κ : Type w} {κ' : Type w'}

/-- Reversed strands keep the pairing of the ends. -/
theorem mate_evs_redirect (g : κ → κ') (s : κ → Bool) : ∀ w : List (Slice κ (NoCoupon κ)),
    mate (evs (w.map (Slice.redirect g s))) = mate (evs w)
  | [] => rfl
  | ⟨l, x, r⟩ :: w => by
    have ih := mate_evs_redirect g s w
    cases x with
    | coupon box => exact nomatch box
    | _ => funext n; simp only [List.map_cons, evs, evOf, Slice.redirect, Generator.redirect,
        List.length_map, mate] at ih ⊢; rw [ih]

/-- Both ends of each arc on the first line of a diagram have one label. -/
theorem fit_evs : ∀ {w : List (Slice κ (NoCoupon κ))} {S : List (TangleEnd κ)},
    IsPath S w [] → Fit (mate (evs w)) S
  | [], _, h => by
    obtain rfl := h
    exact fun n hn => absurd hn (Nat.not_lt_zero _)
  | ⟨l, x, r⟩ :: w, _, ⟨rfl, h⟩ => by
    have ih := fit_evs h
    have hV := (valid_evs h).mate
    intro n hn
    cases x with
    | coupon box => exact nomatch box
    | crossing a b o =>
      have hi : l.length + 1 < (l ++ ([a, b] ++ r)).length := by simp
      have e : (l ++ ([b, a] ++ r)) = swapAt (l ++ ([a, b] ++ r)) l.length :=
        (swapAt_append l r a b).symm
      simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt] at ih hn ⊢
      rw [e] at ih
      have h₁ := ih (Equiv.swap l.length (l.length + 1) n) (by
        rw [length_swapAt, Equiv.swap_apply_def]; split_ifs <;> omega)
      rw [getElem?_swapAt _ _ _ hi, getElem?_swapAt _ _ _ hi, Equiv.swap_apply_self] at h₁
      exact h₁
    | cap a =>
      have hi : l.length + 1 < (l ++ ([a, a.flip] ++ r)).length := by simp
      have e : (l ++ ([] ++ r)) = erase2 (l ++ ([a, a.flip] ++ r)) l.length :=
        (erase2_append l r a a.flip).symm
      simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt] at ih hn ⊢
      rw [e] at ih
      simp only [evs, List.map_cons, evOf, mate]
      split_ifs with h₀ h₁
      · subst h₀; simp [TangleEnd.flip]
      · subst h₁; simp [TangleEnd.flip]
      · have hk : del2 l.length n < (erase2 (l ++ ([a, a.flip] ++ r)) l.length).length := by
          rw [length_erase2 hi]; unfold del2; split_ifs <;> omega
        have h₂ := ih _ hk
        rw [getElem?_erase2 hi, getElem?_erase2 hi, ins2_del2 h₀ h₁] at h₂
        exact h₂
    | cup a =>
      have e : (l ++ ([a, a.flip] ++ r)) = insert2 (l ++ ([] ++ r)) l.length a a.flip :=
        (insert2_append l r a a.flip).symm
      have hi : l.length ≤ (l ++ ([] ++ r)).length := by simp
      simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt] at ih hn hV ⊢
      rw [e] at ih hV
      have hl := length_insert2 hi a a.flip
      have hl' : (List.map Prod.snd (insert2 (l ++ ([] ++ r)) l.length a a.flip)).length =
          (l ++ ([] ++ r)).length + 2 := by rw [List.length_map, hl]
      simp only [evs, List.map_cons, evOf, mate_cup] at ih hV ⊢
      have hx : ins2 l.length n < (l ++ ([] ++ r)).length + 2 := by
        unfold ins2; split_ifs <;> omega
      obtain ⟨n0, n1⟩ := ins2_ne l.length n
      obtain ⟨j0, j1, -⟩ := hV.jump_ne (i := l.length) (by omega) (by omega) n0 n1
      have h₂ := ih.jump (i := l.length) (n := ins2 l.length n) (by omega) (by omega) (by
        rw [getElem?_insert2_left hi, getElem?_insert2_right hi]; rfl)
      rw [getElem?_insert2 hi] at h₂
      rw [← h₂, ← getElem?_insert2 hi a a.flip (del2 l.length _), ins2_del2 j0 j1]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- The mark of an end: whether it is reversed, and its direction. -/
abbrev markOf (a : TangleEnd (C × Bool)) : Bool × Bool := (a.1.2, a.2)

/-- The mark that a choice of labels to reverse gives an end. -/
abbrev labelMark (s : κ → Bool) (a : TangleEnd κ) : Bool × Bool := (s a.1, a.2)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem map_snd_of_mark {s : κ → Bool} {R : List (TangleEnd (C × Bool))}
    {S : List (TangleEnd κ)} (h : R.map markOf = S.map (labelMark s)) :
    R.map Prod.snd = S.map Prod.snd := by
  simpa [Function.comp_def] using congrArg (List.map Prod.snd) h

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
theorem map_snd_origEnd (R : List (TangleEnd (C × Bool))) :
    (R.map origEnd).map Prod.snd = R.map Prod.snd := by
  simp [redirectEnd, Function.comp_def]

/-- Reversing the strands of chosen labels does not change the contraction. -/
theorem zv_redirect (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α) (g : κ → κ')
    (s : κ → Bool) : ∀ {w : List (Slice κ (NoCoupon κ))} {S : List (TangleEnd κ)},
    IsPath S w [] → ∀ {R : List (TangleEnd (C × Bool))}, R.map markOf = S.map (labelMark s) →
      Fit (mate (evs w)) R →
      (revIso R).hom ≫ zv j α (evs (w.map (Slice.redirect g s))) (R.map revEnd) =
        zv j α (evs w) (R.map origEnd)
  | [], _, h, R, hR, _ => by
    obtain rfl := h
    obtain rfl : R = [] := by simpa using hR
    change (𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)) ≫ single [] (𝟙 (𝟙_ C)) [] = single [] (𝟙 (𝟙_ C)) []
    exact (congrArg (· ≫ _) (Category.id_comp _)).trans (Category.id_comp _)
  | ⟨l, x, r⟩ :: w, _, ⟨rfl, h⟩, R, hR, hf => by
    have hV : Valid (evs (⟨l, x, r⟩ :: w)) (R.map Prod.snd) := by
      rw [map_snd_of_mark hR]; exact valid_evs ⟨rfl, h⟩
    cases x with
    | coupon box => exact nomatch box
    | crossing a b o =>
      simp only [Slice.src, Generator.src, List.map_append, List.map_cons, List.cons_append,
        List.nil_append] at hR
      obtain ⟨l', t, rfl, hl', ht⟩ := List.map_eq_append_iff.1 hR
      obtain ⟨A, t, rfl, hA, ht⟩ := List.map_eq_cons_iff.1 ht
      obtain ⟨B, r', rfl, hB, hr'⟩ := List.map_eq_cons_iff.1 ht
      have hll : l'.length = l.length := by simpa using congrArg List.length hl'
      have hR' : (l' ++ B :: A :: r').map markOf =
          (Slice.tgt (⟨l, .crossing a b o, r⟩ : Slice κ (NoCoupon κ))).map (labelMark s) := by
        simp [Slice.tgt, Generator.tgt, hl', hA, hB, hr']
      have hf' : Fit (mate (evs w)) (l' ++ B :: A :: r') := by
        have := hf.swapAt (i := l.length) (w := evs w) o (by simp [← hll])
        rwa [← hll, swapAt_append] at this
      have ih := zv_redirect hj hα g s h hR' hf'
      have e := pullW_revIso (C := C) ⟨l', .crossing A B o, r'⟩
        (zv j α (evs (w.map (Slice.redirect g s)))) (zv j α (evs w)) ih
      simp only [List.map_cons, evs, evOf, Slice.redirect, Generator.redirect]
      rw [zv_cross_read (l := l'.map revEnd) (r := r'.map revEnd) (a := revEnd A) (b := revEnd B)
        _ o (by simp [hll]) (by simp), zv_cross_read (l := l'.map origEnd) (r := r'.map origEnd)
        (a := origEnd A) (b := origEnd B) _ o (by simp [hll]) (by simp)]
      exact e
    | cap a =>
      simp only [Slice.src, Generator.src, List.map_append, List.map_cons, List.cons_append,
        List.nil_append] at hR
      obtain ⟨l', t, rfl, hl', ht⟩ := List.map_eq_append_iff.1 hR
      obtain ⟨A, t, rfl, hA, ht⟩ := List.map_eq_cons_iff.1 ht
      obtain ⟨B, r', rfl, hB, hr'⟩ := List.map_eq_cons_iff.1 ht
      have hll : l'.length = l.length := by simpa using congrArg List.length hl'
      have hflip := Fit.cap (i := l.length) (w := evs w) hV hf
      obtain rfl : B = A.flip := by
        rw [← hll] at hflip
        simpa using hflip
      have hR' : (l' ++ r').map markOf =
          (Slice.tgt (⟨l, .cap a, r⟩ : Slice κ (NoCoupon κ))).map (labelMark s) := by
        simp [Slice.tgt, Generator.tgt, hl', hr']
      have hf' : Fit (mate (evs w)) (l' ++ r') := by
        have := hf.erase2 (i := l.length) (w := evs w) (by simp [← hll])
        rwa [← hll, erase2_append] at this
      have ih := zv_redirect hj hα g s h hR' hf'
      have e := pullW_revIso (C := C) ⟨l', .cap A, r'⟩
        (zv j α (evs (w.map (Slice.redirect g s)))) (zv j α (evs w)) ih
      simp only [List.map_cons, evs, evOf, Slice.redirect, Generator.redirect]
      rw [zv_cap_read (l := l'.map revEnd) (r := r'.map revEnd) (a := revEnd A)
        (b := revEnd A.flip) _ (by simp [hll]) (by simp),
        zv_cap_read (l := l'.map origEnd) (r := r'.map origEnd) (a := origEnd A)
        (b := origEnd A.flip) _ (by simp [hll]) (by simp)]
      exact e
    | cup a =>
      simp only [Slice.src, Generator.src, List.map_append, List.nil_append] at hR
      obtain ⟨l', r', rfl, hl', hr'⟩ := List.map_eq_append_iff.1 hR
      have hll : l'.length = l.length := by simpa using congrArg List.length hl'
      obtain ⟨hi, hV'⟩ := hV
      have hins : ∀ c : C, insert2 (l' ++ r') l.length ((c, s a.1), a.2) ((c, s a.1), !a.2) =
          l' ++ ((c, s a.1), a.2) :: ((c, s a.1), !a.2) :: r' := fun c => by
        rw [← hll, insert2_append]
      have hR' : ∀ c : C, (l' ++ ((c, s a.1), a.2) :: ((c, s a.1), !a.2) :: r').map markOf =
          (Slice.tgt (⟨l, .cup a, r⟩ : Slice κ (NoCoupon κ))).map (labelMark s) := fun c => by
        simp [Slice.tgt, Generator.tgt, hl', hr', TangleEnd.flip]
      have hmO := (mate_evs_redirect g s w)
      simp only [evs] at hmO
      have hV₂ : Valid (evs w) (insert2 ((l' ++ r').map Prod.snd) l.length a.2 !a.2) := hV'
      have hf₁ : Fit (mate (.cup l'.length a.2 :: evs w)) (l' ++ r') := hll.symm ▸ hf
      simp only [List.map_cons, evs, evOf, Slice.redirect, Generator.redirect, List.length_map]
      rw [← hll] at hins ⊢
      by_cases hc : mate (evs w) l'.length = l'.length + 1
      · obtain ⟨H, hH⟩ := exists_isLift_zv (α := α) hj (w := evs w) (l := l'.map origEnd)
          (r := r'.map origEnd) (d := a.2) (by
            rw [map_snd_origEnd, map_snd_origEnd]
            rw [← hll, List.map_append, show l'.length = (l'.map Prod.snd).length by simp,
              insert2_append] at hV₂
            exact hV₂) (by simpa using hc)
        have hK : ∀ X : C, (revIso (l' ++ (legPair a.2 X (s a.1) ++ r'))).hom ≫
            zv j α (evs (w.map (Slice.redirect g s)))
              ((l' ++ (legPair a.2 X (s a.1) ++ r')).map revEnd) =
            zv j α (evs w) ((l' ++ (legPair a.2 X (s a.1) ++ r')).map origEnd) := fun X => by
          refine zv_redirect hj hα g s h (hR' X) ?_
          show Fit (mate (evs w)) (l' ++ ((X, s a.1), a.2) :: ((X, s a.1), !a.2) :: r')
          rw [← hins]
          exact hf₁.insert2_close a.2 (X, s a.1) (by simp) hc (hll.symm ▸ hV₂)
        obtain ⟨HN, hHN, hpoint⟩ := exists_isLift_rev hα (s a.1) a.2 l' r' hH hK
        have eN := zv_cup_close (j := j) (α := α) hj (evs (w.map (Slice.redirect g s)))
          (s a.1 ^^ a.2) (l'.map revEnd) (r'.map revEnd)
          (by rw [mate_evs_redirect]; simpa using hc) hHN
        have eO := zv_cup_close (j := j) (α := α) hj (evs w) a.2 (l'.map origEnd) (r'.map origEnd)
          (by simpa using hc) hH
        rw [List.length_map] at eN eO
        refine Eq.trans (congrArg (_ ≫ ·) (eq_of_line_eq List.map_append ?_)) (hpoint.trans
          (eq_of_line_eq List.map_append eO).symm)
        simpa [evs, redirectEnd] using eN
      · have hq : del2 l'.length (mate (evs w) l'.length) < (l' ++ r').length := by
          have := del2_mate_lt (D := (l' ++ r').map Prod.snd) (i := l'.length) (by simp)
            (hll.symm ▸ hV₂) hc
          simpa using this
        obtain ⟨⟨⟨c, b⟩, d₀⟩, hcb⟩ : ∃ e, (l' ++ r')[del2 l'.length (mate (evs w) l'.length)]? =
            some e := ⟨_, List.getElem?_eq_getElem hq⟩
        -- the bit of the colour that the minimum continues
        obtain rfl : b = s a.1 := by
          have hS := fit_evs h l.length (by simp [Slice.tgt, Generator.tgt])
          simp only [Slice.tgt, Generator.tgt] at hS
          rw [show l ++ ([a, a.flip] ++ r) = insert2 (l ++ r) l.length a a.flip from
            (insert2_append l r a a.flip).symm] at hS
          have hne := hV₂.mate.ne (n := l.length) (by
            rw [length_insert2 (by simp [← hll])]; simp [← hll]; omega)
          rw [← hll] at hne hS
          rw [← ins2_del2 hne hc, getElem?_insert2 (by simp [hll]),
            getElem?_insert2_left (by simp [hll])] at hS
          have hm := congrArg (fun L => L[del2 l'.length (mate (evs w) l'.length)]?) hR
          simp only [← List.map_append, List.getElem?_map, hcb] at hm
          obtain ⟨e, he, he'⟩ := Option.map_eq_some_iff.1 hS
          rw [he] at hm
          simp [markOf, labelMark, he'] at hm
          exact hm.1
        have hf' : Fit (mate (evs w)) (l' ++ ((c, s a.1), a.2) :: ((c, s a.1), !a.2) :: r') := by
          rw [← hins]
          exact hf₁.insert2_join a.2 (c, s a.1) (by simp) hc (hll.symm ▸ hV₂) (by rw [hcb]; rfl)
        have ih := zv_redirect hj hα g s h (hR' c) hf'
        have e := pullW_revIso (C := C) ⟨l', .cup ((c, s a.1), a.2), r'⟩
          (zv j α (evs (w.map (Slice.redirect g s)))) (zv j α (evs w)) ih
        have hN := zv_cup_read (j := j) (α := α) (evs (w.map (Slice.redirect g s)))
          (s a.1 ^^ a.2) (k := l'.length) (l := l'.map revEnd) (r := r'.map revEnd) (c := c)
          (L := (l' ++ r').map revEnd) (by simp) (by simp)
          (by rw [mate_evs_redirect]; exact hc) (by
            rw [joinColour, mate_evs_redirect, endAt, List.getD_eq_getElem?_getD,
              List.getElem?_map, hcb]
            simp [redirectEnd])
        have hO := zv_cup_read (j := j) (α := α) (evs w) a.2 (k := l'.length)
          (l := l'.map origEnd) (r := r'.map origEnd) (c := origColour (c, s a.1))
          (L := (l' ++ r').map origEnd) (by simp) (by simp) hc (by
            rw [joinColour, endAt, List.getD_eq_getElem?_getD, List.getElem?_map, hcb]
            simp [redirectEnd])
        refine Eq.trans (congrArg (_ ≫ ·) hN) (Eq.trans ?_ hO.symm)
        simpa [evs, Slice.src, Generator.src, Slice.mapEnds, Generator.mapEnds, redirectEnd] using e

/-- A closed diagram with chosen labels reversed has the same contraction. -/
theorem zv_evs_redirect (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α) (g : κ → κ')
    (s : κ → Bool) (d : SlicedTangle κ (NoCoupon κ) [] []) :
    zv j α (evs (d.redirect g s).slices) [] = zv j α (evs d.slices) [] := by
  have e := zv_redirect hj hα g s d.isPath (R := []) rfl fun _ hn => absurd hn (Nat.not_lt_zero _)
  exact ((congrArg (· ≫ _) (Category.id_comp _)).trans (Category.id_comp _)).symm.trans e

end Lyubashenko.Contraction
