import Canon.Other.Proofs.Knot.Tangle.BraidTangle
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureCyclic
import Canon.Other.Proofs.Lemmas.Knot.Tangle.RoundClosureCode

/-!
# The first strand of a closed word may be any

A closed word is a plain diagram isotopic to a closed word whose first strand has the label of
any given strand: conjugating by a crossing moves the label one place.

## Main results

* `Canon.BraidWord.exists_plainIsotopic_firstLabel`
-/

noncomputable section

namespace Canon.BraidWord

open SlicedTangle BraidGroup

variable {κ : Type} {n : ℕ}

/-- The slices of the closed word are the closure of those of the word. -/
theorem slices_closeUp_eq_rightClosure (c : Fin (n + 1) → κ) (v : BraidWord (n + 1))
    (h : topColours c v = c) :
    (closeUp (cutClosure (Coupon := NoCoupon κ) c v h)).slices =
      rightClosure (upEnds c) (wordSlices c v) := by
  simp [slices_closeUp_cutClosure, rightClosure]

theorem topColours_concat : ∀ (v : BraidWord (n + 1)) (c : Fin (n + 1) → κ)
    (l : Fin (n + 1 - 1) × Bool),
    topColours c (v ++ [l] : BraidWord (n + 1)) = coloursAbove (topColours c v) l.1
  | [], _, _ => rfl
  | x :: v, c, l => topColours_concat v (coloursAbove c x.1) l

theorem wordSlices_concat : ∀ (v : BraidWord (n + 1)) (c : Fin (n + 1) → κ)
    (l : Fin (n + 1 - 1) × Bool),
    wordSlices (Coupon := NoCoupon κ) c (v ++ [l] : BraidWord (n + 1)) =
      wordSlices c v ++ [letterSlice (topColours c v) l]
  | [], _, _ => rfl
  | x :: v, c, l => congrArg (_ :: ·) (wordSlices_concat v (coloursAbove c x.1) l)

theorem coloursAbove_twice (c : Fin (n + 1) → κ) (i : Fin n) :
    coloursAbove (coloursAbove c i) i = c := by
  funext q
  simp [coloursAbove]

/-- A letter and its inverse cancel. -/
theorem wordIsotopic_letterSlice_pair (c : Fin (n + 1) → κ) (i : Fin n) (o : Bool) :
    WordIsotopic (upEnds c) (upEnds c)
      [letterSlice (Coupon := NoCoupon κ) c (i, o), letterSlice (coloursAbove c i) (i, !o)] [] := by
  have h := (WordIsotopic.of_move (s := [(c i.castSucc, true), (c i.succ, true)])
    (t := [(c i.castSucc, true), (c i.succ, true)])
    (Or.inl (Move.crossingPair (Coupon := NoCoupon κ) (c i.castSucc, true) (c i.succ, true) o))
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) rfl).whisker
      ((upEnds c).take i) ((upEnds c).drop (i + 2))
  have e : (upEnds c).take (i : ℕ) ++ ([(c i.castSucc, true), (c i.succ, true)] ++
      (upEnds c).drop (i + 2)) = upEnds c :=
    src_letterSlice (Coupon := NoCoupon κ) c (i, o)
  rw [e] at h
  refine Eq.subst (motive := fun l => WordIsotopic (upEnds c) (upEnds c) l []) ?_ h
  have hl : (upEnds (coloursAbove c i)).take (i : ℕ) = (upEnds c).take i ∧
      (upEnds (coloursAbove c i)).drop (i + 2) = (upEnds c).drop (i + 2) := by
    have ht := tgt_letterSlice (Coupon := NoCoupon κ) c (i, o)
    rw [← ht]
    have hlen : ((upEnds c).take (i : ℕ)).length = i := by
      simp [upEnds_eq_ofFn]
      omega
    exact ⟨List.take_left' hlen, (congrArg (List.drop _) (List.append_assoc _ _ _).symm).trans
      (List.drop_left' (by simp [hlen, letterSlice, Generator.tgt]))⟩
  simp [letterSlice, Slice.whisker, hl.1, hl.2]
  simp [coloursAbove]

/-- One crossing moves the labels of a closed word. -/
theorem exists_plainIsotopic_coloursAbove (c : Fin (n + 1) → κ) (v : BraidWord (n + 1))
    (hc : topColours c v = c) (i : Fin n) :
    ∃ (v' : BraidWord (n + 1)) (hc' : topColours (coloursAbove c i) v' = coloursAbove c i),
      PlainIsotopic [] [] (closeUp (cutClosure (Coupon := NoCoupon κ) c v hc)).slices
        (closeUp (cutClosure (Coupon := NoCoupon κ) (coloursAbove c i) v' hc')).slices := by
  have htop : topColours (coloursAbove c i)
      ((i, false) :: (v ++ [((i, true) : Fin (n + 1 - 1) × Bool)] : BraidWord (n + 1)) :
        BraidWord (n + 1)) =
        coloursAbove c i := by
    rw [topColours_cons, coloursAbove_twice, topColours_concat, hc]
  refine ⟨_, htop, ?_⟩
  rw [slices_closeUp_eq_rightClosure, slices_closeUp_eq_rightClosure, wordSlices,
    coloursAbove_twice, wordSlices_concat, hc]
  set c' := coloursAbove c i with hc'
  set W : List (Slice κ (NoCoupon κ)) := wordSlices c v with hW
  have pW : IsPath (upEnds c) W (upEnds c) := by
    simpa [hc] using isPath_wordSlices (Coupon := NoCoupon κ) c v
  have pu : IsPath (upEnds c') [letterSlice (Coupon := NoCoupon κ) c' (i, false)] (upEnds c) :=
    ⟨src_letterSlice _ _, show _ = _ by rw [tgt_letterSlice, hc', coloursAbove_twice]⟩
  have pl : IsPath (upEnds c) [letterSlice (Coupon := NoCoupon κ) c (i, true)] (upEnds c') :=
    ⟨src_letterSlice _ _, show _ = _ by rw [tgt_letterSlice]⟩
  have h := plainIsotopic_rightClosure_comm pu (pW.append pl)
  have hcancel := (wordIsotopic_letterSlice_pair c i true).appendLeft pW
  have hclose : PlainIsotopic [] [] (rightClosure (upEnds c)
      ((W ++ [letterSlice c (i, true)]) ++ [letterSlice c' (i, false)]))
      (rightClosure (upEnds c) W) := by
    have h' := ((((hcancel.whisker [] (dualEnds (upEnds c))).cast
      (s' := upEnds c ++ dualEnds (upEnds c)) (t' := upEnds c ++ dualEnds (upEnds c)) (by simp)
      (by simp)).appendRight (isPath_capsWord (upEnds c))).appendLeft
        (isPath_cupsWord (upEnds c))).plain
    simp only [rightClosure]
    simpa [hc'] using h'
  exact hclose.symm.trans h.symm

/-- **A closed word with any of its labels first.** -/
theorem exists_plainIsotopic_firstLabel : ∀ (p : ℕ) (hp : p < n + 1) (c : Fin (n + 1) → κ)
    (v : BraidWord (n + 1)) (hc : topColours c v = c),
    ∃ (c' : Fin (n + 1) → κ) (v' : BraidWord (n + 1)) (hc' : topColours c' v' = c'),
      c' 0 = c ⟨p, hp⟩ ∧
      PlainIsotopic [] [] (closeUp (cutClosure (Coupon := NoCoupon κ) c v hc)).slices
        (closeUp (cutClosure (Coupon := NoCoupon κ) c' v' hc')).slices
  | 0, _, c, v, hc => ⟨c, v, hc, rfl, .refl (closeUp (cutClosure c v hc)).isPath⟩
  | p + 1, hp, c, v, hc => by
    obtain ⟨v₁, hc₁, h₁⟩ := exists_plainIsotopic_coloursAbove c v hc ⟨p, by omega⟩
    obtain ⟨c', v', hc', h0, h⟩ := exists_plainIsotopic_firstLabel p (by omega) _ v₁ hc₁
    refine ⟨c', v', hc', h0.trans ?_, h₁.trans h⟩
    simp [coloursAbove]

end Canon.BraidWord

end
