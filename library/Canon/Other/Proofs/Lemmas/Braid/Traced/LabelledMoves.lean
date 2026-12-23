import Canon.Other.Proofs.Lemmas.Braid.Traced.CoveredEval
import Canon.Other.Proofs.Lemmas.Braid.Traced.LabelledPadding
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MoveRecolouring

/-!
# The labelled traced braid of a plain coloured diagram is unique up to equivalence

Every move of plain coloured diagrams, whiskered and in every context, gives equivalent labelled
traced braids: after a change that links the open strands and after all strands are opened, the
labels of the side whose maxima come first are forced.

## Main statements

* `Canon.TracedBraid.labelEquiv_evalLabelled_of_plainIsotopic`: plain isotopic closed coloured
  words have equivalent labelled traced braids.
-/

namespace Canon.TracedBraid

open BraidGroup SlicedTangle

variable {κ : Type} {x : Labelled κ} {s t : List (TangleEnd κ)}
  {w v : List (Slice κ (NoCoupon κ))}

theorem eraseWord_whisker (w : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) :
    eraseWord (w.map (Slice.whisker · l r)) =
      (eraseWord w).map (Slice.whisker · (eraseEnds l) (eraseEnds r)) := by
  simp [Slice.colourStrands, Slice.whisker, Function.comp_def]

theorem eraseEnds_append (s t : List (TangleEnd κ)) :
    eraseEnds (s ++ t) = eraseEnds s ++ eraseEnds t := List.map_append

theorem downLabels_map (L : List ℕ) (g : ℕ → κ) (o : Bool) :
    downLabels (L.map fun q => (g q, o)) = if o then [] else L.map g := by
  induction L with
  | nil => cases o <;> rfl
  | cons a L ih => cases o <;> simp [ih]

theorem upLabels_map (L : List ℕ) (g : ℕ → κ) (o : Bool) :
    upLabels (L.map fun q => (g q, o)) = if o then L.map g else [] := by
  induction L with
  | nil => cases o <;> rfl
  | cons a L ih => cases o <;> simp [ih]

/-- Words whose padded braids are equivalent, one with its maxima first, have equivalent labelled
braids. -/
theorem labelEquiv_evalLabelled_of_equiv (hw : IsPath s w t) (hv : IsPath s v t)
    (hv' : IsCapsFirst (eraseWord v))
    (he : ∀ (P : List (TangleEnd Unit)) (n : ℕ) (β : BraidGroup n), ups P = downs P →
      downs (eraseEnds s ++ P) ≤ n →
      Equiv (downs (eraseEnds t ++ P)) (eval ((eraseWord w).map (Slice.whisker · [] P)) ⟨n, β⟩)
        (eval ((eraseWord v).map (Slice.whisker · [] P)) ⟨n, β⟩))
    (hx : Fits (downLabels s) (upLabels s) x) :
    LabelEquiv (downLabels t).length (evalLabelled w x) (evalLabelled v x) := by
  obtain ⟨⟨n, β⟩, f⟩ := x
  obtain ⟨⟨m, γ⟩, hE, hle, hlink⟩ := exists_linked β hx.le
  obtain ⟨g, hg⟩ := Equiv.exists_labelEquiv hE hx.consistent
  have hz := hx.of_labelEquiv hg
  refine (hg.evalLabelled hw hx).trans (LabelEquiv.trans ?_ (hg.evalLabelled hv hx).symm)
  obtain ⟨k, rfl⟩ : ∃ k, m = (downLabels s).length + k := ⟨_, (Nat.add_sub_cancel' hle).symm⟩
  set L := (List.range k).map ((downLabels s).length + ·) with hL
  set P := (L.map fun q => (g q, false)) ++ L.map fun q => (g q, true) with hP
  have hPd : downLabels P = L.map g := by simp [hP, downLabels_map]
  have hPu : upLabels P = L.map g := by simp [hP, upLabels_map]
  have hlen : (downLabels (s ++ P)).length = (downLabels s).length + k := by simp [hPd, hL]
  have hr : List.range ((downLabels s).length + k) = List.range (downLabels s).length ++ L :=
      List.range_add
  have hzP : Fits (downLabels (s ++ P)) (upLabels (s ++ P))
      ((⟨(downLabels s).length + k, γ⟩ : Σ n, BraidGroup n), g) := by
    refine ⟨hlen.le, ?_, ?_, fun q hq hq' => ?_⟩
    · rw [hlen, hr, List.map_append, downLabels_append, hPd, hz.top]
    · rw [hlen, hr, List.map_append, upLabels_append, hPu, hz.bottom]
      refine congrArg _ (List.map_congr_left fun q hq => ?_)
      simp only [hL, List.mem_map, List.mem_range] at hq
      obtain ⟨r, hr', rfl⟩ := hq
      exact hz.consistent _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hr' _)
    · rw [hlen] at hq
      exact absurd hq (not_le.2 hq')
  have hw' := hw.whisker [] P
  have hv'' := hv.whisker [] P
  simp only [List.nil_append] at hw' hv''
  refine (labelEquiv_evalLabelled_whisker hw P hz).trans
    (LabelEquiv.trans ?_ (labelEquiv_evalLabelled_whisker hv P hz).symm)
  have fw := Fits.eval hw' hzP
  have fv := Fits.eval hv'' hzP
  have hd : downs (eraseEnds s ++ eraseEnds P) = (downLabels s).length + k := by
    rw [← eraseEnds_append, downs_eraseEnds, hlen]
  have hu : ups (eraseEnds P) = downs (eraseEnds P) := by
    rw [ups_eraseEnds, downs_eraseEnds, hPd, hPu]
  have hs : ups (eraseEnds s) = downs (eraseEnds s) := by
    rw [ups_eraseEnds, downs_eraseEnds, hz.length_upLabels]
  have e := he (eraseEnds P) _ γ hu hd.le
  rw [← eraseEnds_append, downs_eraseEnds,
      show ([] : List (TangleEnd Unit)) = eraseEnds [] from rfl,
    ← eraseWord_whisker, ← eraseWord_whisker,
        ← evalLabelled_fst _ (⟨(downLabels s).length + k, γ⟩, g),
    ← evalLabelled_fst _ (⟨(downLabels s).length + k, γ⟩, g)] at e
  obtain ⟨g', hg'⟩ := Equiv.exists_labelEquiv e fw.consistent
  refine (hg'.mono (by simp)).trans (LabelEquiv.mk_congr rfl ?_)
  have fg := fw.of_labelEquiv hg'
  have hc : IsCovered (downLabels (t ++ P)).length (evalLabelled (v.map (Slice.whisker · [] P))
      (⟨(downLabels s).length + k, γ⟩, g)).1 := by
    have := isCovered_eval_whisker (x := ⟨(downLabels s).length + k, γ⟩)
        (hv.colourStrands fun _ => ()) hv'
      (eraseEnds P) hs hu hd.le (by rw [hd, downs_eraseEnds]; exact hlink)
      (by rw [hd]; exact isCovered_self _)
    rwa [evalLabelled_fst, eraseWord_whisker, ← downs_eraseEnds, eraseEnds_append]
  exact fun q hq => hc.eq_of_tops fg.consistent fv.consistent
    (fun r hr => List.map_inj_left.1 (fg.top.trans fv.top.symm) r (List.mem_range.2 hr)) hq

theorem isCapsFirst_of_forall {w : List (Slice Unit (NoCoupon Unit))}
    (h : ∀ z ∈ w, ¬z.gen.IsCap) : IsCapsFirst w := by
  cases w with
  | nil => exact trivial
  | cons y w => exact Or.inr h

theorem isCapsFirst_singleton (y : Slice Unit (NoCoupon Unit)) : IsCapsFirst [y] := by
  by_cases h : y.gen.IsCap
  · exact Or.inl ⟨h, trivial⟩
  · exact Or.inr (by simpa using h)

theorem isCapsFirst_whisker {w : List (Slice Unit (NoCoupon Unit))} (h : IsCapsFirst w)
    (l r : List (TangleEnd Unit)) : IsCapsFirst (w.map (Slice.whisker · l r)) := by
  induction w with
  | nil => exact trivial
  | cons y w ih =>
    rcases h with ⟨hy, h⟩ | h
    · exact Or.inl ⟨hy, ih h⟩
    · refine isCapsFirst_of_forall fun z hz => ?_
      obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hz
      exact h z hz'

theorem plainMove_eraseWord (m : PlainMove w v) : PlainMove (eraseWord w) (eraseWord v) := by
  cases m with
  | turaev m => exact .turaev (m.colourStrands _)
  | uncurl a o => exact .uncurl (Prod.map (fun _ => ()) _root_.id a) o

/-- A whiskered move gives equivalent braids, also when padded. -/
theorem equiv_eval_whisker (m : PlainMove w v) (l r : List (TangleEnd κ))
    (hw : IsPath s (w.map (Slice.whisker · l r)) t)
    (hs : (upLabels s).length = (downLabels s).length) (P : List (TangleEnd Unit)) {n : ℕ}
    (β : BraidGroup n) (hP : ups P = downs P) (hn : downs (eraseEnds s ++ P) ≤ n) :
    Equiv (downs (eraseEnds t ++ P))
      (eval ((eraseWord (w.map (Slice.whisker · l r))).map (Slice.whisker · [] P)) ⟨n, β⟩)
      (eval ((eraseWord (v.map (Slice.whisker · l r))).map (Slice.whisker · [] P)) ⟨n, β⟩) := by
  have h := (hw.colourStrands (Coupon := NoCoupon Unit) fun _ => ()).whisker [] P
  have hc : ∀ u : List (Slice κ (NoCoupon κ)),
      (eraseWord (u.map (Slice.whisker · l r))).map (Slice.whisker · [] P) =
        (eraseWord u).map (Slice.whisker · (eraseEnds l) (eraseEnds r ++ P)) := fun u => by
    rw [eraseWord_whisker]
    simp [Slice.whisker_whisker]
  simp only [List.nil_append, hc] at h ⊢
  exact eval_move (plainMove_eraseWord m) _ _ h
    (by simp [ups_eraseEnds, downs_eraseEnds, hs, hP]) β hn

/-- A whiskered move with maxima first on the second side. -/
theorem labelEquiv_evalLabelled_of_capsFirst (m : PlainMove w v ∨ PlainMove v w)
    (hc : IsCapsFirst (eraseWord v)) (l r : List (TangleEnd κ))
    (hw : IsPath s (w.map (Slice.whisker · l r)) t) (hv : IsPath s (v.map (Slice.whisker · l r)) t)
    (hx : Fits (downLabels s) (upLabels s) x) :
    LabelEquiv (downLabels t).length (evalLabelled (w.map (Slice.whisker · l r)) x)
      (evalLabelled (v.map (Slice.whisker · l r)) x) := by
  refine labelEquiv_evalLabelled_of_equiv hw hv
      (eraseWord_whisker v l r ▸ isCapsFirst_whisker hc _ _)
    (fun P n β hP hn => ?_) hx
  rcases m with m | m
  · exact equiv_eval_whisker m l r hw hx.length_upLabels P β hP hn
  · exact (equiv_eval_whisker m l r hv hx.length_upLabels P β hP hn).symm

/-- A whiskered move of plain coloured diagrams gives equivalent labelled braids. -/
theorem labelEquiv_evalLabelled_move (m : PlainMove w v) (l r : List (TangleEnd κ))
    (hw : IsPath s (w.map (Slice.whisker · l r)) t) (hv : IsPath s (v.map (Slice.whisker · l r)) t)
    (hx : Fits (downLabels s) (upLabels s) x) :
    LabelEquiv (downLabels t).length (evalLabelled (w.map (Slice.whisker · l r)) x)
      (evalLabelled (v.map (Slice.whisker · l r)) x) := by
  have key := fun hc => labelEquiv_evalLabelled_of_capsFirst (.inl m) hc l r hw hv hx
  cases m with
  | uncurl a o => exact key trivial
  | turaev m =>
    cases m with
    | crossingPair a b o => exact key trivial
    | zigzagLeft a => exact key trivial
    | zigzagRight a => exact key trivial
    | triangle a b c =>
      exact key (isCapsFirst_of_forall (by simp [Generator.IsCap, Slice.colourStrands,
        Generator.colourStrands]))
    | slideCup y a o => exact key (isCapsFirst_singleton _)
    | slideCap y a o => exact key (isCapsFirst_singleton _)
    | interchange g h k =>
      by_cases hg : (g.colourStrands fun _ => () : Generator Unit (NoCoupon Unit)).IsCap
      · exact (labelEquiv_evalLabelled_of_capsFirst (.inr (.turaev (.interchange g h k)))
          (Or.inl ⟨hg, isCapsFirst_singleton _⟩) l r hv hw hx).symm
      · refine key ?_
        by_cases hh : (h.colourStrands fun _ => () : Generator Unit (NoCoupon Unit)).IsCap
        · exact Or.inl ⟨hh, isCapsFirst_singleton _⟩
        · exact isCapsFirst_of_forall (by simp [Slice.colourStrands, hg, hh])
    | curl a o =>
      clear key
      obtain rfl : s = t := by
        simp only [List.map_cons, List.map_nil, IsPath, Slice.whisker, Slice.src, Slice.tgt,
          Generator.src, Generator.tgt] at hw
        obtain ⟨rfl, -, -, rfl⟩ := hw
        simp
      refine (labelEquiv_evalLabelled_of_capsFirst (.inl (.uncurl a o)) trivial l r hw
        (show IsPath s [] s from rfl) hx).trans (LabelEquiv.symm ?_)
      refine labelEquiv_evalLabelled_of_equiv hv (show IsPath s [] s from rfl) trivial
        (fun P n β hP hn => ?_) hx
      exact (equiv_eval_whisker
          (.turaev (.curl a o)) l r hw hx.length_upLabels P β hP hn).symm.trans
        (equiv_eval_whisker (.uncurl a o) l r hw hx.length_upLabels P β hP hn)

theorem labelEquiv_evalLabelled_step {d d' : SlicedTangle κ (NoCoupon κ) [] []}
    (h : SlicedTangle.Step PlainMove d d') (f : ℕ → κ) :
    LabelEquiv 0 (evalLabelled d.slices (⟨0, 1⟩, f)) (evalLabelled d'.slices (⟨0, 1⟩, f)) := by
  obtain ⟨before, after, w, w', l, r, m, hd, hd'⟩ := h
  have h₁ := d.isPath
  have h₂ := d'.isPath
  rw [hd] at h₁ ⊢
  rw [hd'] at h₂ ⊢
  obtain ⟨s, hs, hr⟩ := isPath_append_iff.1 h₁
  obtain ⟨t, hw, ha⟩ := isPath_append_iff.1 hr
  obtain ⟨s', hs', hr'⟩ := isPath_append_iff.1 h₂
  obtain ⟨t', hw', ha'⟩ := isPath_append_iff.1 hr'
  obtain rfl := hs.tgt_unique hs'
  obtain rfl : t = t' := by
    cases after with
    | nil => exact (show t = [] from ha).trans (show t' = [] from ha').symm
    | cons y u => exact ha.1.symm.trans ha'.1
  have hx : Fits (downLabels ([] : List (TangleEnd κ))) (upLabels [])
      ((⟨0, 1⟩ : Σ n, BraidGroup n), f) :=
    ⟨le_rfl, rfl, rfl, fun q _ hq => absurd hq q.not_lt_zero⟩
  have hb := Fits.eval hs hx
  simpa only [evalLabelled_append, downLabels_nil, List.length_nil] using
    (labelEquiv_evalLabelled_move m l r hw hw' hb).evalLabelled ha (Fits.eval hw hb)

/-- Isotopic plain coloured closed diagrams have equivalent labelled braids. -/
theorem labelEquiv_evalLabelled_of_plainIsotopic (h : PlainIsotopic [] [] w v) (f : ℕ → κ) :
    LabelEquiv 0 (evalLabelled w (⟨0, 1⟩, f)) (evalLabelled v (⟨0, 1⟩, f)) := by
  obtain ⟨p, p', e⟩ := h
  suffices ∀ d d' : SlicedTangle κ (NoCoupon κ) [] [], LocallyEquivalent PlainMove d d' →
      LabelEquiv 0 (evalLabelled d.slices (⟨0, 1⟩, f)) (evalLabelled d'.slices (⟨0, 1⟩, f)) from
    this _ _ e
  intro d d' e
  induction e with
  | rel a b h => exact labelEquiv_evalLabelled_step h f
  | refl a => exact .refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

end Canon.TracedBraid
