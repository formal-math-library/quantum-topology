import Canon.Other.Proofs.Lemmas.Braid.Closure.WordSide
import Canon.Other.Proofs.Lemmas.Braid.Traced.ClosureValue
import Canon.Other.Proofs.Lemmas.Braid.Traced.LabelledMoves
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureColours
import Canon.Other.Proofs.Lemmas.Knot.Tangle.RoundClosureCode

/-!
# The labelled traced braid of a coloured closed-up word

A coloured word on upward strands, read from the other side and closed up on its right, has as
labelled traced braid the braid of the word with the colours at its tops.

## Main statements

* `Canon.TracedBraid.halfTwist_mul_gen`: the half twist mirrors the generators.
* `Canon.TracedBraid.labelEquiv_evalLabelled_closeUp`
-/

namespace Canon.TracedBraid

open BraidGroup SlicedTangle

variable {n N : ℕ} {κ : Type}

theorem halfTwist_mul_gen : ∀ {n i : ℕ}, i + 1 < n →
    halfTwist n * gen n i = gen n (n - 2 - i) * halfTwist n
  | m + 1, i + 1, h => by
    rw [halfTwist, mul_assoc, path_mul_gen (Nat.zero_le i) (by omega) (Nat.lt_succ_self m),
      ← mul_assoc, ← widen_gen (show i + 1 < m by omega), ← map_mul,
      halfTwist_mul_gen (show i + 1 < m by omega), map_mul,
      widen_gen (show m - 2 - i + 1 < m by omega),
      mul_assoc, show m + 1 - 2 - (i + 1) = m - 2 - i by omega]
  | m + 2, 0, _ => by
    have h₁ := path_mul_path_succ (a := 0) (c := 0) le_rfl (Nat.succ_pos m)
      (Nat.lt_succ_self (m + 1))
    simp only [Nat.succ_eq_add_one, Nat.zero_add, Nat.add_sub_cancel] at h₁
    have h₂ : path (m + 2) 1 (m + 1) * gen (m + 2) 0 = path (m + 2) 0 (m + 1) := by
      rw [← path_mul_path_of_le (Nat.zero_le 1) (show 1 ≤ m + 1 by omega), path_succ le_rfl,
        path_self, mul_one]
    have h₃ : Commute (gen (m + 2) m) (widen (widen (halfTwist m))) := by
      induction halfTwist m using induction_gen with
      | one => simp
      | gen_mul j β hj ih =>
        simp only [map_mul, widen_gen hj, widen_gen (show j + 1 < m + 1 by omega)]
        exact (commute_gen (Or.inr (by omega))).mul_right ih
      | inv_gen_mul j β hj ih =>
        simp only [map_mul, map_inv, widen_gen hj, widen_gen (show j + 1 < m + 1 by omega)]
        exact (commute_gen (Or.inr (by omega))).inv_right.mul_right ih
    simp only [halfTwist, map_mul, widen_path (Or.inl (Nat.lt_succ_self m)), Nat.add_sub_cancel,
      Nat.sub_zero]
    calc widen (widen (halfTwist m)) * path (m + 2) 0 m * path (m + 2) 0 (m + 1) *
          gen (m + 2) 0
        = widen (widen (halfTwist m)) *
            (path (m + 2) 0 (m + 1) * (path (m + 2) 1 (m + 1) * gen (m + 2) 0)) := by
          simp only [mul_assoc]
          rw [← mul_assoc (path (m + 2) 0 m), ← h₁]
          simp only [mul_assoc]
      _ = widen (widen (halfTwist m)) *
            (gen (m + 2) m * (path (m + 2) 0 m * path (m + 2) 0 (m + 1))) := by
          rw [h₂, ← mul_assoc (gen _ _), ← path_succ (Nat.zero_le m)]
      _ = _ := by rw [← mul_assoc, ← h₃.eq]; simp only [mul_assoc]

/-- The half twist carries a word to the one in the mirrored places. -/
theorem ofWord_map_rev (w : BraidWord (n + 1)) :
    ofWord (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) =
      halfTwist (n + 1) * ofWord w * (halfTwist (n + 1))⁻¹ := by
  induction w with
  | nil => simp [ofWord]
  | cons a w ih =>
    obtain ⟨e, o⟩ := a
    have he : (e : ℕ) + 1 < n + 1 := by have := e.isLt; omega
    have h : halfTwist (n + 1) * σ e * (halfTwist (n + 1))⁻¹ = σ e.rev := by
      have hr : (e.rev : ℕ) + 1 < n + 1 := by have := e.rev.isLt; omega
      rw [show σ e = gen (n + 1) e from (gen_of_lt he).symm,
        show σ e.rev = gen (n + 1) e.rev from (gen_of_lt hr).symm, halfTwist_mul_gen he,
        mul_inv_cancel_right, Fin.val_rev]
      congr 1
      omega
    rw [List.map_cons, ofWord_cons, ofWord_cons, ih]
    cases o <;> simp [← h, mul_assoc]

theorem eval_cupsWord_up (k : ℕ) :
    eval (cupsWord (List.replicate k ((), true))) ⟨0, 1⟩ = ⟨k, (halfTwist k)⁻¹⟩ := by
  induction k with
  | zero => simp [cupsWord, eval, halfTwist]
  | succ k ih =>
    have hd : dualEnds (List.replicate k (((), true) : TangleEnd Unit)) =
        List.replicate k ((), false) := by simp [dualEnds, TangleEnd.flip]
    rw [List.replicate_succ', cupsWord_append, eval_append, ih, hd]
    simp only [cupsWord, List.map_cons, List.map_nil, Slice.whisker, List.append_nil, eval,
      evalSlice, downs_replicate, ups_replicate, downCount, upCount, cond_true, mul_one, mul_zero]
    simp only [cup, path_self, one_mul, shift_eq_conj, map_inv, halfTwist, mul_inv_rev]
    refine congrArg (Sigma.mk _) ?_
    group

theorem eval_wordSlices_up (w : BraidWord (n + 1)) (β : BraidGroup (n + 1)) :
    eval ((BraidWord.wordSlices (fun _ : Fin (n + 1) => ()) w).map
      (Slice.whisker · [] (List.replicate (n + 1) ((), false)))) ⟨n + 1, β⟩ =
      ⟨n + 1, β * ofWord w⟩ := by
  induction w generalizing β with
  | nil =>
    rw [BraidWord.wordSlices_nil]
    simp [eval, ofWord]
  | cons a w ih =>
    obtain ⟨e, o⟩ := a
    have he := e.isLt
    have hs : evalSlice ((BraidWord.letterSlice (Coupon := NoCoupon Unit)
        (fun _ : Fin (n + 1) => ()) (e, o)).whisker [] (List.replicate (n + 1) ((), false)))
        ⟨n + 1, β⟩ = ⟨n + 1, β * letter (n + 1) e o⟩ := by
      simp [BraidWord.letterSlice, evalSlice, crossing, below, Slice.whisker,
          BraidWord.upEnds_const,
        List.take_replicate, ups_replicate, upCount, show min (e : ℕ) (n + 1) = e by omega]
    have hcol : BraidWord.coloursAbove (fun _ : Fin (n + 1) => ()) e = fun _ => () := rfl
    rw [BraidWord.wordSlices_cons, hcol, List.map_cons, eval, hs, ih, ofWord_cons, mul_assoc,
      letter, gen_of_lt (show (e : ℕ) + 1 < n + 1 by omega)]

theorem inclusion_halfTwist_congr {k m : ℕ} (γ : BraidGroup N) (hk : k ≤ N) (hm : m ≤ N)
    (h : k = m) :
    γ * inclusion hk (halfTwist k) = γ * inclusion hm (halfTwist m) := by
  subst h
  rfl

/-- Nested maxima over upward strands conjugate the half twist of their strands away. -/
theorem labelEquiv_evalLabelled_capsWord : ∀ (s : List (TangleEnd κ)),
    (∀ a ∈ s, a.2 = true) → ∀ (hN : s.length ≤ N) (γ : BraidGroup N) (g : ℕ → κ),
      LabelEquiv 0 (evalLabelled (capsWord s) (⟨N, γ⟩, g))
        (⟨N, γ * inclusion hN (halfTwist s.length)⟩, g) := by
  intro s
  induction s using List.reverseRecOn with
  | nil => exact fun _ hN γ g => .mk_congr (by simp [halfTwist]) fun _ _ => rfl
  | append_singleton s a ih =>
    intro hup hN γ g
    obtain ⟨c, o⟩ := a
    obtain rfl : o = true := hup (c, o) (by simp)
    have hup' : ∀ b ∈ s, b.2 = true := fun b hb => hup b (List.mem_append_left _ hb)
    simp only [List.length_append, List.length_singleton] at hN ⊢
    have hd : downLabels s = [] := by
      simp only [downLabels, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      exact fun b hb => by simp [hup' b hb]
    have hu : (upLabels s).length = s.length := by
      rw [upLabels, List.filter_eq_self.2 fun b hb => hup' b hb, List.length_map]
    have hdd : (downLabels (dualEnds s)).length = s.length := by
      rw [downLabels, List.filter_eq_self.2 ?_, List.length_map, dualEnds, List.length_reverse,
        List.length_map]
      intro b hb
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hb)
      simp [TangleEnd.flip, hup' b' hb']
    rw [capsWord_append, evalLabelled_append]
    simp only [capsWord, List.map_nil, List.nil_append, List.map_cons, Slice.whisker,
      List.append_nil, evalLabelled, evalSliceLabelled, Slice.src, Generator.src, TangleEnd.flip,
      downLabels_append, downLabels_cons, hd, Bool.not_true, if_true,
      Bool.false_eq_true, if_false, List.cons_append, List.length_cons, List.length_nil, hdd, hu]
    refine (ih hup' (by omega) _ _).trans (LabelEquiv.trans ?_
      (labelEquiv_path_conj (le_refl 0) s.length
        (⟨N, γ * inclusion hN (halfTwist (s.length + 1))⟩, g)) |>.trans
          (.mk_congr (inclusion_halfTwist_congr _ _ _ (by simp)) fun _ _ => rfl))
    refine .mk_congr ?_ fun x _ => ?_
    · simp only [Nat.add_sub_cancel, path_self, inv_one, mul_one, halfTwist,
        map_mul, inclusion_widen hN (show s.length ≤ N by omega),
        inclusion_path hN (Or.inl (Nat.lt_succ_self s.length))]
      group
    · simp

open BraidWord in
/-- A closed-up coloured word has as labelled traced braid its braid, coloured at the tops. -/
theorem labelEquiv_evalLabelled_closeUp (w : BraidWord (n + 1)) (f : Fin (n + 1) → κ)
    (hc : topColours (f ∘ Fin.rev) (w.map (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) =
      f ∘ Fin.rev) {g : ℕ → κ} (hg : ∀ p : Fin (n + 1), g p = f p) :
    LabelEquiv 0 (evalLabelled (closeUp (cutClosure (Coupon := NoCoupon κ) (f ∘ Fin.rev)
      (w.map (Prod.map Fin.rev _root_.id)) hc)).slices (⟨0, 1⟩, g)) (⟨n + 1, ofWord w⟩, g) := by
  set c := f ∘ Fin.rev with hcdef
  set v : BraidWord (n + 1) := w.map (Prod.map Fin.rev _root_.id)
  have hS : upEnds c = List.ofFn fun q => (c q, true) := upEnds_eq_ofFn c
  have hes : eraseEnds (upEnds c) = List.replicate (n + 1) ((), true) :=
    (map_upEnds (fun _ => ()) c).trans (upEnds_const () _)
  rw [slices_closeUp_cutClosure]
  simp only [Slice.whisker_nil, List.map_id']
  set P := cupsWord (upEnds c) ++ (wordSlices (Coupon := NoCoupon κ) c v).map
    (Slice.whisker · [] (dualEnds (upEnds c))) with hP
  rw [← List.append_assoc, ← hP, evalLabelled_append]
  have hpath : IsPath [] P (upEnds c ++ dualEnds (upEnds c)) := by
    have h := (isPath_wordSlices (Coupon := NoCoupon κ) c v).whisker [] (dualEnds (upEnds c))
    rw [hc] at h
    exact (isPath_cupsWord _).append (by simpa using h)
  have hx : Fits (downLabels ([] : List (TangleEnd κ))) (upLabels [])
      ((⟨0, 1⟩ : Σ n, BraidGroup n), g) :=
    ⟨le_rfl, rfl, rfl, fun q _ hq => absurd hq q.not_lt_zero⟩
  have hfit := Fits.eval hpath hx
  have hval : (evalLabelled P (⟨0, 1⟩, g)).1 =
      ⟨n + 1, (halfTwist (n + 1))⁻¹ * ofWord v⟩ := by
    have e₁ : eraseWord (cupsWord (upEnds c)) =
        cupsWord (List.replicate (n + 1) ((), true)) := by
      rw [eraseWord, BraidWord.colourStrands_cupsWord, ← hes]
    have e₂ : eraseWord (wordSlices (Coupon := NoCoupon κ) c v) =
        wordSlices (fun _ : Fin (n + 1) => ()) v := colourStrands_wordSlices _ v c
    rw [evalLabelled_fst, eraseWord, hP, List.map_append, ← eraseWord, ← eraseWord,
      eraseWord_whisker, e₁, e₂, eval_append, eval_cupsWord_up,
      show eraseEnds (dualEnds (upEnds c)) = List.replicate (n + 1) ((), false) by
        rw [eraseEnds, dualEnds, List.map_reverse, List.map_map, hS]
        rw [List.map_ofFn, List.reverse_eq_iff, List.reverse_replicate]
        exact List.ofFn_const (n + 1) (((), false) : TangleEnd Unit),
      show eraseEnds ([] : List (TangleEnd κ)) = [] from rfl, eval_wordSlices_up]
  have hD : downLabels (upEnds c ++ dualEnds (upEnds c)) = List.ofFn f := by
    have h₁ : downLabels (upEnds c) = [] := by simp [downLabels, hS]
    have h₂ : (dualEnds (upEnds c)).filter (fun a => !a.2) = dualEnds (upEnds c) := by
      simp [List.filter_eq_self, dualEnds, hS, TangleEnd.flip]
    rw [downLabels_append, h₁, downLabels, h₂, dualEnds, hS, List.map_reverse, List.map_map,
      List.map_ofFn, List.nil_append]
    refine List.ext_getElem (by simp) fun q h h' => ?_
    simp only [List.getElem_reverse, List.getElem_ofFn, Function.comp_apply, hcdef,
      TangleEnd.flip]
    congr 1
    ext
    simp at h ⊢
    omega
  have hlab : ∀ q < n + 1, (evalLabelled P (⟨0, 1⟩, g)).2 q = g q := by
    have h := hfit.top
    rw [hD, List.length_ofFn] at h
    intro q hq
    have := List.getElem_of_eq h (i := q) (by simpa using hq)
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn] at this
    exact this.trans (hg ⟨q, hq⟩).symm
  generalize hy : evalLabelled P (⟨0, 1⟩, g) = y at hval hlab
  obtain ⟨y, g'⟩ := y
  subst hval
  refine (labelEquiv_evalLabelled_capsWord (upEnds c) (by simp [hS]) (by simp [hS]) _ g').trans
    (.mk_congr ?_ hlab)
  have hl : (upEnds c).length = n + 1 := by simp [hS]
  have hi : ∀ {k : ℕ} (hk : k = n + 1),
      inclusion hk.le (halfTwist k) = (halfTwist (n + 1) : BraidGroup (n + 1)) := by
    rintro k rfl
    exact inclusion_le_refl _ _
  rw [hi hl, ofWord_map_rev]
  group

end Canon.TracedBraid
