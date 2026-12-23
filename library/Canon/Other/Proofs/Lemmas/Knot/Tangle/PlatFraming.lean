import Canon.Other.Proofs.Lemmas.Braid.Word.ShiftPerm
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PlatClosure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SelfWrithe

/-!
# Framings of plats of pure braids

On any coloured line a pure braid crosses each colour with itself an even number of times. Full
twists under maxima are absorbed without framing and change these numbers by any even numbers, so
the self-writhes of a plat of a pure braid can all be made zero.

## Main results

* `Canon.SlicedTangle.even_selfWrithe_braidSlices`
* `Canon.BottomTangleDiagram.exists_absorbed_twists`
-/

namespace Canon

namespace SlicedTangle

variable {κ : Type} {n : ℕ}

/-- A place inside a list splits it there. -/
theorem exists_eq_append_pair {α : Type*} : ∀ (s : List α) (i : ℕ), i + 1 < s.length →
    ∃ l a b r, l.length = i ∧ s = l ++ a :: b :: r
  | [], i, h => by simp at h
  | [_], i, h => by simp at h
  | a :: b :: r, 0, _ => ⟨[], a, b, r, rfl, rfl⟩
  | x :: y :: s, i + 1, h => by
    obtain ⟨l, a, b, r, h₁, h₂⟩ := exists_eq_append_pair (y :: s) i (by simpa using h)
    exact ⟨x :: l, a, b, r, by simp [h₁], by simp [h₂]⟩

/-- The parity of the inversions of a list. -/
def inversionParity : List ℕ → ℤ
  | [] => 0
  | a :: r => r.countP (· < a) + inversionParity r

theorem even_inversionParity_swap {a b : ℕ} (h : a ≠ b) : ∀ l r : List ℕ,
    ¬ Even (inversionParity (l ++ a :: b :: r) + inversionParity (l ++ b :: a :: r))
  | [], r => by
    rw [Int.not_even_iff_odd]
    simp only [List.nil_append, inversionParity, List.countP_cons]
    rcases Nat.lt_or_gt_of_ne h with h | h <;>
      simp only [decide_eq_true_eq, h, if_true, not_lt.2 h.le, if_false] <;>
      exact ⟨(r.countP (· < a) : ℤ) + r.countP (· < b) + inversionParity r, by push_cast; ring⟩
  | x :: l, r => by
    have hp : ((l ++ a :: b :: r).countP (· < x) : ℤ) = (l ++ b :: a :: r).countP (· < x) := by
      exact_mod_cast ((List.Perm.append_left l (List.Perm.swap b a r)).countP_eq _)
    have := even_inversionParity_swap h l r
    simp only [List.cons_append, inversionParity, hp]
    rw [show ((l ++ b :: a :: r).countP (· < x) : ℤ) + inversionParity (l ++ a :: b :: r) +
        (((l ++ b :: a :: r).countP (· < x) : ℤ) + inversionParity (l ++ b :: a :: r)) =
        2 * ((l ++ b :: a :: r).countP (· < x) : ℤ) +
          (inversionParity (l ++ a :: b :: r) + inversionParity (l ++ b :: a :: r)) by ring,
      Int.even_add]
    simpa using this

variable [DecidableEq κ]

theorem selfWrithe_singleton_crossing (k : κ) (l r : List (TangleEnd κ)) (a b : TangleEnd κ)
    (o : Bool) : selfWrithe k [(⟨l, .crossing a b o, r⟩ : Slice κ (NoCoupon κ))] =
      if a.1 = k ∧ b.1 = k then (if crossingIsPositive a b o then 1 else -1) else 0 := by
  rcases eq_or_ne a.1 b.1 with h | h
  · cases hp : crossingIsPositive a b o <;> by_cases hk : b.1 = k <;>
      simp [selfWrithe, selfWeight, Slice.selfFactor, colourWeight, h, hp, hk]
  · have hk : ¬(a.1 = k ∧ b.1 = k) := fun h' => h (h'.1.trans h'.2.symm)
    simp [selfWrithe, selfWeight, Slice.selfFactor, h, hk]

/-- The places of the colour `k` on a line of numbered ends, in order. -/
def colourPlaces (k : κ) (t : List (TangleEnd (κ × ℕ))) : List ℕ :=
  (t.filter fun e => decide (e.1.1 = k)).map fun e => e.1.2

theorem nodup_colourPlaces_swap {k : κ} {l r : List (TangleEnd (κ × ℕ))} {a b : TangleEnd (κ × ℕ)}
    (h : (colourPlaces k (l ++ a :: b :: r)).Nodup) :
    (colourPlaces k (l ++ b :: a :: r)).Nodup :=
  (((List.Perm.append_left l (List.Perm.swap a b r)).filter _).map _).nodup_iff.2 h

theorem braidSlices_parity (k : κ) (s : List (TangleEnd (κ × ℕ))) (hs : s.length = n)
    (hd : (colourPlaces k s).Nodup) : ∀ w : BraidWord n,
    (colourPlaces k (braidEnds s w)).Nodup ∧
      Even (selfWrithe k (braidSlices (s.map (Prod.map Prod.fst _root_.id)) w) +
        (inversionParity (colourPlaces k (braidEnds s w)) + inversionParity (colourPlaces k s)))
  | [] => ⟨hd, by simp [braidEnds, braidSlices, selfWrithe, selfWeight]⟩
  | l :: w => by
    obtain ⟨hn, he⟩ := braidSlices_parity k s hs hd w
    obtain ⟨L, a, b, R, hL, h₁⟩ := exists_eq_append_pair (braidEnds s w) l.1
      (by rw [length_braidEnds, hs]; omega)
    have h₂ : braidEnds s (l :: w) = L ++ b :: a :: R := by
      have := swapAt_append_left L (a :: b :: R) 0
      simp only [Nat.add_zero, hL] at this
      simpa [braidEnds, h₁, swapAt] using this
    set F : TangleEnd (κ × ℕ) → TangleEnd κ := Prod.map Prod.fst _root_.id
    have h₃ : crossingAt (Coupon := NoCoupon κ) (braidEnds (s.map F) w) l.1 l.2 =
        [⟨L.map F, .crossing (F a) (F b) l.2, R.map F⟩] := by
      have := crossingAt_append_left (Coupon := NoCoupon κ) (L.map F) ((a :: b :: R).map F) 0 l.2
      rw [List.length_map, Nat.add_zero, hL] at this
      rw [BottomTangleDiagram.map_braidEnds_ends, h₁, List.map_append, this]
      simp [crossingAt, Slice.whisker]
    rw [h₁] at hn he
    refine ⟨h₂ ▸ nodup_colourPlaces_swap hn, ?_⟩
    rw [braidSlices, selfWrithe_append, h₃, selfWrithe_singleton_crossing, h₂]
    by_cases hab : a.1.1 = k ∧ b.1.1 = k
    · have hne : a.1.2 ≠ b.1.2 := by
        simp only [colourPlaces, List.filter_append, List.filter_cons, hab.1, hab.2, decide_true,
          if_true, List.map_append, List.map_cons] at hn
        have := (List.nodup_append.1 hn).2.1
        simp only [List.nodup_cons, List.mem_cons, not_or] at this
        exact this.1.1
      have key := even_inversionParity_swap hne (colourPlaces k L) (colourPlaces k R)
      have e₁ : colourPlaces k (L ++ a :: b :: R) =
          colourPlaces k L ++ a.1.2 :: b.1.2 :: colourPlaces k R := by
        simp [colourPlaces, hab]
      have e₂ : colourPlaces k (L ++ b :: a :: R) =
          colourPlaces k L ++ b.1.2 :: a.1.2 :: colourPlaces k R := by
        simp [colourPlaces, hab]
      rw [e₁] at he
      rw [e₂, if_pos (by exact hab)]
      split_ifs <;> simp only [Int.even_add, Int.not_even_one, even_neg] at he key ⊢ <;>
        tauto
    · have e : colourPlaces k (L ++ b :: a :: R) = colourPlaces k (L ++ a :: b :: R) := by
        by_cases h' : a.1.1 = k <;> by_cases h'' : b.1.1 = k <;>
          simp_all [colourPlaces]
      rw [if_neg (by exact hab), e, add_zero]
      exact he

/-- **A pure braid crosses each colour with itself an even number of times.** -/
theorem even_selfWrithe_braidSlices (k : κ) (s : List (TangleEnd κ)) (hs : s.length = n)
    {w : BraidWord n} (hw : BraidGroup.ofWord w ∈ BraidGroup.pureBraidGroup n) :
    Even (selfWrithe k (braidSlices s w)) := by
  let s' : List (TangleEnd (κ × ℕ)) := s.mapIdx fun i e => ((e.1, i), e.2)
  have hlen : s'.length = n := by simp [s', hs]
  have hd : (colourPlaces k s').Nodup := by
    have : (s'.map fun e => e.1.2) = List.range s.length :=
      List.ext_getElem (by simp [s']) fun i h₁ h₂ => by simp [s']
    refine List.Nodup.sublist (List.filter_sublist.map _) ?_
    rw [this]
    exact List.nodup_range
  have hmap : s'.map (Prod.map Prod.fst _root_.id) = s :=
    List.ext_getElem (by simp [s']) fun i h₁ h₂ => by simp [s']
  obtain ⟨-, he⟩ := braidSlices_parity k s' hlen hd w
  rw [hmap, braidEnds_of_pure hlen hw] at he
  simpa [Int.even_add] using he

end SlicedTangle

namespace BottomTangleDiagram

open SlicedTangle hiding pairEnds

variable {κ : Type} [DecidableEq κ]

/-- A word twice round a pair, `m` times. -/
def pairTwists (o : Bool) : ℕ → BraidWord 2
  | 0 => []
  | m + 1 => [(⟨0, by omega⟩, o), (⟨0, by omega⟩, o)] ++ pairTwists o m

theorem pairTwists_spec (a : κ) (o : Bool) : ∀ m : ℕ,
    BraidGroup.ofWord (pairTwists o m) ∈ BraidGroup.pureBraidGroup 2 ∧
      PlainIsotopic [(a, false), (a, true)] []
        (braidSlices [(a, false), (a, true)] (pairTwists o m) ++ [⟨[], .cap (a, false), []⟩])
        [⟨[], .cap (a, false), []⟩] ∧
      ∀ k, selfWrithe k (braidSlices [(a, false), (a, true)] (pairTwists o m)) =
        if a = k then (if o then -2 else 2) * (m : ℤ) else 0
  | 0 => ⟨one_mem _, .refl ⟨rfl, rfl⟩, fun k => by
      simp [pairTwists, braidSlices, selfWrithe, selfWeight]⟩
  | m + 1 => by
    obtain ⟨hp, hi, hs⟩ := pairTwists_spec a o m
    have hx : BraidGroup.ofWord ([(⟨0, by omega⟩, o), (⟨0, by omega⟩, o)] : BraidWord 2) ∈
        BraidGroup.pureBraidGroup 2 := by
      refine MonoidHom.mem_ker.2 ?_
      cases o <;> simp [BraidGroup.ofWord, Equiv.swap_mul_self]
    have hl : braidEnds [(a, false), (a, true)] (pairTwists o m) = [(a, false), (a, true)] :=
      braidEnds_of_pure rfl hp
    have e : braidSlices (Coupon := NoCoupon κ) [(a, false), (a, true)] (pairTwists o (m + 1)) =
        braidSlices [(a, false), (a, true)] (pairTwists o m) ++
          [⟨[], .crossing (a, false) (a, true) o, []⟩,
            ⟨[], .crossing (a, true) (a, false) o, []⟩] := by
      rw [pairTwists, braidSlices_append, hl]
      rfl
    have c₁ : PlainIsotopic [(a, false), (a, true)] []
        [⟨[], .crossing (a, false) (a, true) o, []⟩,
          ⟨[], .crossing (a, true) (a, false) o, []⟩, ⟨[], .cap (a, false), []⟩]
        [⟨[], .cap (a, false), []⟩] :=
      ((PlainIsotopic.refl (w := [⟨[], .crossing (a, false) (a, true) o, []⟩])
        (t := [(a, true), (a, false)]) ⟨rfl, rfl⟩).append
          (CodeValue.plainIsotopic_crossing_cap (a, false) o)).trans
        (CodeValue.plainIsotopic_crossing_cap (a, true) o)
    have pm : IsPath (Coupon := NoCoupon κ) [(a, false), (a, true)]
        (braidSlices [(a, false), (a, true)] (pairTwists o m)) [(a, false), (a, true)] := by
      simpa [hl] using isPath_braidSlices (Coupon := NoCoupon κ) [(a, false), (a, true)]
        (pairTwists o m)
    refine ⟨by rw [pairTwists, BraidGroup.ofWord_append]; exact mul_mem hx hp, ?_, fun k => ?_⟩
    · rw [e, List.append_assoc]
      exact ((PlainIsotopic.refl pm).append c₁).trans hi
    · rw [e, selfWrithe_append, hs, ← List.singleton_append, selfWrithe_append,
        selfWrithe_singleton_crossing, selfWrithe_singleton_crossing]
      cases o <;> simp [crossingIsPositive] <;> split_ifs <;> ring

/-- **Full twists under the maxima**: on each pair they are absorbed without framing and change
the self-writhe of its colour by any even number. -/
theorem exists_absorbed_twists {M : ℕ} (c : Fin M → κ) (z : Fin M → ℤ) :
    ∃ t : BraidWord (2 * M), BraidGroup.ofWord t ∈ BraidGroup.pureBraidGroup (2 * M) ∧
      PlainIsotopic (pairEnds c) []
        (braidSlices (pairEnds c) t ++ colouredCaps c) (colouredCaps c) ∧
      ∀ k, selfWrithe k (braidSlices (pairEnds c) t) = ∑ i, if c i = k then 2 * z i else 0 := by
  induction M with
  | zero => exact ⟨[], one_mem _, .refl (isPath_colouredCaps c), fun k => by
      simp [braidSlices, selfWrithe, selfWeight]⟩
  | succ M ih =>
    obtain ⟨t, ht, hi, hs⟩ := ih (fun i => c i.succ) fun i => z i.succ
    obtain ⟨hT, iT, sT⟩ := pairTwists_spec (c 0) (decide (z 0 < 0)) (z 0).natAbs
    set r := pairEnds fun i => c i.succ
    set D : List (TangleEnd κ) := ([(c 0, false), (c 0, true)])
    have hr : r.length = 2 * M := length_pairEnds _
    have h₀ : ([] : List (TangleEnd κ)).length + 2 ≤ 2 * (M + 1) := by simp
    have h₁ : D.length + 2 * M ≤ 2 * (M + 1) := by simp [D]; omega
    have hline : pairEnds c = D ++ (r ++ []) := by simp [D, r, pairEnds]
    have e₁ := braidSlices_shiftWord (Coupon := NoCoupon κ) (l := []) (r := r)
      (show D.length = 2 from rfl) h₀ (pairTwists (decide (z 0 < 0)) (z 0).natAbs)
    have e₁' := braidEnds_shiftWord (l := []) (r := r) (show D.length = 2 from rfl) h₀
      (pairTwists (decide (z 0 < 0)) (z 0).natAbs)
    have e₂ := braidSlices_shiftWord (Coupon := NoCoupon κ) (l := D) (r := []) hr h₁ t
    rw [braidEnds_of_pure (show D.length = 2 from rfl) hT] at e₁'
    simp only [List.nil_append, List.append_nil, List.length_nil] at e₁ e₁' e₂
    have hline' : pairEnds c = D ++ r := by simpa using hline
    refine ⟨shiftWord D.length h₁ t ++ shiftWord 0 (by omega)
      (pairTwists (decide (z 0 < 0)) (z 0).natAbs), ?_, ?_, fun k => ?_⟩
    · simpa [ofWord_shiftWord] using mul_mem (BraidGroup.shift_mem_pureBraidGroup _ ht)
        (BraidGroup.shift_mem_pureBraidGroup _ hT)
    · have pT : IsPath (Coupon := NoCoupon κ) D (braidSlices D
          (pairTwists (decide (z 0 < 0)) (z 0).natAbs)) D := by
        simpa [braidEnds_of_pure (show D.length = 2 from rfl) hT] using
          isPath_braidSlices (Coupon := NoCoupon κ) D
            (pairTwists (decide (z 0 < 0)) (z 0).natAbs)
      have pC := isPath_colouredCaps fun i => c i.succ
      have pD : IsPath (Coupon := NoCoupon κ) D [⟨[], .cap (c 0, false), []⟩] [] := ⟨rfl, rfl⟩
      have pT' : IsPath (D ++ r) ((braidSlices (Coupon := NoCoupon κ) D
          (pairTwists (decide (z 0 < 0)) (z 0).natAbs)).map (Slice.whisker · [] r)) (D ++ r) := by
        simpa using pT.whisker [] r
      have pC' : IsPath (D ++ r)
          ((colouredCaps fun i => c i.succ).map (Slice.whisker · D [])) D := by
        simpa using pC.whisker D []
      have a₁ := (PlainIsotopic.refl pT').append
        (((hi.whisker D []).cast (s' := D ++ r) (t' := D) (by simp [r]) (by simp)).append
          (.refl pD))
      have a₂ := ((wordIsotopic_comm pT pC []).appendRight (by simpa using pD)).plain
      have a₃ := (PlainIsotopic.refl pC').append iT
      rw [hline', braidSlices_append, e₁', e₁, e₂, show colouredCaps c =
        (colouredCaps fun i => c i.succ).map (Slice.whisker · D []) ++
          [⟨[], .cap (c 0, false), []⟩] from rfl]
      simp only [List.map_append, List.nil_append, List.append_nil, List.append_assoc,
        map_whisker_nil] at a₁ a₂ a₃ ⊢
      exact a₁.trans (a₂.trans a₃)
    · rw [hline', braidSlices_append, e₁', e₁, e₂, selfWrithe_append, selfWrithe_whisker,
        selfWrithe_whisker, sT, hs, Fin.sum_univ_succ]
      refine congrArg (· + _) ?_
      by_cases hk : c 0 = k <;> simp [hk]
      split_ifs with hz
      · rw [abs_of_neg hz]; ring
      · rw [abs_of_nonneg (not_lt.1 hz)]

end BottomTangleDiagram

end Canon
