/-
Closed sliced words with two maxima as plats on four strands.
-/
import Canon.Bridge.Proofs.Knot.MorseWord.Realisation
import Canon.Bridge.Proofs.Montesinos.TangleWords
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.PlatForm

/-!
# Plats with the maxima counted

A sliced word is isotopic to minima under pairs of ends, a braid, and maxima over pairs of ends,
with as many maxima as the word has.  So a closed word with at most two maxima that is not empty
is isotopic to a braid of four strands on two minima, closed up by two maxima.

## Main results

* `Published3.Links.TwoBridge.hasPlatForm_countP`: the plat of a word.
* `Published3.Links.TwoBridge.exists_plainIsotopic_closeWord`: closed words with two maxima.
-/

namespace Published3.Links.TwoBridge

open Canon Canon.SlicedTangle
open CodeValue (Word)

variable {s t u : List (TangleEnd Unit)} {v v' : Word} {m n : ℕ}

/-- Up to isotopy the word is minima over pairs on the left, a braiding, and `n` maxima over pairs
on the right. -/
def HasPlatForm (s t : List (TangleEnd Unit)) (v : Word) (n : ℕ) : Prop :=
  ∃ (ds es : List (TangleEnd Unit)) (g : Word), es.length = n ∧
    IsBraiding (pairEnds ds ++ s) (t ++ pairEnds es) g ∧
      PlainIsotopic s t v ((pairCups ds).map (Slice.whisker · [] s) ++
        (g ++ (pairCaps es).map (Slice.whisker · t [])))

theorem HasPlatForm.append (hv : HasPlatForm s t v m) (hv' : HasPlatForm t u v' n) :
    HasPlatForm s u (v ++ v') (m + n) := by
  obtain ⟨ds, es, g, rfl, hg, i⟩ := hv
  obtain ⟨ds', es', g', rfl, hg', i'⟩ := hv'
  refine ⟨ds' ++ ds, es' ++ es, g.map (Slice.whisker · (pairEnds ds') []) ++
    g'.map (Slice.whisker · [] (pairEnds es)), by simp [add_comm], ?_, ?_⟩
  · have h₁ := hg.whisker (pairEnds ds') []
    have h₂ := hg'.whisker [] (pairEnds es)
    simp only [pairEnds_append, List.nil_append, List.append_nil, List.append_assoc] at h₁ h₂ ⊢
    exact h₁.append h₂
  have c₁ := (wordIsotopic_comm (isPath_pairCups ds') (isPath_pairCaps es) t).symm.plain
  have c₂ := (wordIsotopic_comm (isPath_pairCups ds') hg.isPath []).symm.plain
  have c₃ := (wordIsotopic_comm hg'.isPath (isPath_pairCaps es) []).symm.plain
  have pA := (isPath_pairCups ds).whisker [] s
  have pE := (isPath_pairCaps es').whisker u []
  have pB := (isPath_pairCaps es).whisker (pairEnds ds' ++ t) []
  have pC := (isPath_pairCups ds').whisker [] (pairEnds ds ++ s)
  have pG := hg.isPath.whisker (pairEnds ds') []
  simp only [List.nil_append, List.append_nil, List.append_assoc, map_whisker_nil]
    at c₁ c₂ c₃ pA pB pC pE pG
  have h₁ := (((PlainIsotopic.refl pA).append (.refl hg.isPath)).append c₁).append
    ((PlainIsotopic.refl hg'.isPath).append (.refl pE))
  have h₂ := ((PlainIsotopic.refl pA).append c₂).append
    ((PlainIsotopic.refl pB).append ((PlainIsotopic.refl hg'.isPath).append (.refl pE)))
  have h₃ := (((PlainIsotopic.refl pA).append (.refl pC)).append (.refl pG)).append
    (c₃.append (.refl pE))
  have h₀ := i.append i'
  simp only [pairCups_append, pairCaps_append, List.map_append, List.map_map, Function.comp_def,
    Slice.whisker_whisker, List.append_nil, List.append_assoc] at h₀ h₁ h₂ h₃ ⊢
  exact h₀.trans (h₁.trans (h₂.trans h₃))

theorem hasPlatForm_slice : ∀ x : Slice Unit (NoCoupon Unit),
    HasPlatForm x.src x.tgt [x] ([x].countP isCapSlice)
  | ⟨l, .crossing a b o, r⟩ => by
    refine ⟨[], [], [⟨l, .crossing a b o, r⟩], rfl, ?_, ?_⟩
    · simpa [pairEnds, Slice.src, Slice.tgt, Generator.src, Generator.tgt, Slice.whisker] using
        (isBraiding_crossing a b o).whisker l r
    · simpa [pairCups, pairCaps] using PlainIsotopic.refl (s := (⟨l, .crossing a b o, r⟩ :
        Slice Unit (NoCoupon Unit)).src) (w := [⟨l, .crossing a b o, r⟩]) ⟨rfl, rfl⟩
  | ⟨l, .cup a, r⟩ => by
    refine ⟨[a.flip], [], (braidWord true [a, a.flip] l).map (Slice.whisker · [] r), rfl, ?_, ?_⟩
    · simpa [pairEnds, Slice.src, Slice.tgt, Generator.src, Generator.tgt] using
        (isBraiding_braidWord true [a, a.flip] l).whisker [] r
    · have p : IsPath (Coupon := NoCoupon Unit) [] [⟨[], .cup a, []⟩] [a, a.flip] := by
        simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      have n := (wordIsotopic_braidWord_natural_left true l p).plain.symm.whisker [] r
      simpa [pairEnds, pairCups, pairCaps, Slice.src, Slice.tgt, Generator.src, Generator.tgt,
        Slice.whisker, Function.comp_def, Slice.whisker_whisker] using n
  | ⟨l, .cap a, r⟩ => by
    refine ⟨[], [a.flip], (braidWord true [a, a.flip] r).map (Slice.whisker · l []), rfl, ?_, ?_⟩
    · simpa [pairEnds, Slice.src, Slice.tgt, Generator.src, Generator.tgt] using
        (isBraiding_braidWord true [a, a.flip] r).whisker l []
    · have p : IsPath (Coupon := NoCoupon Unit) [a, a.flip] [⟨[], .cap a, []⟩] [] := by
        simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      have n := (wordIsotopic_braidWord_natural_left true r p).plain.whisker l []
      simpa [pairEnds, pairCups, pairCaps, Slice.src, Slice.tgt, Generator.src, Generator.tgt,
        Slice.whisker, Function.comp_def, Slice.whisker_whisker] using n
  | ⟨_, .coupon box, _⟩ => nomatch box

/-- **Plats with the maxima counted.** A word has a plat form with as many maxima. -/
theorem hasPlatForm_countP : ∀ {w : Word} {s : List (TangleEnd Unit)},
    IsPath s w t → HasPlatForm s t w (w.countP isCapSlice)
  | [], s, h => by
    obtain rfl : s = t := h
    exact ⟨[], [], [], rfl, by simpa [pairEnds] using IsBraiding.refl s,
      by
        simpa [pairCups, pairCaps] using
          PlainIsotopic.refl (w := ([] : Word)) (rfl : IsPath s [] s)⟩
  | x :: w, s, h => by
    obtain ⟨rfl, h⟩ := h
    have := (hasPlatForm_slice x).append (hasPlatForm_countP h)
    rwa [← List.countP_append, List.singleton_append] at this

/-- Without maxima the number of ends does not fall. -/
theorem length_le_of_countP_eq_zero : ∀ {w : Word} {s : List (TangleEnd Unit)}, IsPath s w t →
    w.countP isCapSlice = 0 → s.length ≤ t.length
  | [], s, h, _ => (congrArg List.length (show s = t from h)).le
  | ⟨l, g, r⟩ :: w, s, h, hw => by
    obtain ⟨rfl, h⟩ := h
    rw [List.countP_cons, Nat.add_eq_zero_iff] at hw
    refine le_trans ?_ (length_le_of_countP_eq_zero h hw.1)
    cases g with
    | coupon box => exact box.elim
    | cap a => simp [isCapSlice] at hw
    | _ => simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt, add_assoc]

/-- A closed word with two maxima is isotopic to a closed braid on two minima. -/
theorem exists_closeWord_of_countP_eq_two {w : Word} (hw : IsPath [] w [])
    (hc : w.countP isCapSlice = 2) : ∃ (b : BraidWord 4) (w' : Word),
      UnorientedWord.forget w' = UnorientedWord.closeWord (UnorientedWord.platOf b) ∧
        PlainIsotopic [] [] w w' := by
  obtain ⟨ds, es, g, hes, ⟨k, b, hk, hb, ib⟩, i⟩ := hasPlatForm_countP hw
  rw [hc] at hes
  obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 hes
  simp only [List.append_nil, List.nil_append, map_whisker_nil] at hk hb ib i
  have hlen := congrArg List.length hb
  rw [length_braidEnds] at hlen
  obtain ⟨c, d, rfl⟩ : ∃ c d, ds = [c, d] := by
    match ds, hlen with
    | [c, d], _ => exact ⟨c, d, rfl⟩
    | [], h => simp [pairEnds] at h
    | [_], h => simp [pairEnds] at h
    | _ :: _ :: _ :: _, h => simp [pairEnds] at h
  obtain rfl : k = 4 := hk.symm
  have hcups := plainIsotopic_pairCups_append [c] [d]
  have hcaps := (wordIsotopic_comm (isPath_pairCaps [p]) (isPath_pairCaps [q]) []).symm.plain
  have hcaps : PlainIsotopic (pairEnds [p, q]) [] (pairCaps [p, q])
      ((pairCaps [p]).map (Slice.whisker · [] (pairEnds [q])) ++ pairCaps [q]) := by
    simpa [pairEnds, pairCaps, Slice.whisker] using hcaps
  refine ⟨b, _, ?_, i.trans (hcups.append (ib.symm.append hcaps))⟩
  simp only [UnorientedWord.forget, List.map_append]
  rw [show List.map _ (braidSlices (pairEnds [c, d]) b) = UnorientedWord.letters b from
    UnorientedWord.forget_braidSlices hk b]
  simp [UnorientedWord.closeWord, UnorientedWord.platOf, UnorientedWord.sideCups, pairCups,
    pairCaps, pairEnds, Slice.whisker, Slice.forgetDirections, Generator.forgetDirections,
    UnorientedWord.closeCaps]

/-- **Closed words with two maxima.** A closed word with at most two maxima that is not empty is
isotopic to a closed braid on two minima. -/
theorem exists_plainIsotopic_closeWord {w : Word} (hw : IsPath [] w []) (hne : w ≠ [])
    (hc : w.countP isCapSlice ≤ 2) : ∃ (b : BraidWord 4) (w' : Word),
      UnorientedWord.forget w' = UnorientedWord.closeWord (UnorientedWord.platOf b) ∧
        PlainIsotopic [] [] w w' := by
  obtain ⟨⟨l, g, r⟩, w, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨hs, hw'⟩ := id hw
  cases g with
  | coupon box => exact box.elim
  | crossing a b o => simp [Slice.src, Generator.src] at hs
  | cap a => simp [Slice.src, Generator.src] at hs
  | cup a =>
    obtain ⟨rfl, rfl⟩ : l = [] ∧ r = [] := by simpa [Slice.src, Generator.src] using hs
    have h0 : w.countP isCapSlice ≠ 0 := fun h => by
      simpa [Slice.tgt, Generator.tgt] using length_le_of_countP_eq_zero hw' h
    simp only [List.countP_cons, isCapSlice] at hc
    obtain h | h : w.countP isCapSlice = 2 ∨ w.countP isCapSlice = 1 := by simp at hc; omega
    · exact exists_closeWord_of_countP_eq_two hw (by simp [isCapSlice, h])
    have z := (WordIsotopic.of_move (s := [a]) (t := [a])
      (Or.inl (Move.zigzagRight (Coupon := NoCoupon Unit) a))
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      rfl).symm.plain.whisker [] [a.flip]
    have p : IsPath (Coupon := NoCoupon Unit) [] [⟨[], .cup a, []⟩] [a, a.flip] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have i := (PlainIsotopic.refl p).append (z.append (.refl hw'))
    obtain ⟨b, w', hb, i'⟩ := exists_closeWord_of_countP_eq_two i.2.1
      (by simp [List.countP_cons, isCapSlice, Slice.whisker, h])
    exact ⟨b, w', hb, i.trans i'⟩

end Published3.Links.TwoBridge
