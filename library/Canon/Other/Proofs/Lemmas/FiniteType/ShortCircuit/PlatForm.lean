import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.MarkRules

/-!
# Plat forms of sliced words

Every plain sliced word is isotopic to minima over pairs of ends, a braiding and maxima over
pairs of ends. A pure braid box under maxima may then be widened to all the pairs, and the pairs
may be turned until their ends all point the same way.

## Main definitions

* `Canon.SlicedTangle.pairCups`: the minima under pairs of ends.
* `Canon.SlicedTangle.HasPlatForm`: isotopy to minima, a braiding and maxima.
* `Canon.SlicedTangle.AbsorbedBelow`: a braiding that the minima absorb.

## Main results

* `Canon.SlicedTangle.hasPlatForm_of_isPath`: every word has a plat form.
* `Canon.SlicedTangle.exists_absorbed_replicate`: the pairs may be turned under the maxima.
* `Canon.SlicedTangle.exists_absorbedBelow_replicate`: the pairs may be turned over the minima.
-/

namespace Canon.SlicedTangle

open CodeValue (Word)

variable {s t u : List (TangleEnd Unit)} {as bs cs : List (TangleEnd Unit)} {g h v v' : Word}

/-- The minima under pairs of ends, side by side. -/
def pairCups : List (TangleEnd Unit) → Word
  | [] => []
  | a :: r => pairCups r ++ [⟨[], .cup a.flip, pairEnds r⟩]

theorem isPath_pairCups : ∀ as : List (TangleEnd Unit), IsPath [] (pairCups as) (pairEnds as)
  | [] => rfl
  | a :: r => (isPath_pairCups r).append (by
      simp [IsPath, pairEnds, Slice.src, Slice.tgt, Generator.src, Generator.tgt])

theorem pairCups_append : ∀ as bs : List (TangleEnd Unit),
    pairCups (as ++ bs) = pairCups bs ++ (pairCups as).map (Slice.whisker · [] (pairEnds bs))
  | [], bs => by simp [pairCups]
  | a :: r, bs => by
    simp [pairCups, pairCups_append r bs, pairEnds_append, Slice.whisker]

/-- The minima of two groups of pairs may also start with the left group. -/
theorem plainIsotopic_pairCups_append (as bs : List (TangleEnd Unit)) :
    PlainIsotopic [] (pairEnds as ++ pairEnds bs) (pairCups (as ++ bs))
      (pairCups as ++ (pairCups bs).map (Slice.whisker · (pairEnds as) [])) := by
  have c := (wordIsotopic_comm (isPath_pairCups as) (isPath_pairCups bs) []).symm.plain
  simpa [pairCups_append] using c

/-- Up to isotopy, the word is minima over pairs on the left, a braiding, and maxima over pairs
on the right. -/
def HasPlatForm (s t : List (TangleEnd Unit)) (v : Word) : Prop :=
  ∃ (ds es : List (TangleEnd Unit)) (g : Word),
    IsBraiding (pairEnds ds ++ s) (t ++ pairEnds es) g ∧
      PlainIsotopic s t v ((pairCups ds).map (Slice.whisker · [] s) ++
        (g ++ (pairCaps es).map (Slice.whisker · t [])))

theorem HasPlatForm.congr (hv : HasPlatForm s t v) (e : PlainIsotopic s t v' v) :
    HasPlatForm s t v' :=
  let ⟨ds, es, g, hg, i⟩ := hv
  ⟨ds, es, g, hg, e.trans i⟩

theorem HasPlatForm.append (hv : HasPlatForm s t v) (hv' : HasPlatForm t u v') :
    HasPlatForm s u (v ++ v') := by
  obtain ⟨ds, es, g, hg, i⟩ := hv
  obtain ⟨ds', es', g', hg', i'⟩ := hv'
  refine ⟨ds' ++ ds, es' ++ es, g.map (Slice.whisker · (pairEnds ds') []) ++
    g'.map (Slice.whisker · [] (pairEnds es)), ?_, ?_⟩
  · have h₁ := hg.whisker (pairEnds ds') []
    have h₂ := hg'.whisker [] (pairEnds es)
    simp only [pairEnds_append, List.nil_append, List.append_nil, List.append_assoc] at h₁ h₂ ⊢
    exact h₁.append h₂
  -- the minima of the second word go below the first, its maxima above the second
  have c₁ := (wordIsotopic_comm (isPath_pairCups ds') (isPath_pairCaps es) t).symm.plain
  have c₂ := (wordIsotopic_comm (isPath_pairCups ds') hg.isPath []).symm.plain
  have c₃ := (wordIsotopic_comm hg'.isPath (isPath_pairCaps es) []).symm.plain
  have pA : IsPath s ((pairCups ds).map (Slice.whisker · [] s)) (pairEnds ds ++ s) := by
    simpa using (isPath_pairCups ds).whisker [] s
  have pC : IsPath (t ++ pairEnds es)
      ((pairCups ds').map (Slice.whisker · [] (t ++ pairEnds es)))
      (pairEnds ds' ++ (t ++ pairEnds es)) := by
    simpa using (isPath_pairCups ds').whisker [] (t ++ pairEnds es)
  have pE : IsPath (u ++ pairEnds es') ((pairCaps es').map (Slice.whisker · u [])) u := by
    simpa using (isPath_pairCaps es').whisker u []
  have pG : IsPath (pairEnds ds' ++ (pairEnds ds ++ s)) (g.map (Slice.whisker · (pairEnds ds') []))
      (pairEnds ds' ++ (t ++ pairEnds es)) := by
    simpa using hg.isPath.whisker (pairEnds ds') []
  simp only [List.nil_append, List.append_nil, List.append_assoc, map_whisker_nil] at c₁ c₂ c₃
  have h₁ := (((PlainIsotopic.refl pA).append (.refl hg.isPath)).append c₁).append
    ((PlainIsotopic.refl hg'.isPath).append (.refl pE))
  have pB : IsPath (pairEnds ds' ++ (t ++ pairEnds es))
      ((pairCaps es).map (Slice.whisker · (pairEnds ds' ++ t) [])) (pairEnds ds' ++ t) := by
    simpa using (isPath_pairCaps es).whisker (pairEnds ds' ++ t) []
  have h₂ := ((PlainIsotopic.refl pA).append c₂).append
    ((PlainIsotopic.refl pB).append ((PlainIsotopic.refl hg'.isPath).append (.refl pE)))
  have pCA : IsPath (pairEnds ds ++ s)
      ((pairCups ds').map (Slice.whisker · [] (pairEnds ds ++ s)))
      (pairEnds ds' ++ (pairEnds ds ++ s)) := by
    simpa using (isPath_pairCups ds').whisker [] (pairEnds ds ++ s)
  have h₃ := (((PlainIsotopic.refl pA).append (.refl pCA)).append (.refl pG)).append
    (c₃.append (.refl pE))
  have h₀ := i.append i'
  simp only [List.append_assoc] at h₀ h₁ h₂ h₃
  simp only [pairCups_append, pairCaps_append, List.map_append, List.map_map, Function.comp_def,
    Slice.whisker_whisker, List.append_nil, List.append_assoc] at h₀ h₁ h₂ h₃ ⊢
  exact h₀.trans (h₁.trans (h₂.trans h₃))

/-- A single slice has a plat form. -/
theorem hasPlatForm_slice : ∀ x : Slice Unit (NoCoupon Unit), HasPlatForm x.src x.tgt [x]
  | ⟨l, .crossing a b o, r⟩ => by
    refine ⟨[], [], [⟨l, .crossing a b o, r⟩], ?_, ?_⟩
    · simpa [pairEnds, Slice.src, Slice.tgt, Generator.src, Generator.tgt, Slice.whisker] using
        (isBraiding_crossing a b o).whisker l r
    · simpa [pairCups, pairCaps] using PlainIsotopic.refl (s := (⟨l, .crossing a b o, r⟩ :
        Slice Unit (NoCoupon Unit)).src) (w := [⟨l, .crossing a b o, r⟩]) ⟨rfl, rfl⟩
  | ⟨l, .cup a, r⟩ => by
    refine ⟨[a.flip], [], (braidWord true [a, a.flip] l).map (Slice.whisker · [] r), ?_, ?_⟩
    · simpa [pairEnds, Slice.src, Slice.tgt, Generator.src, Generator.tgt] using
        (isBraiding_braidWord true [a, a.flip] l).whisker [] r
    · have p : IsPath (Coupon := NoCoupon Unit) [] [⟨[], .cup a, []⟩] [a, a.flip] := by
        simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      have n := (wordIsotopic_braidWord_natural_left true l p).plain.symm.whisker [] r
      simpa [pairEnds, pairCups, pairCaps, Slice.src, Slice.tgt, Generator.src, Generator.tgt,
        Slice.whisker, Function.comp_def, Slice.whisker_whisker] using n
  | ⟨l, .cap a, r⟩ => by
    refine ⟨[], [a.flip], (braidWord true [a, a.flip] r).map (Slice.whisker · l []), ?_, ?_⟩
    · simpa [pairEnds, Slice.src, Slice.tgt, Generator.src, Generator.tgt] using
        (isBraiding_braidWord true [a, a.flip] r).whisker l []
    · have p : IsPath (Coupon := NoCoupon Unit) [a, a.flip] [⟨[], .cap a, []⟩] [] := by
        simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
      have n := (wordIsotopic_braidWord_natural_left true r p).plain.whisker l []
      simpa [pairEnds, pairCups, pairCaps, Slice.src, Slice.tgt, Generator.src, Generator.tgt,
        Slice.whisker, Function.comp_def, Slice.whisker_whisker] using n
  | ⟨_, .coupon box, _⟩ => nomatch box

/-- Every word has a plat form. -/
theorem hasPlatForm_of_isPath : ∀ {w : Word} {s : List (TangleEnd Unit)},
    IsPath s w t → HasPlatForm s t w
  | [], s, h => by
    obtain rfl : s = t := h
    exact ⟨[], [], [], by simpa [pairEnds] using IsBraiding.refl s,
      by
        simpa [pairCups, pairCaps] using
          PlainIsotopic.refl (w := ([] : Word)) (rfl : IsPath s [] s)⟩
  | x :: w, s, h => by
    obtain ⟨rfl, h⟩ := h
    exact (hasPlatForm_slice x).append (hasPlatForm_of_isPath h)

/-! ### Turning the pairs -/

/-- Every group of pairs may be turned, under maxima, to pairs of one given kind. -/
theorem exists_absorbed_replicate (a : TangleEnd Unit) : ∀ as : List (TangleEnd Unit),
    ∃ h, Absorbed as (List.replicate as.length a) h
  | [] => ⟨[], .refl []⟩
  | b :: r => by
    obtain ⟨h, hh⟩ := exists_absorbed_replicate a r
    have key : ∃ k, Absorbed [b] [a] k := by
      by_cases e : b = a
      · exact ⟨[], e ▸ .refl _⟩
      · obtain rfl : a = b.flip := by
          obtain ⟨⟨⟩, x⟩ := a
          obtain ⟨⟨⟩, y⟩ := b
          revert e
          cases x <;> cases y <;> simp [TangleEnd.flip]
        refine ⟨[⟨[], .crossing b.flip b true, []⟩], ?_, ?_⟩
        · simpa [pairEnds] using isBraiding_crossing b.flip b true
        · simpa [pairEnds, pairCaps] using CodeValue.plainIsotopic_crossing_cap b true
    obtain ⟨k, hk⟩ := key
    exact ⟨_, (hk.append_right r).trans (hh.append_left [a])⟩

/-- A braiding of pairs of ends that the minima under the pairs absorb. -/
def AbsorbedBelow (as bs : List (TangleEnd Unit)) (h : Word) : Prop :=
  IsBraiding (pairEnds as) (pairEnds bs) h ∧
    PlainIsotopic [] (pairEnds bs) (pairCups as ++ h) (pairCups bs)

theorem AbsorbedBelow.refl (as : List (TangleEnd Unit)) : AbsorbedBelow as as [] :=
  ⟨.refl _, by simpa using PlainIsotopic.refl (isPath_pairCups as)⟩

theorem AbsorbedBelow.trans (hg : AbsorbedBelow as bs g) (hh : AbsorbedBelow bs cs h) :
    AbsorbedBelow as cs (g ++ h) :=
  ⟨hg.1.append hh.1, by
    simpa [List.append_assoc] using (hg.2.append (PlainIsotopic.refl hh.1.isPath)).trans hh.2⟩

theorem AbsorbedBelow.append_right (hh : AbsorbedBelow as bs h) (cs : List (TangleEnd Unit)) :
    AbsorbedBelow (as ++ cs) (bs ++ cs) (h.map (Slice.whisker · [] (pairEnds cs))) := by
  refine ⟨by simpa [pairEnds_append] using hh.1.whisker [] (pairEnds cs), ?_⟩
  have := (PlainIsotopic.refl (isPath_pairCups cs)).append
    ((hh.2.whisker [] (pairEnds cs)).cast (s' := pairEnds cs) (t' := pairEnds (bs ++ cs))
      (by simp) (by simp [pairEnds_append]))
  simpa [pairCups_append] using this

theorem AbsorbedBelow.append_left (hh : AbsorbedBelow as bs h) (cs : List (TangleEnd Unit)) :
    AbsorbedBelow (cs ++ as) (cs ++ bs) (h.map (Slice.whisker · (pairEnds cs) [])) := by
  refine ⟨by simpa [pairEnds_append] using hh.1.whisker (pairEnds cs) [], ?_⟩
  have c := (wordIsotopic_comm (isPath_pairCups cs) hh.1.isPath []).plain
  simp only [List.nil_append, List.append_nil, map_whisker_nil] at c
  have h₁ := (PlainIsotopic.refl (isPath_pairCups as)).append c
  have h₂ := hh.2.append
    (PlainIsotopic.refl ((isPath_pairCups cs).whisker [] (pairEnds bs)))
  simp only [pairCups_append, pairEnds_append, List.nil_append, List.append_assoc] at h₁ h₂ ⊢
  exact h₁.trans h₂

/-- Bundles of pairs may be passed across one another over the minima. -/
theorem absorbedBelow_braidWord (o : Bool) (as bs : List (TangleEnd Unit)) :
    AbsorbedBelow (as ++ bs) (bs ++ as) (braidWord o (pairEnds as) (pairEnds bs)) := by
  refine ⟨by simpa [pairEnds_append] using isBraiding_braidWord o (pairEnds as) (pairEnds bs), ?_⟩
  have n := (wordIsotopic_braidWord_natural_left o (pairEnds bs) (isPath_pairCups as)).plain
  have c := (wordIsotopic_comm (isPath_pairCups bs) (isPath_pairCups as) []).plain
  simp only [braidWord_nil_left, List.nil_append, List.append_nil, map_whisker_nil] at n c
  have h₁ := (PlainIsotopic.refl (isPath_pairCups bs)).append n
  simp only [pairCups_append, pairEnds_append, List.append_assoc] at h₁ ⊢
  exact h₁.trans c

/-- Every group of pairs may be turned, over minima, to pairs of one given kind. -/
theorem exists_absorbedBelow_replicate (a : TangleEnd Unit) : ∀ as : List (TangleEnd Unit),
    ∃ h, AbsorbedBelow as (List.replicate as.length a) h
  | [] => ⟨[], .refl []⟩
  | b :: r => by
    obtain ⟨h, hh⟩ := exists_absorbedBelow_replicate a r
    have key : ∃ k, AbsorbedBelow [b] [a] k := by
      by_cases e : b = a
      · exact ⟨[], e ▸ .refl _⟩
      · obtain rfl : a = b.flip := by
          obtain ⟨⟨⟩, x⟩ := a
          obtain ⟨⟨⟩, y⟩ := b
          revert e
          cases x <;> cases y <;> simp [TangleEnd.flip]
        refine ⟨[⟨[], .crossing b.flip b true, []⟩], ?_, ?_⟩
        · simpa [pairEnds] using isBraiding_crossing b.flip b true
        · simpa [pairEnds, pairCups] using Marked.plainIsotopic_cup_turn b.flip true
    obtain ⟨k, hk⟩ := key
    exact ⟨_, (hk.append_right r).trans (hh.append_left [a])⟩

/-- A word under maxima over pairs, with a box under the maxima, is isotopic to minima and maxima
over pairs with a braiding and the box between them. -/
theorem exists_platForm_box {X : Word} (hX : IsPath [] X (pairEnds as)) :
    ∃ (ds es : List (TangleEnd Unit)) (g : Word),
      IsBraiding (pairEnds ds) (pairEnds (as ++ es)) g ∧
        PlainIsotopic [] [] (X ++ pairCaps as) (pairCups ds ++ (g ++ pairCaps (as ++ es))) ∧
        ∀ c : Word, IsPath (pairEnds as) c (pairEnds as) →
          PlainIsotopic [] [] (X ++ (c ++ pairCaps as))
            (pairCups ds ++ (g ++ (c.map (Slice.whisker · [] (pairEnds es)) ++
              pairCaps (as ++ es)))) := by
  obtain ⟨ds, es, g, hg, i⟩ := hasPlatForm_of_isPath hX
  simp only [List.append_nil, map_whisker_nil] at hg i
  refine ⟨ds, es, g, by simpa [pairEnds_append] using hg, ?_, fun c hc => ?_⟩
  · simpa [pairCaps_append] using i.append (.refl (isPath_pairCaps as))
  have k := (wordIsotopic_comm hc (isPath_pairCaps es) []).symm.plain
  simp only [List.nil_append, List.append_nil, map_whisker_nil] at k
  have h₁ := i.append ((PlainIsotopic.refl hc).append (.refl (isPath_pairCaps as)))
  have h₂ := ((PlainIsotopic.refl (isPath_pairCups ds)).append (.refl hg.isPath)).append
    (k.append (.refl (isPath_pairCaps as)))
  simp only [pairCaps_append, List.append_assoc] at h₁ h₂ ⊢
  exact h₁.trans h₂

end Canon.SlicedTangle
