/-
The chord pattern of the corner arcs of an ideal triangulation with given corner numbers.
-/
import Canon.Lemmas.Surface.NormalRealisation.Chords
import Canon.Lemmas.Surface.NormalRealisation.Defs
import Canon.Lemmas.Surface.HalfEdge

/-!
# The chord pattern of corner numbers

Let `x f j` be natural numbers, one for every corner `j` of every face `f` of an ideal
triangulation without boundary edges: the *corner numbers*.  Suppose that they match across the
edges: the numbers `x f k + x f (k + 1)` of points on two sides of faces which are the same edge
are equal.  Then the straight chords of the triangles of the faces (`Surface.chord`), `x f j` of
them around the corner `j` of the face `f`, form a chord pattern
(`Surface.IdealTriangulation.IsChordPattern`): the point of rank `m` of a side is glued to the
point of rank `N - 1 - m` of the other side of its edge, where `N` is the number of points of the
edge, and every point of a side is an end of exactly one chord.

## Main definitions

* `Surface.CornerArc x`: the index type of the chords, with `Surface.CornerArc.face`,
  `startSide`, `endSide`, `startParam`, `endParam`, the data of a chord pattern.
* `Surface.CornerArc.endRank`: the rank of an end of a chord on its side.

## Main statements

* `Surface.CornerArc.card_chordSide_eq`: the side `k` of the face `f` carries
  `x f k + x f (k + 1)` ends of chords.
* `Surface.IdealTriangulation.exists_isChordPattern_cornerArcs`: the chords form a chord
  pattern.
-/

open Set

namespace Surface

variable {F : Type*}

/-- The index type of the chords of faces with the corner numbers `x`: the chord `⟨f, j, i⟩` is
the `i`-th arc around the corner `j` of the face `f`, for `i < x f j`. -/
abbrev CornerArc (x : F → Fin 3 → ℕ) : Type _ :=
  Σ f : F, Σ j : Fin 3, Fin (x f j)

namespace CornerArc

open IdealTriangulation

variable {x : F → Fin 3 → ℕ}

/-- The face of a corner arc. -/
def face (p : CornerArc x) : F :=
  p.1

/-- A corner arc around the corner `j` starts on the side `j`. -/
def startSide (p : CornerArc x) : Fin 3 :=
  p.2.1

/-- A corner arc around the corner `j` ends on the side `j + 2`. -/
def endSide (p : CornerArc x) : Fin 3 :=
  p.2.1 + 2

/-- The parameter of the start of a corner arc on its side: the `i`-th arc around the corner `j`
starts at the point of rank `i` of the side `j`. -/
noncomputable def startParam (p : CornerArc x) : ℝ :=
  rankParam (sideNumber (x p.1) p.2.1) p.2.2

/-- The parameter of the end of a corner arc on its side: the `i`-th arc around the corner `j`
ends at the point of rank `i`, counted backwards, of the side `j + 2`. -/
noncomputable def endParam (p : CornerArc x) : ℝ :=
  1 - rankParam (sideNumber (x p.1) (p.2.1 + 2)) p.2.2

/-- The rank on its side of an end of a corner arc: the number of ends before it on that side,
in the direction of the side. -/
def endRank (q : CornerArc x × Bool) : ℕ :=
  if q.2 then sideNumber (x q.1.1) (q.1.2.1 + 2) - 1 - q.1.2.2 else q.1.2.2

/-- The number of ends on the side of an end of a corner arc. -/
def endNumber (q : CornerArc x × Bool) : ℕ :=
  sideNumber (x (chordSide face startSide endSide q).1) (chordSide face startSide endSide q).2

/-- The rank of an end is below the number of ends on its side. -/
theorem endRank_lt (q : CornerArc x × Bool) : endRank q < endNumber q := by
  obtain ⟨⟨f, j, i⟩, β⟩ := q
  cases β
  · exact lt_sideNumber i.2
  · have := lt_sideNumber_add_two (x := x f) i.2
    simp only [endRank, endNumber, chordSide, endSide, face, if_true]
    omega

/-- The parameter of an end is the parameter of the point of its rank. -/
theorem chordParam_eq (q : CornerArc x × Bool) :
    chordParam startParam endParam q = rankParam (endNumber q) (endRank q) := by
  obtain ⟨⟨f, j, i⟩, β⟩ := q
  cases β
  · rfl
  · simp only [endRank, endNumber, chordSide, endSide, face, chordParam, endParam, if_true]
    exact one_sub_rankParam (lt_sideNumber_add_two i.2)

/-- Every point of a side is an end of a corner arc. -/
theorem exists_chordSide_eq (x : F → Fin 3 → ℕ) (f : F) (k : Fin 3) {m : ℕ}
    (hm : m < sideNumber (x f) k) :
    ∃ q : CornerArc x × Bool, chordSide face startSide endSide q = (f, k) ∧ endRank q = m := by
  by_cases hmk : m < x f k
  · exact ⟨(⟨f, k, ⟨m, hmk⟩⟩, false), rfl, rfl⟩
  · have e : k + 1 + 2 = k := by fin_cases k <;> rfl
    refine ⟨(⟨f, k + 1, ⟨sideNumber (x f) k - 1 - m, sideNumber_sub_lt (not_lt.1 hmk) hm⟩⟩,
      true), ?_, ?_⟩
    · simp [chordSide, endSide, face, e]
    · simp only [endRank, if_true, e]
      omega

/-- Two ends on the same side with the same rank are equal. -/
theorem eq_of_endRank_eq {q q' : CornerArc x × Bool}
    (hs : chordSide face startSide endSide q = chordSide face startSide endSide q')
    (hr : endRank q = endRank q') : q = q' := by
  obtain ⟨⟨f, j, i⟩, β⟩ := q
  obtain ⟨⟨f', j', i'⟩, β'⟩ := q'
  have hf : f = f' := congrArg Prod.fst hs
  subst hf
  have hk := congrArg Prod.snd hs
  cases β <;> cases β'
  · have hj : j = j' := hk
    subst hj
    have hi : i = i' := Fin.ext hr
    subst hi
    rfl
  · exfalso
    have hj : j = j' + 2 := hk
    subst hj
    have e : j' + 2 + 1 = j' := by fin_cases j' <;> rfl
    have h1 : (i : ℕ) = sideNumber (x f) (j' + 2) - 1 - i' := hr
    have h2 := i.2
    have h3 := i'.2
    rw [sideNumber, e] at h1
    omega
  · exfalso
    have hj : j + 2 = j' := hk
    subst hj
    have e : j + 2 + 1 = j := by fin_cases j <;> rfl
    have h1 : sideNumber (x f) (j + 2) - 1 - i = (i' : ℕ) := hr
    have h2 := i.2
    have h3 := i'.2
    rw [sideNumber, e] at h1
    omega
  · have hj : j = j' := add_right_cancel (show j + 2 = j' + 2 from hk)
    subst hj
    have h1 : sideNumber (x f) (j + 2) - 1 - i = sideNumber (x f) (j + 2) - 1 - i' := hr
    have h2 := lt_sideNumber_add_two (x := x f) i.2
    have h3 := lt_sideNumber_add_two (x := x f) i'.2
    have hi : i = i' := Fin.ext (by omega)
    subst hi
    rfl

/-- **The number of ends on a side.**  The side `k` of the face `f` carries `x f k + x f (k + 1)`
ends of corner arcs. -/
theorem card_chordSide_eq (x : F → Fin 3 → ℕ) (f : F) (k : Fin 3) :
    Nat.card {q : CornerArc x × Bool // chordSide face startSide endSide q = (f, k)} =
      x f k + x f (k + 1) := by
  have hlt : ∀ q : {q : CornerArc x × Bool // chordSide face startSide endSide q = (f, k)},
      endRank q.1 < sideNumber (x f) k := by
    rintro ⟨q, hq⟩
    have h := endRank_lt q
    rwa [endNumber, hq] at h
  have hbij : Function.Bijective
      fun q : {q : CornerArc x × Bool // chordSide face startSide endSide q = (f, k)} =>
        (⟨endRank q.1, hlt q⟩ : Fin (sideNumber (x f) k)) := by
    constructor
    · rintro ⟨q, hq⟩ ⟨q', hq'⟩ h
      exact Subtype.ext (eq_of_endRank_eq (hq.trans hq'.symm) (congrArg Fin.val h))
    · rintro ⟨m, hm⟩
      obtain ⟨q, hq, hr⟩ := exists_chordSide_eq x f k hm
      exact ⟨⟨q, hq⟩, Fin.ext hr⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin, sideNumber]

end CornerArc

namespace IdealTriangulation

open CornerArc

variable {S : Type*} [TopologicalSpace S] {E : Type*} {lam : IdealTriangulation S F E}

/-- **The chord pattern of corner numbers.**  On an ideal triangulation without boundary edges,
corner numbers which give the same number of points on the two sides of every edge are the
corner numbers of a chord pattern: the straight chords of the triangles, `x f j` of them around
the corner `j` of the face `f`, with equally spaced ends on the sides, mated across the edges. -/
theorem exists_isChordPattern_cornerArcs (hb : ∀ e, ¬ lam.IsBoundaryEdge e) (x : F → Fin 3 → ℕ)
    (hx : ∀ f k f' l, lam.side f k = lam.side f' l →
      x f k + x f (k + 1) = x f' l + x f' (l + 1)) :
    ∃ mate : CornerArc x × Bool → CornerArc x × Bool,
      lam.IsChordPattern face startSide endSide startParam endParam mate := by
  -- the mate of an end: the end of the reversed rank on the other side of the edge
  have hex : ∀ q : CornerArc x × Bool, ∃ q' : CornerArc x × Bool,
      chordSide face startSide endSide q' ≠ chordSide face startSide endSide q ∧
      lam.side (chordSide face startSide endSide q').1 (chordSide face startSide endSide q').2 =
        lam.side (chordSide face startSide endSide q).1 (chordSide face startSide endSide q).2 ∧
      endRank q' + endRank q + 1 = endNumber q := by
    intro q
    obtain ⟨c, hne, hside⟩ := lam.exists_ne_and_side_eq_of_not_isBoundaryEdge
      (f := (chordSide face startSide endSide q).1) (k := (chordSide face startSide endSide q).2)
      (hb _)
    have hN : sideNumber (x c.1) c.2 = endNumber q := hx _ _ _ _ hside
    have hlt := endRank_lt q
    obtain ⟨q', hq', hr⟩ := exists_chordSide_eq x c.1 c.2 (m := endNumber q - 1 - endRank q)
      (by omega)
    refine ⟨q', ?_, ?_, ?_⟩
    · rw [hq']
      exact hne
    · rw [hq']
      exact hside
    · rw [hr]
      omega
  choose mate hne hside hrank using hex
  have hnum : ∀ q, endNumber (mate q) = endNumber q := fun q => hx _ _ _ _ (hside q)
  have hmm : ∀ q, mate (mate q) = q := by
    intro q
    refine eq_of_endRank_eq ?_ ?_
    · rcases lam.side_le_two _ _ _ (hside (mate q)) (hside q) with h | h | h
      · exact absurd h (hne (mate q))
      · exact absurd h (hne q)
      · exact h
    · have h1 := hrank (mate q)
      have h2 := hrank q
      rw [hnum q] at h1
      omega
  refine ⟨mate, ?_, ?_, ?_, hmm, hne, hside, ?_, ?_⟩
  · rintro ⟨f, j, i⟩
    show j ≠ j + 2
    fin_cases j <;> decide
  · intro q
    rw [chordParam_eq]
    exact rankParam_mem_Ioo (endRank_lt q)
  · rintro ⟨f, j, i⟩ ⟨f', j', i'⟩ hpp' hf
    have hf' : f = f' := hf
    subst hf'
    rw [Set.disjoint_left]
    intro z hz hz'
    have h1 : z ∈ chord (x f) j i '' Icc 0 1 := by
      rw [← segment_eq_image_chord]
      exact hz
    have h2 : z ∈ chord (x f) j' i' '' Icc 0 1 := by
      rw [← segment_eq_image_chord]
      exact hz'
    obtain ⟨s, hs, rfl⟩ := h1
    obtain ⟨s', hs', h⟩ := h2
    refine chord_ne_chord_of_ne i.2 i'.2 hs hs' ?_ h.symm
    intro heq
    obtain ⟨rfl, hi⟩ := Prod.mk.inj heq
    have hi' : i = i' := Fin.ext hi
    subst hi'
    exact hpp' rfl
  · intro q
    have h1 := hrank q
    have hlt := endRank_lt q
    rw [chordParam_eq, chordParam_eq, hnum q, one_sub_rankParam hlt]
    congr 1
    omega
  · intro q q' hs hp
    refine eq_of_endRank_eq hs ?_
    rw [chordParam_eq, chordParam_eq] at hp
    have hN : endNumber q = endNumber q' := by rw [endNumber, endNumber, hs]
    rw [hN] at hp
    exact rankParam_injective _ hp

end IdealTriangulation

end Surface
