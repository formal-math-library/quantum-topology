/-
Two tangles with one code are isotopic.
-/
import Canon.Lemmas.Tangle.CodeChain
import Canon.Lemmas.Tangle.PresentsEven
import Canon.Lemmas.Tangle.SameCode.Align
import Canon.Lemmas.Tangle.SameCode.SameDoublePoints

/-!
# One code, one tangle

The plane diagram of a tangle determines the tangle up to isotopy, and so does the code of the
diagram: two tangles in one box with the same end points and one oriented code are isotopic with
fixed end points.

## Main results

* `TangleB.RawPD.Presents.fixedEndIsotopic`, `TangleB.PD.Presents.fixedEndIsotopic`: two tangles
  with one code are isotopic.
-/

open Set

namespace TangleB

variable {a b k l : ℕ} {S R : TangleB k l}

namespace RawPD

variable {P : RawPD a b} {o : P.Orientation} {comp comp' : P.Dart → Fin k ⊕ Fin l}
  {par par' : P.Dart → ℝ}

namespace IsMarking

/-- The bottom end points of a code are the end points on the bottom face. -/
theorem range_fst_bottom (hm : P.IsMarking o S comp par) :
    range (fun i : Fin a => (markPoint S comp par (Sum.inr (Sum.inl i))).1) =
      Prod.fst '' {p ∈ range S.endPoint | p.2.2 = 0} := by
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨e, -, -, -, he, hz⟩ := hm.exists_endPoint (Sum.inl i)
    exact ⟨_, ⟨⟨e, he.symm⟩, he ▸ hz⟩, rfl⟩
  · rintro ⟨_, ⟨⟨e, rfl⟩, hz⟩, rfl⟩
    obtain ⟨i, hi⟩ := hm.2.2.2.2.2.2.2.2.1 e hz
    exact ⟨i, congrArg Prod.fst hi⟩

/-- The top end points of a code are the end points on the top face. -/
theorem range_fst_top (hm : P.IsMarking o S comp par) :
    range (fun i : Fin b => (markPoint S comp par (Sum.inr (Sum.inr i))).1) =
      Prod.fst '' {p ∈ range S.endPoint | p.2.2 = S.height} := by
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨e, -, -, -, he, hz⟩ := hm.exists_endPoint (Sum.inr i)
    exact ⟨_, ⟨⟨e, he.symm⟩, he ▸ hz⟩, rfl⟩
  · rintro ⟨_, ⟨⟨e, rfl⟩, hz⟩, rfl⟩
    obtain ⟨i, hi⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.1 e hz
    exact ⟨i, congrArg Prod.fst hi⟩

/-- **One code numbers the end points in one way.**  Two tangles with the same end points, of which
the darts of one code are on the same components, have the same end points with the same numbers. -/
theorem endPoint_eq (hm : P.IsMarking o S comp par) (hm' : P.IsMarking o R comp par')
    (hh : R.height = S.height) (hE : range R.endPoint = range S.endPoint) :
    R.endPoint = S.endPoint := by
  funext e
  obtain ⟨p, hp, hc, ho⟩ := hm.exists_inr e
  obtain ⟨e', hc', -, ho', he', hz'⟩ := hm'.exists_endPoint p
  obtain rfl : e' = e := Prod.ext (Sum.inl_injective (hc'.symm.trans hc))
    (by simpa using ho'.symm.trans ho)
  obtain ⟨e, -, -, -, he, hz⟩ := hm.exists_endPoint p
  rw [hp] at he
  rw [← he] at hz
  have hx : (R.endPoint e').1 = (S.endPoint e').1 := by
    rw [← he', ← hp]
    rcases p with i | i
    · exact congrFun ((StrictMono.range_inj hm'.2.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.1).1
        (hm'.range_fst_bottom.trans (by rw [hE, ← hm.range_fst_bottom]; rfl))) i
    · exact congrFun ((StrictMono.range_inj hm'.2.2.2.2.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2.2.2.2.1).1
        (hm'.range_fst_top.trans (by rw [hE, hh, ← hm.range_fst_top]; rfl))) i
  refine Prod.ext hx (Prod.ext ?_ ?_)
  · exact (R.endPoint_mem_endLines e').2.2.1.trans (S.endPoint_mem_endLines e').2.2.1.symm
  · rw [hz', hz, hh]

end IsMarking

/-- **Two tangles with one code are isotopic.**  Two tangles in one box with the same end points,
presented by one oriented code, are isotopic with fixed end points. -/
theorem Presents.fixedEndIsotopic (h : P.Presents o S) (h' : P.Presents o R)
    (hw : R.width = S.width) (hh : R.height = S.height) (hE : range R.endPoint = range S.endPoint) :
    S.FixedEndIsotopic R := by
  -- standard ends
  obtain ⟨V, hV, hv⟩ := h.1.exists_genericJoined_hasVerticalEnds
  obtain ⟨V', hV', hv'⟩ := h'.1.exists_genericJoined_hasVerticalEnds
  obtain ⟨A, hA, -, ε, hε, hAε⟩ := hv.exists_hasStandardEnds
  obtain ⟨B, hB, -, ε', hε', hBε⟩ := hv'.exists_hasStandardEnds
  obtain ⟨hgA, comp, par, hm⟩ := (h.of_genericJoined hV).of_isReparam hA
  obtain ⟨hgB, comp', par', hm'⟩ := (h'.of_genericJoined hV').of_isReparam hB
  -- one parametrisation
  obtain ⟨U, q, hBU, hmU, hplace, δ, hδ, -, hU⟩ := hm.exists_aligned hm' hε' hBε
  have h1 : S.FixedEndIsotopic A := hV.fixedEndIsotopic.trans hA.fixedEndIsotopic
  have h2 : R.FixedEndIsotopic U :=
    (hV'.fixedEndIsotopic.trans hB.fixedEndIsotopic).trans hBU.fixedEndIsotopic
  have hhU : U.height = A.height := by rw [← h2.height_eq, ← h1.height_eq, hh]
  refine (h1.trans ?_).trans h2.symm
  refine (hm.hasDoublePoints hgA).fixedEndIsotopic ((hmU.hasDoublePoints
    (hBU.hasGenericProjection hgB)).congr (fun c => hplace _) fun c => hplace _) ?_ ?_
    (by rw [← h2.width_eq, ← h1.width_eq, hw]) hhU
    (hm.endPoint_eq hmU hhU (by rw [← h2.range_endPoint_eq, ← h1.range_endPoint_eq, hE]))
    (lt_min hε hδ) (hAε.mono (min_le_left _ _)) (hU.mono (min_le_right _ _))
  · rintro (c | c) i hi
    · exact hm.par_mem_Ioo _ hi
    · exact hm.par_mem_Ioo _ hi
  · rintro (c | c) (c' | c') hc
    · exact hm.eq_of_samePlace (u := Sum.inl c) (v := Sum.inl c') hc
    · exact hm.eq_of_samePlace (u := Sum.inl c) (v := Sum.inr c') hc
    · exact hm.eq_of_samePlace (u := Sum.inr c) (v := Sum.inl c') hc
    · exact hm.eq_of_samePlace (u := Sum.inr c) (v := Sum.inr c') hc

end RawPD

/-- **Two tangles with one code are isotopic.**  Two tangles in one box with the same end points,
presented by one oriented code, are isotopic with fixed end points. -/
theorem PD.Presents.fixedEndIsotopic {P : PD a b} {o : P.Orientation} (h : P.Presents o S)
    (h' : P.Presents o R) (hw : R.width = S.width) (hh : R.height = S.height)
    (hE : range R.endPoint = range S.endPoint) : S.FixedEndIsotopic R :=
  RawPD.Presents.fixedEndIsotopic ((presents_toRaw P o S).2 h) ((presents_toRaw P o R).2 h')
    hw hh hE

end TangleB
