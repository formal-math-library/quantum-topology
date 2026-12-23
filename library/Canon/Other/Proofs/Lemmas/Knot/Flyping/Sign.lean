import Canon.Other.Proofs.Lemmas.Knot.Flyping.GapPotential
import Mathlib.Algebra.BigOperators.Fin

/-!
# Signs and potentials of the curves of a state

A sign is a function of the gaps with square one that is constant on the regions of the upper
sphere and changes at every point. Weights on the curves of either sphere have potentials when
their jumps at the points are the weights with that sign. In the lower sphere the black corner
`k` at an open crossing is next to the white corner `flip k`; at a band the band point of the
edge lies between them.

## Main definitions

* `Canon.Flyping.State.IsSign`, `Canon.Flyping.State.IsTopPotential`,
  `Canon.Flyping.State.IsBottomPotential`

## Main results

* `Canon.Flyping.State.IsTopPotential.eq_of_topRegionStep`
* `Canon.Flyping.State.IsTopPotential.const`, `Canon.Flyping.State.IsBottomPotential.const`
-/

namespace Canon.Flyping

variable {C : Type*} {F : Frame C}

namespace Marks

variable (S : Marks F)

/-- A list has one point more than its edge has endpoints when its over end is a band. -/
theorem listLength_band {e : C × Bool} (h : S.band e.1 = true) :
    S.listLength e = S.numEnds e + 1 := by simp [listLength, h, add_comm]

/-- A list has the endpoints of its edge when its over end is open. -/
theorem listLength_open {e : C × Bool} (h : S.band e.1 = false) :
    S.listLength e = S.numEnds e := by simp [listLength, h]

/-- An edge without list points has one letter. -/
theorem numLetters_of_zero {e : C × Bool} (h : S.listLength e = 0) : S.numLetters e = 1 :=
  if_pos h

/-- The letters of a list lie between its points. -/
theorem numLetters_of_ne {e : C × Bool} (h : S.listLength e ≠ 0) :
    S.numLetters e = S.listLength e - 1 := if_neg h

/-- A band has no events. -/
theorem fin_eq_zero_of_band {k : C × Bool} (h : S.band k.1 = true)
    (i : Fin (S.numEvents k.1 + 1)) : i = 0 := by
  have := S.numEvents_eq_zero k.1 h
  exact Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)

/-- The list point at the place of an endpoint. -/
theorem listPoint_eq_endpoint (e : C × Bool) (i : Fin (S.listLength e)) (j : Fin (S.numEnds e))
    (h : (i : ℕ) = j + if S.band e.1 then 1 else 0) :
    S.listPoint e i = .inl (.inl (.inl ⟨e, j⟩)) := by
  by_cases hb : S.band e.1 = true
  · rw [if_pos hb] at h
    simp only [listPoint, dif_pos hb, dif_neg (show ¬(i : ℕ) = 0 by omega)]
    have : (⟨(i : ℕ) - 1, by omega⟩ : Fin (S.numEnds e)) = j :=
      Fin.ext (show (i : ℕ) - 1 = j by omega)
    rw [this]
  · rw [if_neg hb] at h
    simp only [listPoint, dif_neg hb]
    congr 5

/-- The first list point at a band is the band point. -/
theorem listPoint_eq_bandPoint (e : C × Bool) (i : Fin (S.listLength e))
    (hb : S.band e.1 = true) (h : (i : ℕ) = 0) : S.listPoint e i = .inr ⟨e, hb⟩ := by
  simp [listPoint, hb, h]

/-- A potential of the lower sphere at a black gap, when `s` is the jump at the band points. -/
def bottomHole {R : Type*} [Sub R] [Zero R] (s : S.BandPoint → R) (h : S.Gap → R) : S.Gap → R
  | .corner k i => h (.corner (k.1, !k.2) i) - if hb : S.band k.1 = true then s ⟨k, hb⟩ else 0
  | g => h g

/-- In the lower sphere the black corner across is next to the white corner. -/
theorem bottomHole_flip {R : Type*} [Sub R] [Zero R] (s : S.BandPoint → R) (h : S.Gap → R)
    (k : C × Bool) (i : Fin (S.numEvents k.1 + 1)) :
    S.bottomHole s h (.corner (k.1, !k.2) i) =
      h (.corner k i) - if hb : S.band k.1 = true then s ⟨(k.1, !k.2), hb⟩ else 0 := by
  obtain ⟨c, _ | _⟩ := k <;> rfl

/-- The partial sums end with the sum. -/
theorem partialSum_last {R : Type*} [AddCommMonoid R] {n : ℕ} (f : Fin n → R) :
    Fin.partialSum f (Fin.last n) = ∑ i, f i := by
  rw [Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp), List.sum_ofFn]

end Marks

namespace State

variable (S : State F) {R : Type*}

/-- A sign: constant on the regions of the upper sphere, changing at each point, of square
one. -/
structure IsSign [Ring R] (ε : S.Gap → R) : Prop where
  region : ∀ g g', S.TopRegionStep g g' → ε g = ε g'
  face : ∀ p, ε (S.faceAfter p) = -ε (S.faceBefore p)
  hole : ∀ p, ε (S.holeAfter p) = -ε (S.holeBefore p)
  mul_self : ∀ g, ε g * ε g = 1

/-- The jump at a band point. -/
def bandJump [Mul R] (ε : S.Gap → R) (x : S.Point → R) (b : S.BandPoint) : R :=
  ε (.corner b.1 0) * x (.inr b)

/-- A potential for the weights `x` of the curves of the upper sphere. -/
structure IsTopPotential [Ring R] (ε : S.Gap → R) (x : S.TopPoint → R) (h : S.Gap → R) :
    Prop where
  step : ∀ a b, S.TopStep (.inl a) (.inl b) → x a = x b
  faceSeam : ∀ g g', S.FaceSeam g g' → h g = h g'
  holeSeam : ∀ g g', S.HoleSeam g g' → h g = h g'
  glue : ∀ g g', S.TopGlue g g' → h g = h g'
  face : ∀ p, h (S.faceAfter p) = h (S.faceBefore p) + ε (S.faceBefore p) * x (.inl p)
  hole : ∀ p, h (S.holeAfter p) = h (S.holeBefore p) + ε (S.holeBefore p) * x (S.holeTop p)

/-- A potential for the weights `x` of the curves of the lower sphere, given on the white gaps
and the black sides. -/
structure IsBottomPotential [Ring R] (ε : S.Gap → R) (x : S.Point → R) (h : S.Gap → R) :
    Prop where
  step : ∀ a b, S.BottomStep a b → x a = x b
  faceSeam : ∀ g g', S.FaceSeam g g' → h g = h g'
  holeSeam : ∀ g g', S.HoleSeam g g' →
    S.bottomHole (S.bandJump ε x) h g = S.bottomHole (S.bandJump ε x) h g'
  glue : ∀ (e : C × Bool) (j : Fin (S.numEnds e)) (i : Fin (S.numLetters e + 1)),
    (i : ℕ) = j + (if S.band e.1 then 1 else 0) →
      h (.whiteSide e j.castSucc) = h (.blackSide e i)
  face : ∀ p, h (S.faceAfter p) = h (S.faceBefore p) - ε (S.faceBefore p) * x (.inl (.inl p))
  hole : ∀ p, S.bottomHole (S.bandJump ε x) h (S.holeAfter p) =
    S.bottomHole (S.bandJump ε x) h (S.holeBefore p) +
      ε (S.holeBefore p) * x (.inl (S.holeBottom p))

variable {S} [CommRing R] {ε : S.Gap → R}

namespace IsSign

variable (hε : S.IsSign ε)

include hε in
/-- A ring homomorphism carries a sign to a sign. -/
theorem map {R' : Type*} [CommRing R'] (f : R →+* R') : S.IsSign fun g => f (ε g) where
  region g g' hg := congrArg f (hε.region g g' hg)
  face p := by simp only [hε.face p, map_neg]
  hole p := by simp only [hε.hole p, map_neg]
  mul_self g := by simp only [← map_mul, hε.mul_self g, map_one]

include hε in
/-- The sign before a chord in a white face is opposite at its two ends. -/
theorem faceMate (p : S.FaceItem) :
    ε (S.faceBefore (S.faceMate p)) = -ε (S.faceBefore p) := by
  rw [hε.region _ _ (.inl (.inr ⟨S.faceMate p, rfl, rfl⟩)), S.faceMate_mate, hε.face]

include hε in
/-- The sign before a chord in a black face is opposite at its two ends. -/
theorem holeMate (p : S.HoleItem) :
    ε (S.holeBefore (S.holeMate p)) = -ε (S.holeBefore p) := by
  rw [hε.region _ _ (.inr (.inl (.inr ⟨S.holeMate p, rfl, rfl⟩))), S.holeMate_mate, hε.hole]

include hε in
/-- The sign changes along the vertical arc. -/
theorem corner_succ (k : C × Bool) (j : Fin (S.numEvents k.1)) :
    ε (.corner k j.succ) = -ε (.corner k j.castSucc) := hε.face (.inr ⟨k, j⟩)

include hε in
/-- The sign changes along the white side of an edge. -/
theorem whiteSide_succ (e : C × Bool) (j : Fin (S.numEnds e)) :
    ε (.whiteSide e j.succ) = -ε (.whiteSide e j.castSucc) := by
  have := hε.face (.inl ⟨e, j⟩)
  simp only [Marks.faceAfter, Marks.faceBefore] at this
  rw [this, neg_neg]

include hε in
/-- The sign changes along the black side of an edge. -/
theorem blackSide_succ (e : C × Bool) (l : Fin (S.numLetters e)) :
    ε (.blackSide e l.succ) = -ε (.blackSide e l.castSucc) := hε.hole (.inl ⟨e, l⟩)

include hε in
/-- The sign at the start of the black side is that of its corner. -/
theorem blackSide_zero (k : C × Bool) : ε (.blackSide k 0) = ε (.corner k 0) :=
  (hε.region _ _ (.inr (.inl (.inl (.over k))))).symm

include hε in
/-- The sign at the start of a white side is that of the corner across. -/
theorem whiteSide_zero (k : C × Bool) :
    ε (.whiteSide k 0) = ε (.corner (k.1, !k.2) 0) := by
  have h := hε.region _ _ (.inl (.inl (.over (Frame.flip k))))
  rwa [Frame.flip_flip, Frame.flip_apply] at h

include hε in
/-- The sign at the end of a white side is that of its corner. -/
theorem whiteSide_last (e : C × Bool) :
    ε (.whiteSide e (Fin.last _)) = ε (.corner (F.under e) (Fin.last _)) := by
  have h := hε.region _ _ (.inl (.inl (.under (F.under e))))
  rw [F.under.symm_apply_apply] at h
  exact h.symm

include hε in
/-- The sign at the end of a black side is that of its corner. -/
theorem hole_last (e : C × Bool) :
    ε (.blackSide e (Fin.last _)) = ε (.corner (F.under e) (Fin.last _)) :=
  hε.region _ _ (.inr (.inl (.inl (.under e))))

include hε in
/-- The two corners at a band have one sign. -/
theorem corner_flip_band {k : C × Bool} (hb : S.band k.1 = true) :
    ε (.corner (k.1, !k.2) 0) = ε (.corner k 0) := by
  rw [← hε.whiteSide_zero, ← hε.blackSide_zero]
  exact (hε.region _ _ (.inr (.inr (.rung k 0 0 (by rw [S.listLength_band hb]; omega)
    (by simp [hb]))))).symm

include hε in
/-- At an open crossing the corners of one height have opposite signs. -/
theorem corner_flip_open {k : C × Bool} (hb : S.band k.1 = false) :
    ∀ i : Fin (S.numEvents k.1 + 1), ε (.corner (k.1, !k.2) i) = -ε (.corner k i) := by
  refine Fin.induction ?_ fun j ih => ?_
  · rw [← hε.whiteSide_zero, ← hε.blackSide_zero]
    by_cases h0 : S.numEnds k = 0
    · have hl : S.numLetters k = 1 := S.numLetters_of_zero (by rw [S.listLength_open hb, h0])
      have h1 : Fin.last (S.numLetters k) = (⟨0, by omega⟩ : Fin (S.numLetters k)).succ :=
        Fin.ext (by simp [hl])
      have h2 : (0 : Fin (S.numEnds k + 1)) = Fin.last _ := Fin.ext (by simp [h0])
      rw [h2, ← hε.region _ _ (.inr (.inr (.last k))), h1, hε.blackSide_succ]
      rfl
    · have hL : S.listLength k ≠ 0 := by rw [S.listLength_open hb]; exact h0
      have h := hε.region _ _ (.inr (.inr (.rung k 0 (⟨0, by omega⟩ : Fin (S.numEnds k)).succ hL
        (by simp [hb]))))
      rw [h, hε.whiteSide_succ, neg_neg]
      rfl
  · exact (hε.corner_succ (k.1, !k.2) j).trans (by rw [hε.corner_succ k j, ← ih])

end IsSign

variable [Fintype C] [IsDomain R] {x : S.TopPoint → R} {y : S.Point → R} {h : S.Gap → R}

/-- A potential of the upper sphere is constant on each region. -/
theorem IsTopPotential.eq_of_topRegionStep (hS : S.IsNonCrossing) (hε : S.IsSign ε)
    (hh : S.IsTopPotential ε x h) {g g' : S.Gap} (hgg : S.TopRegionStep g g') : h g = h g' := by
  rcases hgg with hgg | hgg | hgg
  · refine ArcSystem.eq_of_faceStep hS.1 h hh.faceSeam (fun p => ?_) hgg
    rw [hh.face, hh.face, hε.faceMate,
      hh.step (.inl (S.faceMate p)) (.inl p) (.inl ⟨S.faceMate p, rfl, by rw [S.faceMate_mate]⟩)]
    ring
  · refine S.eq_of_holeStep hS h hh.holeSeam (fun p => ?_) hgg
    rw [hh.hole, hh.hole, hε.holeMate,
      hh.step (S.holeTop (S.holeMate p)) (S.holeTop p)
        (.inr (.inr ⟨S.holeMate p, rfl, by rw [S.holeMate_mate]⟩))]
    ring
  · exact hh.glue _ _ hgg

/-- A potential of the lower sphere is constant on the pieces of the white faces. -/
theorem IsBottomPotential.eq_of_faceStep (hS : S.IsNonCrossing) (hε : S.IsSign ε)
    (hh : S.IsBottomPotential ε y h) {g g' : S.Gap} (hgg : S.FaceStep g g') : h g = h g' := by
  refine ArcSystem.eq_of_faceStep hS.1 h hh.faceSeam (fun p => ?_) hgg
  rw [hh.face, hh.face, hε.faceMate,
    hh.step (.inl (.inl (S.faceMate p))) (.inl (.inl p))
      (.inl ⟨S.faceMate p, rfl, by rw [S.faceMate_mate]⟩)]
  ring

omit [IsDomain R] in
/-- A potential of the upper sphere without weights is constant. -/
theorem IsTopPotential.const (hF : F.IsSpherical) (hh : S.IsTopPotential ε 0 h) (g g' : S.Gap) :
    h g = h g' :=
  S.eq_of_top_invariant hF h hh.faceSeam hh.holeSeam (fun p => by simpa using (hh.face p).symm)
    (fun p => by simpa using (hh.hole p).symm) g g'

omit [IsDomain R] in
/-- A potential of the lower sphere without weights is constant. -/
theorem IsBottomPotential.const (hF : F.IsSpherical) (hh : S.IsBottomPotential ε 0 h)
    (g g' : S.Gap) : h g = h g' := by
  have h0 : ∀ k i, S.bottomHole (S.bandJump ε 0) h (.corner k i) =
      h (.corner (k.1, !k.2) i) := fun k i => by
    simp [Marks.bottomHole, bandJump]
  refine S.eq_of_bottom_invariant hF h hh.faceSeam (fun e => ?_) (fun e => ?_)
    (fun p => by simpa using (hh.face p).symm) (fun l => ?_) g g'
  · exact ((h0 e 0).symm.trans (hh.holeSeam _ _ (.over e))).symm
  · exact (hh.holeSeam _ _ (.under e)).trans (h0 _ _)
  · exact ((hh.hole (.inl l)).trans (by simp [Marks.bottomHole, Marks.holeBefore])).symm

end State

end Canon.Flyping
