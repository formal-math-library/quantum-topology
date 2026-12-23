import Canon.Other.Proofs.Lemmas.Knot.Flyping.Existence
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The points on the link of a state are connected

The arcs of both spheres, the two sides of each event and the two band points of each band join
all points on or next to the link. The indicator of a class is a weight of both spheres whose
two potentials differ by a function of the black faces; this function is harmonic, so it is
constant, and then the class holds along every edge and across every crossing.

## Main results

* `Canon.Flyping.State.boundary_invariant`
-/

namespace Canon.Flyping

open Finset

variable {C : Type*} {F : Frame C}

namespace Marks

variable {S : Marks F}

/-- A property that each link of a list passes on holds at all points of an edge or at none. -/
theorem edge_invariant {P : S.Point → Prop}
    (htop : ∀ a b, S.TopLink a b → (P a ↔ P b)) (hbot : ∀ a b, S.BottomLink a b → (P a ↔ P b))
    (e : C × Bool) :
    (∀ i, P (S.listPoint e i) ↔ P (S.firstPoint e)) ∧
      (∀ l, P (.inl (.inr ⟨e, l⟩)) ↔ P (S.firstPoint e)) ∧
        (P (S.lastPoint e) ↔ P (S.firstPoint e)) := by
  by_cases hL : S.listLength e = 0
  · have hl := S.numLetters_of_zero hL
    refine ⟨fun i => absurd i.isLt (by omega), fun l => ?_, ?_⟩
    · rw [show l = ⟨0, by omega⟩ from Fin.ext (by have := l.isLt; simp only; omega)]
      rw [firstPoint, dif_pos hL]
    · rw [firstPoint, lastPoint, dif_pos hL, dif_pos hL]
  · have hl := S.numLetters_of_ne hL
    have hf : S.firstPoint e = S.listPoint e ⟨0, by omega⟩ := dif_neg hL
    have key : ∀ (n : ℕ) (h : n < S.listLength e),
        P (S.listPoint e ⟨n, h⟩) ↔ P (S.firstPoint e) := by
      intro n
      induction n with
      | zero => intro _; rw [hf]
      | succ n ih =>
        intro h
        rw [← ih (by omega)]
        exact (htop _ _ (.rung ⟨e, ⟨n, by omega⟩⟩ h)).symm.trans
          (hbot _ _ (.rung ⟨e, ⟨n, by omega⟩⟩ (by simp only; omega)))
    refine ⟨fun i => key i i.isLt, fun l => ?_, ?_⟩
    · exact (hbot _ _ (.rung ⟨e, l⟩
        (show (l : ℕ) < S.listLength e by have := l.isLt; omega))).trans (key _ _)
    · rw [lastPoint, dif_neg hL]
      exact key _ _

end Marks

namespace State

variable [Fintype C] {S : State F} {R : Type*} [CommRing R] {ε : S.Gap → R}

omit [Fintype C] in
/-- Equal weights of both spheres with equal values at the two sides of each event give two
potentials that differ on the black gaps by a function of the black faces. -/
theorem IsTopPotential.sub_bottomHole {x : S.TopPoint → R} {y : S.Point → R}
    {h h' : S.Gap → R} (hh : S.IsTopPotential ε x h)
    (hh' : S.IsBottomPotential ε y h')
    (hxy : ∀ p, x (S.holeTop p) = y (.inl (S.holeBottom p))) :
    let D := fun g => h g - S.bottomHole (S.bandJump ε y) h' g
    (∀ k i, D (.corner k i) = D (.corner k 0)) ∧
      (∀ e i, D (.blackSide e i) = D (.corner e 0)) ∧
      ∀ k l, F.blackFace k = F.blackFace l → D (.corner k 0) = D (.corner l 0) := by
  intro D
  exact S.eq_of_hole_invariant D
    (fun g g' hg => by simp only [D, hh.holeSeam g g' hg, hh'.holeSeam g g' hg])
    (fun p => by simp only [D, hh.hole p, hh'.hole p, hxy p]; ring)

variable {x : S.Point → R} {h h' : S.Gap → R}

omit [Fintype C] in
/-- At an open crossing the two corners of the upper sphere differ by the first point. -/
theorem IsTopPotential.corner_sub_open (hε : S.IsSign ε)
    (hh : S.IsTopPotential ε (fun p => x (.inl p)) h) {k : C × Bool}
    (hb : S.band k.1 = false) :
    h (.corner k 0) - h (.corner (k.1, !k.2) 0) = -(ε (.corner k 0) * x (S.firstPoint k)) := by
  have hw : h (.whiteSide k 0) = h (.corner (k.1, !k.2) 0) := by
    have := hh.faceSeam _ _ (.over (Frame.flip k))
    rwa [Frame.flip_flip, Frame.flip_apply] at this
  rw [← hw, hh.holeSeam _ _ (.over k), ← hε.blackSide_zero]
  by_cases h0 : S.numEnds k = 0
  · have hL : S.listLength k = 0 := by rw [S.listLength_open hb, h0]
    have hl := S.numLetters_of_zero hL
    have h1 : Fin.last (S.numLetters k) = (⟨0, by omega⟩ : Fin (S.numLetters k)).succ :=
      Fin.ext (by simp [hl])
    have h2 : Fin.last (S.numEnds k) = 0 := Fin.ext (by simp [h0])
    have hg := hh.glue _ _ (.last k)
    have hj := hh.hole (.inl ⟨k, ⟨0, by omega⟩⟩)
    rw [h1, h2] at hg
    simp only [Marks.holeAfter, Marks.holeBefore, Marks.holeTop, Sum.elim_inl, Fin.castSucc_mk,
      Fin.zero_eta] at hj
    rw [show S.firstPoint k = .inl (.inr ⟨k, ⟨0, by omega⟩⟩) from dif_pos hL, ← hg, hj]
    ring
  · have hL : S.listLength k ≠ 0 := by rw [S.listLength_open hb]; exact h0
    let j : Fin (S.numEnds k) := ⟨0, by omega⟩
    have hp : S.firstPoint k = .inl (.inl (.inl ⟨k, j⟩)) :=
      (dif_neg hL).trans (S.listPoint_eq_endpoint k _ _ (by simp [hb, j]))
    have hg := hh.glue _ _ (.rung k 0 j.succ hL (by simp [hb, j]))
    have hs := hε.region _ _ (.inr (.inr (.rung k 0 j.succ hL (by simp [hb, j]))))
    have hj := hh.face (.inl ⟨k, j⟩)
    simp only [Marks.faceAfter, Marks.faceBefore] at hj
    rw [hp, hg, hs, show (0 : Fin (S.numEnds k + 1)) = j.castSucc from Fin.ext (by simp [j]), hj]
    ring

omit [Fintype C] in
/-- The two corners at a band lie in one region of the upper sphere. -/
theorem IsTopPotential.corner_band {x : S.TopPoint → R} (hh : S.IsTopPotential ε x h)
    {k : C × Bool} (hb : S.band k.1 = true) :
    h (.corner (k.1, !k.2) 0) = h (.corner k 0) := by
  have := hh.faceSeam _ _ (.over (Frame.flip k))
  rw [Frame.flip_flip, Frame.flip_apply] at this
  rw [← this, hh.holeSeam _ _ (.over k)]
  exact (hh.glue _ _ (.rung k 0 0 (by rw [S.listLength_band hb]; omega) (by simp [hb]))).symm

omit [Fintype C] in
/-- The white and the black side at the under end of an edge differ in the lower sphere by its
last point. -/
theorem IsBottomPotential.whiteSide_last_sub (hε : S.IsSign ε)
    (hh : S.IsBottomPotential ε x h) (e : C × Bool) :
    h (.whiteSide e (Fin.last _)) - h (.blackSide e (Fin.last _)) =
      ε (.whiteSide e (Fin.last _)) * x (S.lastPoint e) := by
  by_cases h0 : S.numEnds e = 0
  · have h2 : Fin.last (S.numEnds e) = 0 := Fin.ext (by simp [h0])
    have hw : h (.whiteSide e 0) = h (.corner (e.1, !e.2) 0) := by
      have := hh.faceSeam _ _ (.over (Frame.flip e))
      rwa [Frame.flip_flip, Frame.flip_apply] at this
    have hb0 := hh.holeSeam _ _ (.over e)
    simp only [Marks.bottomHole] at hb0
    rw [h2]
    by_cases hb : S.band e.1 = true
    · have hL : S.listLength e = 1 := by rw [S.listLength_band hb, h0]
      have h1 : Fin.last (S.numLetters e) = 0 :=
        Fin.ext (by simp [S.numLetters_of_ne (show S.listLength e ≠ 0 by omega), hL])
      have hp : S.lastPoint e = .inr ⟨e, hb⟩ := by
        rw [Marks.lastPoint, dif_neg (by omega)]
        exact S.listPoint_eq_bandPoint e _ hb (by simp [hL])
      simp only [dif_pos hb, bandJump] at hb0
      rw [h1, hp, hw, ← hb0, hε.whiteSide_zero, hε.corner_flip_band hb]
      ring
    · rw [Bool.not_eq_true] at hb
      have hL : S.listLength e = 0 := by rw [S.listLength_open hb, h0]
      have hl := S.numLetters_of_zero hL
      have h1 : Fin.last (S.numLetters e) = (⟨0, by omega⟩ : Fin (S.numLetters e)).succ :=
        Fin.ext (by simp [hl])
      have hsign := hε.region _ _ (.inr (.inr (.last e)))
      rw [h1, hε.blackSide_succ, h2] at hsign
      have hj := hh.hole (.inl ⟨e, ⟨0, by omega⟩⟩)
      simp only [Marks.bottomHole, Marks.holeAfter, Marks.holeBefore, Marks.holeBottom,
        Sum.elim_inl, Fin.castSucc_mk, Fin.zero_eta] at hj
      simp only [hb, Bool.false_eq_true, dif_neg, not_false_eq_true, sub_zero] at hb0
      rw [show S.lastPoint e = .inl (.inr ⟨e, ⟨0, by omega⟩⟩) from dif_pos hL, h1, hw, hb0, hj,
        ← hsign]
      simp only [Fin.castSucc_mk, Fin.zero_eta]
      ring
  · have hL : S.listLength e ≠ 0 := by simp only [Marks.listLength]; omega
    let j : Fin (S.numEnds e) := ⟨S.numEnds e - 1, by omega⟩
    have hj : Fin.last (S.numEnds e) = j.succ := Fin.ext (by simp [j]; omega)
    have hp : S.lastPoint e = .inl (.inl (.inl ⟨e, j⟩)) := by
      rw [Marks.lastPoint, dif_neg hL]
      exact S.listPoint_eq_endpoint e _ _ (by simp only [j, Marks.listLength]; omega)
    have hg := hh.glue e j (Fin.last _)
      (by simp only [Fin.val_last, S.numLetters_of_ne hL, Marks.listLength, j]; omega)
    have hjump := hh.face (.inl ⟨e, j⟩)
    simp only [Marks.faceAfter, Marks.faceBefore] at hjump
    rw [hj, hp, ← hg, hjump]
    ring

omit [Fintype C] in
/-- The two white corners at a band lie in one region of the lower sphere. -/
theorem IsBottomPotential.corner_band (hε : S.IsSign ε) (hh : S.IsBottomPotential ε x h)
    {k : C × Bool} (hb : S.band k.1 = true) :
    h (.corner (k.1, !k.2) 0) = h (.corner k 0) := by
  have hn : Fin.last (S.numEvents k.1) = 0 := S.fin_eq_zero_of_band hb _
  have hw := hh.whiteSide_last_sub hε (F.under.symm k)
  have hf := hh.faceSeam _ _ (.under k)
  have hs := hh.holeSeam _ _ (.under (F.under.symm k))
  have hsl := hε.whiteSide_last (F.under.symm k)
  rw [F.under.apply_symm_apply] at hs hsl
  simp only [Marks.bottomHole, dif_pos hb, bandJump, hn] at hs hf
  rw [hsl, hn, hh.step _ _ (.inr (.inl (.toBand k hb)))] at hw
  linear_combination -hs - hf - hw

omit [Fintype C] in
/-- Twice the change along a black side is a multiple of the change of the sign, when the
letters of the edge have one weight. -/
theorem IsTopPotential.two_mul_blackSide_sub (hε : S.IsSign ε)
    (hh : S.IsTopPotential ε (fun p => x (.inl p)) h) (e : C × Bool) {a : R}
    (ha : ∀ l, x (.inl (.inr ⟨e, l⟩)) = a) (i : Fin (S.numLetters e + 1)) :
    2 * (h (.blackSide e i) - h (.blackSide e 0)) =
      a * (ε (.blackSide e 0) - ε (.blackSide e i)) := by
  induction i using Fin.induction with
  | zero => ring
  | succ l ih =>
    have hj := hh.hole (.inl ⟨e, l⟩)
    simp only [Marks.holeAfter, Marks.holeBefore, Marks.holeTop, Sum.elim_inl, ha] at hj
    rw [hj, hε.blackSide_succ]
    linear_combination ih

omit [Fintype C] in
/-- The two corners of an open crossing of the upper sphere move in opposite ways. -/
theorem IsTopPotential.corner_add_open (hε : S.IsSign ε)
    (hh : S.IsTopPotential ε (fun p => x (.inl p)) h)
    (hx : ∀ v, x (.inl (.inl (.inr (S.eventFlip v)))) = x (.inl (.inl (.inr v))))
    {k : C × Bool} (hb : S.band k.1 = false) (i : Fin (S.numEvents k.1 + 1)) :
    h (.corner k i) + h (.corner (k.1, !k.2) i) = h (.corner k 0) + h (.corner (k.1, !k.2) 0) :=
  Marks.eq_zero_of_eq_succ
    (fun i : Fin (S.numEvents k.1 + 1) => h (.corner k i) + h (.corner (k.1, !k.2) i))
    (fun j => by
      have h1 := hh.face (.inr ⟨k, j⟩)
      have h2 := hh.face (.inr ⟨(k.1, !k.2), j⟩)
      have h3 : x (.inl (.inl (.inr ⟨(k.1, !k.2), j⟩))) = x (.inl (.inl (.inr ⟨k, j⟩))) :=
        hx ⟨k, j⟩
      simp only [Marks.faceAfter, Marks.faceBefore] at h1 h2
      rw [h1, h2, hε.corner_flip_open hb j.castSucc, h3]
      ring) i

omit [Fintype C] in
/-- For weights that agree at the two sides of each event and at the two band points of each band
the differences of the potentials at the two black corners of a crossing are given by the first
and the last points and by the change along the vertical arc. -/
theorem IsTopPotential.crossing_sub (hε : S.IsSign ε)
    (hh : S.IsTopPotential ε (fun p => x (.inl p)) h) (hh' : S.IsBottomPotential ε x h')
    (hflip : ∀ v, x (.inl (.inl (.inr (S.eventFlip v)))) = x (.inl (.inl (.inr v))))
    (k : C × Bool)
    (hband : ∀ hb : S.band k.1 = true, x (.inr ⟨(k.1, !k.2), hb⟩) = x (.inr ⟨k, hb⟩)) :
    (h (.corner k 0) - S.bottomHole (S.bandJump ε x) h' (.corner k 0)) -
      (h (.corner (k.1, !k.2) 0) - S.bottomHole (S.bandJump ε x) h' (.corner (k.1, !k.2) 0)) =
    ε (.corner k (Fin.last _)) * x (S.lastPoint (F.under.symm k)) -
      ε (.corner k 0) * x (S.firstPoint k) +
        2 * (h (.corner k (Fin.last _)) - h (.corner k 0)) := by
  obtain ⟨hDc, -, -⟩ := hh.sub_bottomHole hh' (by
    rintro (l | v)
    exacts [rfl, (hflip v).symm])
  have h3 := hDc k (Fin.last _)
  have h4 := hDc (k.1, !k.2) (Fin.last (S.numEvents k.1))
  have hw := hh'.whiteSide_last_sub hε (F.under.symm k)
  have hf := hh'.faceSeam _ _ (.under k)
  have hs := hh'.holeSeam _ _ (.under (F.under.symm k))
  have hsl := hε.whiteSide_last (F.under.symm k)
  rw [F.under.apply_symm_apply] at hs hsl
  rw [hsl] at hw
  simp only [S.bottomHole_flip] at h4 ⊢
  by_cases hb : S.band k.1 = true
  · have hn : Fin.last (S.numEvents k.1) = 0 := S.fin_eq_zero_of_band hb _
    have hfirst : S.firstPoint k = .inr ⟨k, hb⟩ :=
      (dif_neg (by rw [S.listLength_band hb]; omega)).trans (S.listPoint_eq_bandPoint k _ hb rfl)
    have hlast : x (S.lastPoint (F.under.symm k)) = x (.inr ⟨k, hb⟩) :=
      hh'.step _ _ (.inr (.inl (.toBand k hb)))
    have htop := hh.corner_band hb
    have hbot := hh'.corner_band hε hb
    simp only [Marks.bottomHole, dif_pos hb, bandJump, hn, hband hb, hfirst, hlast, htop, hbot,
      hε.corner_flip_band hb]
    ring
  · rw [Bool.not_eq_true] at hb
    have h1 := hh.corner_sub_open hε hb
    have h2 := hh.corner_add_open hε hflip hb (Fin.last _)
    simp only [Marks.bottomHole, hb, Bool.false_eq_true, dif_neg, not_false_eq_true,
      sub_zero] at h3 h4 hs ⊢
    linear_combination -h3 + h4 + h1 + hw - h2 + hf + hs

omit [Fintype C] in
/-- For weights constant on each edge the expression of `crossing_sub` telescopes round a black
face. -/
theorem IsTopPotential.crossing_telescope (hε : S.IsSign ε)
    (hh : S.IsTopPotential ε (fun p => x (.inl p)) h) (k : C × Bool) {a : R}
    (ha : ∀ l, x (.inl (.inr ⟨k, l⟩)) = a) :
    ε (.corner (F.under k) (Fin.last _)) * a - ε (.corner k 0) * a +
        2 * (h (.corner (F.under k) (Fin.last _)) - h (.corner (F.under k) 0)) =
      2 * (h (.corner k 0) - h (.corner (F.under k) 0)) := by
  have h1 := hh.two_mul_blackSide_sub hε k ha (Fin.last _)
  rw [hε.blackSide_zero, hε.hole_last, ← hh.holeSeam _ _ (.over k),
    hh.holeSeam _ _ (.under k)] at h1
  linear_combination h1

/-- **The link is connected.** A property that is passed on along the arcs of both spheres,
between the two sides of each event and between the band points of each band holds at all points
on or next to the link or at none. -/
theorem boundary_invariant (hF : F.IsSpherical) (hS : S.IsNonCrossing) {P : S.Point → Prop}
    (hstep : ∀ a b, S.AnyStep a b → (P a ↔ P b))
    (hband : ∀ c (hb : S.band c = true), P (.inr ⟨(c, false), hb⟩) ↔ P (.inr ⟨(c, true), hb⟩))
    {a b : S.Point} (ha : S.IsBoundaryPoint a) (hb : S.IsBoundaryPoint b) : P a ↔ P b := by
  classical
  obtain ⟨σ, hε⟩ := exists_parity hF hS
  let χ : S.Point → ℤ := fun p => if P p then 1 else 0
  have hχ : ∀ {a b}, S.AnyStep a b → χ a = χ b := fun h => by simp only [χ, hstep _ _ h]
  obtain ⟨h, hh⟩ := exists_isTopPotential hF hε (fun p => χ (.inl p))
    fun _ _ h => hχ (.inl h)
  obtain ⟨h', hh'⟩ := exists_isBottomPotential hF hε χ fun _ _ h => hχ (.inr (.inl h))
  have hflip : ∀ v, χ (.inl (.inl (.inr (S.eventFlip v)))) = χ (.inl (.inl (.inr v))) :=
    fun v => (hχ (.inr (.inr ⟨v, rfl, rfl⟩))).symm
  have hxy : ∀ p, χ (.inl (S.holeTop p)) = χ (.inl (S.holeBottom p)) := by
    rintro (l | v)
    exacts [rfl, (hflip v).symm]
  obtain ⟨hDc, -, hDk⟩ := hh.sub_bottomHole hh' hxy
  have hedge := S.edge_invariant (P := P) (fun a b h => hstep a b (.inl (.inr (.inl h))))
    (fun a b h => hstep a b (.inr (.inl (.inr (.inl h)))))
  let X : C × Bool → ℤ := fun e => χ (S.firstPoint e)
  have hlast : ∀ e, χ (S.lastPoint e) = X e := fun e => by simp only [χ, X, (hedge e).2.2]
  have hletter : ∀ e l, χ (.inl (.inr ⟨e, l⟩)) = X e := fun e l => by
    simp only [χ, X, (hedge e).2.1 l]
  have hbandX : ∀ e (hb : S.band e.1 = true), χ (.inr ⟨e, hb⟩) = X e := fun e hb => by
    have hL : S.listLength e ≠ 0 := by rw [S.listLength_band hb]; omega
    simp only [χ, X, ← (hedge e).1 ⟨0, by omega⟩,
      S.listPoint_eq_bandPoint e ⟨0, by omega⟩ hb rfl]
  have hband' : ∀ k (hb : S.band k.1 = true),
      χ (.inr ⟨(k.1, !k.2), hb⟩) = χ (.inr ⟨k, hb⟩) := by
    rintro ⟨c, b⟩ hb
    cases b <;> simp only [χ, Bool.not_false, Bool.not_true, hband c hb]
  let d : C × Bool → ℤ := fun k =>
    h (.corner k 0) - S.bottomHole (S.bandJump (fun g => 1 - 2 * σ g) χ) h' (.corner k 0)
  let T : C × Bool → ℤ := fun k =>
    (1 - 2 * σ (.corner k (Fin.last _))) * X (F.under.symm k) -
      (1 - 2 * σ (.corner k 0)) * X k + 2 * (h (.corner k (Fin.last _)) - h (.corner k 0))
  have hdT : ∀ k, d k - d (k.1, !k.2) = T k := fun k => by
    refine (hh.crossing_sub hε hh' hflip k fun hb => hband' k hb).trans ?_
    simp only [T, hlast, X]
  have hTsum : ∀ r, ∑ k with F.blackFace k = r, T k = 0 := by
    intro r
    have hpair : ∀ k ∈ univ.filter (fun k => F.blackFace k = r), T (F.under k) -
        ((1 - 2 * σ (.corner k 0)) * X k - (1 - 2 * σ (.corner (F.under k) 0)) * X (F.under k)) =
          2 * h (.corner k 0) - 2 * h (.corner (F.under k) 0) := fun k _ => by
      have h1 := hh.crossing_telescope hε k (hletter k)
      simp only [T, F.under.symm_apply_apply]
      linear_combination h1
    have h2 := Finset.sum_congr rfl hpair
    simp only [Finset.sum_sub_distrib] at h2
    rw [F.sum_blackFace_under T, F.sum_blackFace_under (fun k => 2 * h (.corner k 0)),
      F.sum_blackFace_under (fun k => (1 - 2 * σ (.corner k 0)) * X k)] at h2
    simpa using h2
  have horth : ∑ k, d k * T k = 0 := by
    rw [← Finset.sum_fiberwise univ F.blackFace]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hr : ∀ k ∈ univ.filter (fun k => F.blackFace k = r), d k * T k = d r.out * T k := by
      intro k hk
      rw [show d k = d r.out from
        hDk k r.out ((Finset.mem_filter.1 hk).2.trans (Quotient.out_eq r).symm)]
    rw [Finset.sum_congr rfl hr, ← Finset.mul_sum, hTsum, mul_zero]
  have hzero : ∀ k, T k = 0 := by
    have hsq : ∑ k, T k * T k = 0 := by
      have e : ∑ k, d (k.1, !k.2) * T k = -∑ k, d k * T k := by
        rw [← Equiv.sum_comp Frame.flip, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Frame.flip_apply, Bool.not_not, ← hdT]
        ring
      calc ∑ k, T k * T k = ∑ k, (d k * T k - d (k.1, !k.2) * T k) :=
            Finset.sum_congr rfl fun k _ => by rw [← hdT]; ring
        _ = 0 := by rw [Finset.sum_sub_distrib, e, horth, neg_zero, sub_zero]
    intro k
    exact mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (T k)).1 hsq k (mem_univ k))
  have hprev : ∀ k, X (F.under.symm k) = X k := by
    intro k
    have h0 := hzero k
    have hX : ∀ e, X e = 0 ∨ X e = 1 := fun e => by simp only [X, χ]; split_ifs <;> simp
    simp only [T] at h0
    rcases hX (F.under.symm k) with e | e <;> rcases hX k with e' | e' <;>
      simp only [e, e', mul_zero, mul_one] at h0 ⊢ <;> omega
  have hu : ∀ k, X (F.under k) = X k := fun k => by
    rw [← hprev (F.under k), F.under.symm_apply_apply]
  have hf : ∀ k, X (Frame.flip k) = X k := by
    rintro ⟨c, b⟩
    rcases Bool.eq_false_or_eq_true (S.band c) with hb | hb
    · have := hband' (c, b) hb
      rwa [hbandX, hbandX] at this
    · have h := hχ (.inl (.inr (.inl (Marks.TopLink.across (S := S.toMarks) c hb))))
      cases b
      exacts [h.symm, h]
  have key : ∀ a, S.IsBoundaryPoint a → ∃ e, χ a = X e := by
    rintro (((⟨e, j⟩ | v) | ⟨e, l⟩) | ⟨e, hb⟩) ha
    · refine ⟨e, ?_⟩
      have hi : (j : ℕ) + (if S.band e.1 then 1 else 0) < S.listLength e := by
        have := j.isLt; simp only [Marks.listLength]; omega
      simp only [χ, X, ← (hedge e).1 ⟨_, hi⟩, S.listPoint_eq_endpoint e ⟨_, hi⟩ j rfl]
    · exact ha.elim
    · exact ⟨e, hletter e l⟩
    · exact ⟨e, hbandX e hb⟩
  obtain ⟨e, he⟩ := key a ha
  obtain ⟨e', he'⟩ := key b hb
  have := he.trans ((Frame.eq_of_invariant hF X hu hf e e').trans he'.symm)
  simp only [χ] at this
  by_cases h1 : P a <;> by_cases h2 : P b <;> simp only [h1, h2, if_true, if_false] at this ⊢ <;>
    omega

end State

end Canon.Flyping
