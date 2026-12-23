/-
The last stage of the bend of a braid: lanes under nested turns.
-/
import Canon.Lemmas.Skein.SLnCounit.InteriorBendStages
import Canon.Lemmas.Skein.SLnCounit.InteriorTurnDiagram
import Canon.Lemmas.Skein.SLnCounit.LaneEntries
import Canon.RibbonGraph.Stack

/-!
# Lanes under nested turns

The last stage of the bend of a positive braid is cut at the middle level of the cube. Below it
are lanes: those of the braid in a narrow band on the left and straight ones on the right. Above
it are nested turns.

## Main definitions

* `Skein.SLnCounit.lowerLanes`: the lanes.
* `Skein.SLnCounit.bendStart`, `Skein.SLnCounit.bendTop`: the places and tops of the turns.

## Main results

* `Skein.SLnCounit.exists_bend_isStack`: the last stage is the stack.
-/

open CategoryTheory MonoidalCategory Set Real RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {n : ℕ}

/-! ### The lanes -/

/-- The second coordinate in the narrow band of the point of the square with the second
coordinate `y`. -/
def bandPlace (y : ℝ) : ℝ :=
  1 / 18 - farScale / 3 + 2 * farScale / 3 * y

/-- The band increases. -/
theorem bandPlace_injective : Function.Injective bandPlace := fun a b h => by
  simp only [bandPlace, add_right_inj] at h
  exact mul_left_cancel₀ (by linarith [farScale_mem.1]) h

/-- The band is close to the place `1/18`. -/
theorem bandPlace_mem {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    bandPlace y ∈ Ioo (1 / 20 : ℝ) (1 / 15) := by
  obtain ⟨h0, h1⟩ := farScale_mem
  constructor <;> simp only [bandPlace] <;> nlinarith [hy.1, hy.2]

/-- The band carries the places of a strand to the places on the bottom. -/
theorem bandPlace_strand (n : ℕ) (i : Fin n) :
    bandPlace ((3 - WebPicture.strandPos n i) / 6) = horsePlace n false i := by
  simp [bandPlace, horsePlace, farPos]
  ring

/-- The places on the right are near `17/18`. -/
theorem horsePlace_true_mem (q : Fin n) : horsePlace n true q ∈ Ioo (14 / 15 : ℝ) (19 / 20) := by
  obtain ⟨h0, h1⟩ := abs_le.1 (abs_farPos_le n q)
  constructor <;> simp only [horsePlace, if_true] <;> linarith

/-- The places on the right differ. -/
theorem horsePlace_true_injective (n : ℕ) : Function.Injective (horsePlace n true) := fun q q' h => by
  simp [horsePlace] at h
  exact (strictMono_farPos n).injective h

/-- The ranks of the lanes: the heights of the braid on the left. -/
def lowerRank (n : ℕ) : Fin (n + n) → ℝ :=
  Fin.append braidHeight fun q => (q : ℝ) + 2

/-- The letters of the lanes: up on the left, down on the right. -/
def lowerLetter (n : ℕ) : Fin (n + n) → Bool :=
  Fin.append (fun _ => false) fun _ => true

/-- **The lanes below the turns**: the braid in the band, and straight ones on the right. -/
def lowerLanes (σ : Equiv.Perm (Fin n)) : Lanes (n + n) where
  pos := Fin.addCases (fun p t => (((braidLanes σ).pos p t).1, bandPlace ((braidLanes σ).pos p t).2))
    fun q _ => (1 / 2, horsePlace n true q)
  contDiff_pos i := by
    induction i using Fin.addCases with
    | left p =>
      simp only [Fin.addCases_left]
      exact ((braidLanes σ).contDiff_pos p).fst.prodMk
        (contDiff_const.add (contDiff_const.mul ((braidLanes σ).contDiff_pos p).snd))
    | right q =>
      simp only [Fin.addCases_right]
      exact contDiff_const
  pos_mem i t := by
    induction i using Fin.addCases with
    | left p =>
      have h := bandPlace_mem ((braidLanes σ).pos_mem p t).2
      simp only [Fin.addCases_left]
      exact ⟨((braidLanes σ).pos_mem p t).1, by linarith [h.1], by linarith [h.2]⟩
    | right q =>
      have h := horsePlace_true_mem q
      simp only [Fin.addCases_right]
      exact ⟨⟨by norm_num, by norm_num⟩, by linarith [h.1], by linarith [h.2]⟩
  pos_injective i j t h := by
    induction i using Fin.addCases with
    | left p =>
      induction j using Fin.addCases with
      | left p' =>
        simp only [Fin.addCases_left, Prod.mk.injEq] at h
        rw [(braidLanes σ).pos_injective p p' t (Prod.ext h.1 (bandPlace_injective h.2))]
      | right q =>
        simp only [Fin.addCases_left, Fin.addCases_right, Prod.mk.injEq] at h
        linarith [h.2, (bandPlace_mem ((braidLanes σ).pos_mem p t).2).2, (horsePlace_true_mem q).1]
    | right q =>
      induction j using Fin.addCases with
      | left p =>
        simp only [Fin.addCases_left, Fin.addCases_right, Prod.mk.injEq] at h
        linarith [h.2, (bandPlace_mem ((braidLanes σ).pos_mem p t).2).2, (horsePlace_true_mem q).1]
      | right q' =>
        simp only [Fin.addCases_right, Prod.mk.injEq] at h
        rw [horsePlace_true_injective n h.2]
  const_near := by
    obtain ⟨δ, hδ, h⟩ := (braidLanes σ).const_near
    refine ⟨δ, hδ, fun i t => ?_⟩
    induction i using Fin.addCases with
    | left p =>
      exact ⟨fun ht => by simp [(h p t).1 ht], fun ht => by simp [(h p t).2 ht]⟩
    | right q => simp only [Fin.addCases_right, implies_true, and_self]
  fst_zero i := by
    induction i using Fin.addCases with
    | left p => simp [(braidLanes σ).fst_zero p]
    | right q => simp only [Fin.addCases_right]
  fst_one i := by
    induction i using Fin.addCases with
    | left p => simp [(braidLanes σ).fst_one p]
    | right q => simp only [Fin.addCases_right]

variable (σ : Equiv.Perm (Fin n))

/-- The positions of the left lanes. -/
theorem lowerLanes_pos_left (p : Fin n) (t : ℝ) : (lowerLanes σ).pos (Fin.castAdd n p) t =
    (((braidLanes σ).pos p t).1, bandPlace ((braidLanes σ).pos p t).2) := by
  simp [lowerLanes]

/-- The positions of the right lanes. -/
theorem lowerLanes_pos_right (q : Fin n) (t : ℝ) :
    (lowerLanes σ).pos (Fin.natAdd n q) t = (1 / 2, horsePlace n true q) := by
  simp only [lowerLanes, Fin.addCases_right]

/-- The braid in the band is layered by its heights. -/
theorem layered_lowerLanes : (lowerLanes σ).Layered (lowerRank n) := by
  intro t i j hy hr
  induction i using Fin.addCases with
  | left p =>
    induction j using Fin.addCases with
    | left p' =>
      rw [lowerLanes_pos_left, lowerLanes_pos_left] at hy ⊢
      simp only [lowerRank, Fin.append_left] at hr
      exact layered_pictureLanes _ _ _ _ _ _ _ (fun _ _ _ _ => Iff.rfl) t p p'
        (bandPlace_injective hy) hr
    | right q =>
      rw [lowerLanes_pos_left, lowerLanes_pos_right] at hy
      linarith [hy, (bandPlace_mem ((braidLanes σ).pos_mem p t).2).2, (horsePlace_true_mem q).1]
  | right q =>
    induction j using Fin.addCases with
    | left p =>
      rw [lowerLanes_pos_left, lowerLanes_pos_right] at hy
      linarith [hy, (bandPlace_mem ((braidLanes σ).pos_mem p t).2).2, (horsePlace_true_mem q).1]
    | right q' =>
      rw [lowerLanes_pos_right, lowerLanes_pos_right] at hy
      rw [horsePlace_true_injective n hy] at hr
      exact absurd hr (lt_irrefl _)

variable {R : Type u} [CommRing R] (v : Rˣ)

/-- **Both ends of the lanes are the places on the bottom.** -/
theorem pts_horseBoundary_lanes :
    (horseBoundary (R := R) n v).pts =
        ((strandTracks v (lowerLanes σ) (lowerLetter n)).boundary 0).pts ∧
      (horseBoundary (R := R) n v).pts =
        ((strandTracks v (lowerLanes σ) (lowerLetter n)).boundary 1).pts := by
  have key : ∀ (t : ℝ) (e : Fin n → Fin n), Function.Surjective e →
      (∀ p, (braidLanes σ).pos p t = (1 / 2, (3 - WebPicture.strandPos n (e p)) / 6)) →
      (horseBoundary (R := R) n v).pts =
        ((strandTracks v (lowerLanes σ) (lowerLetter n)).boundary t).pts := fun t e he hp => by
    ext z
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · obtain ⟨p, rfl⟩ := he i
        exact ⟨Fin.castAdd n p, by
          simp [Lanes.tracks, lowerLanes_pos_left, hp, bandPlace_strand, lowerLetter]⟩
      · exact ⟨Fin.natAdd n i, by
          simp only [Lanes.tracks, lowerLanes_pos_right, lowerLetter, Fin.append_right,
            Bool.not_true]⟩
    · rintro ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left p =>
        exact Or.inl ⟨e p, by
          simp [Lanes.tracks, lowerLanes_pos_left, hp, bandPlace_strand, lowerLetter]⟩
      | right q =>
        exact Or.inr ⟨q, by
          simp only [Lanes.tracks, lowerLanes_pos_right, lowerLetter, Fin.append_right,
            Bool.not_true]⟩
  exact ⟨key 0 Fin.rev Fin.rev_surjective (braidLanes_pos_zero σ),
    key 1 (σ ∘ Fin.rev) (σ.surjective.comp Fin.rev_surjective) (braidLanes_pos_one σ)⟩

/-! ### The turns -/

/-- The places where the turns start, from the left. -/
def bendStart (n : ℕ) (p : Fin n) : ℝ :=
  horsePlace n false p.rev

/-- The tops of the turns. -/
def bendTop (n : ℕ) (p : Fin n) : ℝ :=
  2 * (1 + farPos n p.rev) / 3

/-- **The turns are nested.** -/
theorem isNestedTurns_bend (n : ℕ) : IsNestedTurns (1 / 12) (bendStart n) (bendTop n) where
  pos := by norm_num
  low p := by
    obtain ⟨h0, h1⟩ := abs_le.1 (abs_farPos_le n p.rev)
    simp only [bendTop]
    linarith
  high p := by
    obtain ⟨h0, h1⟩ := abs_le.1 (abs_farPos_le n p.rev)
    simp only [bendTop]
    linarith
  mem p := by
    obtain ⟨h0, h1⟩ := abs_le.1 (abs_farPos_le n p.rev)
    constructor <;> simp only [bendStart, horsePlace, Bool.false_eq_true, if_false] <;> linarith
  mono p q h := by
    have := strictMono_farPos n (Fin.rev_lt_rev.2 h)
    simp only [bendStart, horsePlace, Bool.false_eq_true, if_false]
    linarith
  anti p q h := by
    have := strictMono_farPos n (Fin.rev_lt_rev.2 h)
    simp only [bendTop]
    linarith

/-- The end of a turn on the right. -/
theorem one_sub_bendStart (p : Fin n) : 1 - bendStart n p = horsePlace n true p.rev := by
  simp [bendStart, horsePlace]
  ring

/-- The ends of the turns are the places on the bottom. -/
theorem turnBoundary_bend :
    turnBoundary v (isNestedTurns_bend n) = horseBoundary (R := R) n v := by
  refine Boundary.eq_of_pts_eq (Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
  · obtain ⟨p, rfl | rfl⟩ := (mem_pts_turnBoundary v _).1 hz
    · exact Or.inl ⟨p.rev, rfl⟩
    · exact Or.inr ⟨p.rev, by rw [one_sub_bendStart]⟩
  · refine (mem_pts_turnBoundary v _).2 ?_
    rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i.rev, Or.inl (by simp [bendStart])⟩
    · exact ⟨i.rev, Or.inr (by simp [one_sub_bendStart])⟩

/-! ### The last stage -/

/-- The profile of the last stage is that of turns. -/
theorem bentProfile_one : (bentProfile 1).side = bendSide (1 / 8) ∧
    (bentProfile 1).drop = fun b => b * bendSide (1 / 8) b := by
  constructor <;> funext b <;> simp [bentProfile, BendProfile.mix, amounts_one.1, turnProfile]

/-- The point of a strand in the last stage. -/
theorem bentPoint_one (i : Fin n) (b : ℝ) : bentPoint σ i 1 b =
    (b - forgetStep b * bentHeight σ i 1 b, bentHeight σ i 1 b) := by
  simp [bentPoint, amounts_one, twistPlane_zero]

/-- The time of the crossings in the last stage. -/
theorem crossTime_one (b : ℝ) : crossTime 1 b = 4 * b + 7 := by
  simp only [crossTime, amounts_one.1]
  ring

/-- A strand in the last stage as a curve of its first coordinate. -/
def lastCurve (i : Fin n) : ℝ → ℝ × ℝ × ℝ :=
  bentCurve (bentProfile 1) (bentLift i 1) (bentPoint σ i 1)

/-- The curve is smooth. -/
theorem differentiable_lastCurve (i : Fin n) : Differentiable ℝ (lastCurve σ i) := by
  have hl : ContDiff ℝ ∞ fun b : ℝ => ((1 : ℝ), b) := contDiff_const.prodMk contDiff_id
  have ha := (contDiff_bentLift i).comp hl
  have hq := (contDiff_bentPoint σ i).comp hl
  exact (contDiff_bentCurve (bentProfile 1) ha hq).differentiable (by simp)

/-- The last stage is that curve up to an affine change of parameter. -/
theorem bentEdge_one (i : Fin n) : braidBendEdge σ i 1 =
    fun s => lastCurve σ i (-(5 / 2) + (5 / 2 + farPos n (σ i) - -(5 / 2)) * s) := by
  funext s
  have e : bentTime σ i 1 s = -(5 / 2) + (5 / 2 + farPos n (σ i) - -(5 / 2)) * s := by
    simp only [bentTime, amounts_one.2]
    ring
  rw [braidBendEdge, bentCurve, e]
  rfl

/-- The heights in the last stage are tiny. -/
theorem abs_bentHeight_one_le (i : Fin n) (b : ℝ) : |bentHeight σ i 1 b| ≤ farScale :=
  (abs_bentHeight_le σ i 1 b).2.resolve_left (by rw [amounts_one.2]; exact one_ne_zero)

/-- After the crossings the last stage is level. -/
theorem bent_one_of_ge (i : Fin n) {b : ℝ} (hb : -3 / 2 ≤ b) :
    bentHeight σ i 1 b = farPos n (σ i) ∧ bentLift i 1 b = 0 := by
  have h1 : 1 ≤ crossTime 1 b := by rw [crossTime_one]; linarith
  constructor
  · simp only [bentHeight, bentScale, amounts_one.1,
      smoothTransition.one_of_one_le (show 1 ≤ (crossTime 1 b + 1) / 2 by linarith), farPos]
    ring
  · have : hill (crossTime 1 b) = 0 := smoothTransition.zero_of_nonpos (by nlinarith)
    rw [bentLift, this, mul_zero]

/-- The lane of the braid below the turns. -/
def leftLane (i : Fin n) (s : ℝ) : ℝ × ℝ × ℝ :=
  (((braidLanes σ).pos i.rev s).1, bandPlace ((braidLanes σ).pos i.rev s).2, s)

/-- A straight lane below the turns. -/
def rightLane (q : Fin n) (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, horsePlace n true q, s)

/-- The turn above the lanes that ends on the right at the place of `q`. -/
def upperTurn (q : Fin n) (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, turnCurve (1 / 12) (bendStart n q.rev) (1 - bendStart n q.rev) (bendTop n q.rev)
    (2 * bendTop n q.rev * s))

/-- Retraction of a differentiable curve to a half keeps it differentiable. -/
theorem differentiable_squeeze_comp (top : Bool) {γ : ℝ → ℝ × ℝ × ℝ} (h : Differentiable ℝ γ) :
    Differentiable ℝ (squeeze top ∘ γ) :=
  (show Differentiable ℝ (squeeze top) from fun p =>
    (hasFDerivAt_squeeze top p).differentiableAt).comp h

variable {C : Type*} [Category C] (c : C)

/-- The figure of a retracted curve framed towards the viewer. -/
theorem map_squeeze_curveFigure (top : Bool) {γ : ℝ → ℝ × ℝ × ℝ} (h : Differentiable ℝ γ)
    (ε : ℝ) : (curveFigure γ (fun _ => (1, 0, 0)) ε c).map (squeeze top) =
      curveFigure (squeeze top ∘ γ) (fun _ => (1, 0, 0)) ε c := by
  rw [curveFigure, curveFigureOn_map_squeeze top h]
  simp [curveFigure]

/-- The lane of the braid is smooth. -/
theorem differentiable_leftLane (i : Fin n) : Differentiable ℝ (leftLane σ i) := by
  have h : ContDiff ℝ ∞ (leftLane σ i) :=
    ((braidLanes σ).contDiff_pos i.rev).fst.prodMk ((contDiff_const.add
      (contDiff_const.mul ((braidLanes σ).contDiff_pos i.rev).snd)).prodMk contDiff_id)
  exact h.differentiable (by simp)

/-- A straight lane is smooth. -/
theorem differentiable_rightLane (q : Fin n) : Differentiable ℝ (rightLane q) :=
  (differentiable_const _).prodMk ((differentiable_const _).prodMk differentiable_id)

/-- A turn is smooth. -/
theorem differentiable_upperTurn (q : Fin n) : Differentiable ℝ (upperTurn q) := by
  have h : ContDiff ℝ ∞ (upperTurn q) := contDiff_const.prodMk
    (contDiff_turnCurve _ _ contDiff_const contDiff_const (contDiff_const.mul contDiff_id))
  exact h.differentiable (by simp)

/-- The part of the last stage below the turns on the left. -/
theorem figure_lastCurve_left (i : Fin n) :
    curveFigureOn (Icc (-(5 / 2)) (-1)) (lastCurve σ i) (fun _ => (1, 0, 0)) 1 c =
      (curveFigure (leftLane σ i) (fun _ => (1, 0, 0)) 1 c).map (squeeze false) := by
  rw [map_squeeze_curveFigure c false (differentiable_leftLane σ i),
    ← curveFigure_comp_affine (show -(5 / 2 : ℝ) < -1 by norm_num)]
  refine curveFigureOn_congr zero_lt_one ((differentiable_lastCurve σ i).comp
    ((differentiable_const _).add ((differentiable_const _).mul differentiable_id)))
    (differentiable_squeeze_comp false (differentiable_leftLane σ i)) (fun s hs => ?_)
    (fun _ _ => rfl) _ _
  set b := -(5 / 2 : ℝ) + (-1 - -(5 / 2)) * s with hb
  have hb1 : b ≤ -1 := by rw [hb]; linarith [hs.2]
  have hμ : crossTime 1 b = 6 * s - 3 := by rw [crossTime_one, hb]; ring
  obtain ⟨t0, t1⟩ := abs_le.1 ((abs_bentHeight_one_le σ i b).trans farScale_mem.2)
  have hside : bendSide (1 / 8) (b - bentHeight σ i 1 b) = -1 :=
    bendSide_of_le_neg (by norm_num) (by linarith)
  have ht : bentHeight σ i 1 b = farScale * (WebPicture.strandPos n i +
      (WebPicture.strandPos n (σ i) - WebPicture.strandPos n i) *
        smoothTransition (3 * s - 1)) := by
    simp only [bentHeight, bentScale, amounts_one.1, hμ,
      show (6 * s - 3 + 1) / 2 = 3 * s - 1 by ring]
    ring
  show lastCurve σ i b = _
  simp only [lastCurve, bentCurve, horseCoord, bend, bentPoint_one, bentProfile_one,
    forgetStep_of_le (show b ≤ -1 / 5 by linarith), one_mul, hside, Function.comp_apply, squeeze,
    leftLane, braidLanes, pictureLanes, strandX, strandY, Fin.rev_rev, braidHeight, bentLift, hμ,
    level, Bool.false_eq_true, if_false]
  refine Prod.ext (by ring) (Prod.ext ?_ ?_)
  · simp only [bandPlace, ht]
    ring
  · simp only [hb]
    ring

/-- The part of the last stage below the turns on the right. -/
theorem figure_lastCurve_right (i : Fin n) :
    curveFigureOn (Icc (1 + farPos n (σ i)) (5 / 2 + farPos n (σ i))) (lastCurve σ i)
        (fun _ => (1, 0, 0)) 1 c =
      (curveFigure (rightLane (σ i)) (fun _ => (1, 0, 0)) (-1) c).map (squeeze false) := by
  rw [map_squeeze_curveFigure c false (differentiable_rightLane (σ i))]
  refine Eq.trans (congrArg (fun e => curveFigureOn _ _ _ e c) (neg_neg (1 : ℝ)).symm) ?_
  rw [← curveFigure_comp_affine_rev (by linarith : (1 : ℝ) + farPos n (σ i) < 5 / 2 + farPos n (σ i))]
  refine curveFigureOn_congr zero_lt_one ((differentiable_lastCurve σ i).comp
    ((differentiable_const _).sub ((differentiable_const _).mul differentiable_id)))
    (differentiable_squeeze_comp false (differentiable_rightLane (σ i))) (fun s hs => ?_)
    (fun _ _ => rfl) _ _
  set b := 5 / 2 + farPos n (σ i) - (5 / 2 + farPos n (σ i) - (1 + farPos n (σ i))) * s with hb
  obtain ⟨t0, t1⟩ := abs_le.1 (abs_farPos_le n (σ i))
  have hb1 : 99 / 100 ≤ b := by rw [hb]; linarith [hs.2]
  obtain ⟨ht, ha⟩ := bent_one_of_ge σ i (show -3 / 2 ≤ b by linarith)
  show lastCurve σ i b = _
  simp only [lastCurve, bentCurve, horseCoord, bend, bentPoint_one, bentProfile_one,
    forgetStep_of_ge (show -1 / 8 ≤ b by linarith), zero_mul, sub_zero, ht, ha,
    bendSide_of_le (show (0 : ℝ) < 1 / 8 by norm_num) (show (1 : ℝ) / 8 ≤ b by linarith),
    Function.comp_apply, squeeze, rightLane, level, Bool.false_eq_true, if_false, horsePlace,
    if_true]
  refine Prod.ext (by ring) (Prod.ext (by ring) ?_)
  simp only [hb]
  ring

/-- The step of a turn of width `1/12` is the side of turns in the scale `2/3`. -/
theorem smoothStep_bend (φ : ℝ) :
    2 * smoothStep (-(1 / 12)) (1 / 12) (2 * φ / 3) - 1 = bendSide (1 / 8) φ := by
  simp only [bendSide, smoothStep]
  ring_nf

/-- The part of the last stage above the lanes. -/
theorem figure_lastCurve_top (i : Fin n) :
    curveFigureOn (Icc (-1) (1 + farPos n (σ i))) (lastCurve σ i) (fun _ => (1, 0, 0)) 1 c =
      (curveFigure (upperTurn (σ i)) (fun _ => (1, 0, 0)) 1 c).map (squeeze true) := by
  obtain ⟨t0, t1⟩ := abs_le.1 (abs_farPos_le n (σ i))
  set t := farPos n (σ i) with htdef
  have htiny : |t| ≤ farScale := by
    rw [htdef, farPos, abs_mul, abs_of_pos farScale_mem.1]
    exact mul_le_of_le_one_right farScale_mem.1.le (abs_strandPos_le_one _)
  set k : ℝ := 1 + t - -1 with hk
  set ρ : ℝ → ℝ := fun s => ((-1 + k * s) - 1 * (forgetStep (-1 + k * s) * t) + 1 + t) /
    (2 + 2 * t) with hρ
  have hd : ∀ s, HasDerivAt ρ
      ((k - 1 * (deriv forgetStep (-1 + k * s) * k * t)) / (2 + 2 * t)) s := fun s => by
    have h1 : HasDerivAt (fun s => -1 + k * s) k s := by
      simpa using ((hasDerivAt_id s).const_mul k).const_add (-1)
    have h2 : HasDerivAt (fun s => forgetStep (-1 + k * s))
        (deriv forgetStep (-1 + k * s) * k) s :=
      ((contDiff_forgetStep.differentiable (by simp) _).hasDerivAt).comp s h1
    exact (((h1.sub ((h2.mul_const t).const_mul 1)).add_const 1).add_const t).div_const _
  have hpos : ∀ s, 0 < deriv ρ s := fun s => by
    have h := forget_deriv_pos 1 (-1 + k * s) (Or.inr htiny)
    rw [amounts_one.2] at h
    rw [(hd s).deriv]
    refine div_pos ?_ (by linarith)
    nlinarith
  have h0 : ρ 0 = 0 := by
    simp only [hρ, mul_zero, add_zero, forgetStep_of_le (show (-1 : ℝ) ≤ -1 / 5 by norm_num),
      one_mul]
    ring
  have h1 : ρ 1 = 1 := by
    simp only [hρ, mul_one, hk, forgetStep_of_ge (show (-1 : ℝ) / 8 ≤ -1 + (1 + t - -1) by linarith),
      zero_mul, mul_zero]
    rw [div_eq_one_iff_eq (by linarith)]
    ring
  have hK := differentiable_squeeze_comp true (differentiable_upperTurn (σ i))
  rw [map_squeeze_curveFigure c true (differentiable_upperTurn (σ i)),
    ← curveFigure_comp_affine (show (-1 : ℝ) < 1 + t by linarith),
    ← curveFigure_comp_of_deriv_pos (fun s => (hd s).differentiableAt) h0 h1 (fun s _ => hpos s) hK]
  refine curveFigureOn_congr zero_lt_one ((differentiable_lastCurve σ i).comp
    ((differentiable_const _).add ((differentiable_const _).mul differentiable_id)))
    (hK.comp fun s => (hd s).differentiableAt) (fun s hs => ?_) (fun _ _ => rfl) _ _
  set b := -1 + k * s with hb
  have hb1 : -3 / 2 ≤ b := by rw [hb]; nlinarith [hs.1]
  obtain ⟨ht, ha⟩ := bent_one_of_ge σ i hb1
  rw [← htdef] at ht
  set φ := b - forgetStep b * t with hφ
  have hτ : 2 * bendTop n (σ i).rev * ρ s - bendTop n (σ i).rev = 2 * φ / 3 := by
    have hne : (2 + 2 * t : ℝ) ≠ 0 := by linarith
    have hr : ρ s = (φ + 1 + t) / (2 + 2 * t) := by simp only [hρ, ← hb, one_mul, hφ]
    have hr' : ρ s * (2 + 2 * t) = φ + 1 + t := by rw [hr, div_mul_cancel₀ _ hne]
    simp only [bendTop, Fin.rev_rev, ← htdef]
    linear_combination (2 / 3 : ℝ) * hr'
  show lastCurve σ i b = squeeze true (upperTurn (σ i) (ρ s))
  simp only [upperTurn, turnCurve]
  rw [hτ]
  simp only [lastCurve, bentCurve, horseCoord, bend, bentPoint_one, bentProfile_one, ht, ha,
    squeeze, level, if_true, bendStart, bendTop, Fin.rev_rev, horsePlace,
    Bool.false_eq_true, if_false, ← htdef, ← hφ, ← smoothStep_bend φ]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- **A strand of the last stage**: two lanes under a turn. -/
theorem figure_bentEdge_one (i : Fin n) :
    (curveFigure (braidBendEdge σ i 1) (fun _ => (1, 0, 0)) 1 c).1 =
      ((curveFigure (leftLane σ i) (fun _ => (1, 0, 0)) 1 c).map (squeeze false)).1 ∪
        ((curveFigure (rightLane (σ i)) (fun _ => (1, 0, 0)) (-1) c).map (squeeze false)).1 ∪
          ((curveFigure (upperTurn (σ i)) (fun _ => (1, 0, 0)) 1 c).map (squeeze true)).1 := by
  obtain ⟨t0, t1⟩ := abs_le.1 (abs_farPos_le n (σ i))
  rw [bentEdge_one, ← figure_lastCurve_left, ← figure_lastCurve_right, ← figure_lastCurve_top]
  refine (congrArg Prod.fst (curveFigure_comp_affine
    (show -(5 / 2 : ℝ) < 5 / 2 + farPos n (σ i) by linarith) (lastCurve σ i)
    (fun _ => (1, 0, 0)) 1 c)).trans ?_
  rw [← Icc_union_Icc_eq_Icc (show -(5 / 2 : ℝ) ≤ -1 by norm_num)
      (show (-1 : ℝ) ≤ 5 / 2 + farPos n (σ i) by linarith),
    ← Icc_union_Icc_eq_Icc (show (-1 : ℝ) ≤ 1 + farPos n (σ i) by linarith)
      (show 1 + farPos n (σ i) ≤ 5 / 2 + farPos n (σ i) by linarith),
    curveFigureOn_union, curveFigureOn_union]
  simp only [Prod.fst_sup, sup_eq_union]
  rw [union_assoc, union_comm _ (curveFigureOn (Icc (-1) _) _ _ _ _).1]

/-- **The figure of a stage.** -/
theorem figure_of_braidBendShape {u : ℝ}
    {D : Diagram (horseBoundary (R := R) n v) (∅ : Boundary (VectorCat R n v))}
    (hD : D.shape = braidBendShape σ u v) :
    D.strandFigure = ⋃ i, (curveFigure (braidBendEdge σ i u) (fun _ => (1, 0, 0)) 1
        (colour v : VectorCat R n v)).1 ∧ D.couponFigure = ∅ := by
  rw [← D.ofShape_eq _ hD]
  refine ⟨?_, eq_empty_of_forall_notMem fun z ⟨d, _⟩ => d.elim0⟩
  ext z
  simp only [Diagram.strandFigure, Diagram.ofShape, braidBendShape, Shape.mk, curveFigure,
    curveFigureOn, strands, outward, mem_iUnion, mem_ofPred_eq, if_true, mul_one]

/-- **The last stage is the stack of the lanes under the turns.** -/
theorem exists_bend_isStack
    {H : Diagram (horseBoundary (R := R) n v) (∅ : Boundary (VectorCat R n v))}
    (hH : H.shape = braidBendShape σ 1 v)
    {U : Diagram (horseBoundary (R := R) n v) (∅ : Boundary (VectorCat R n v))}
    (hU : U.strandFigure = ⋃ p, (curveFigure (fun s => ((1 / 2 : ℝ),
      turnCurve (1 / 12) (bendStart n p) (1 - bendStart n p) (bendTop n p)
        (2 * bendTop n p * s))) (fun _ => (1, 0, 0)) 1 (colour v : VectorCat R n v)).1)
    (hU' : U.couponFigure = ∅) :
    ∃ F : Diagram (horseBoundary (R := R) n v) (horseBoundary n v),
      F.figure = (strandTracks v (lowerLanes σ) (lowerLetter n)).figure ∧ F.IsStack U H := by
  obtain ⟨F, hF⟩ := (strandTracks (R := R) (n := n) v (lowerLanes σ) (lowerLetter n)).exists_diagram
    _ _ (pts_horseBoundary_lanes σ v).1 (pts_horseBoundary_lanes σ v).2
  refine ⟨F, hF, ?_, ?_⟩
  · show H.strandFigure = _
    rw [(figure_of_braidBendShape σ v hH).1, hF]
    simp only [figure_bentEdge_one, iUnion_union_distrib]
    congr 1
    · rw [MovingPoints.figure_eq_iSup_curveFigure]
      simp only [Figure.map, Prod.fst_iSup, iSup_eq_iUnion, image_iUnion]
      ext z
      simp only [mem_union, mem_iUnion]
      have hl : ∀ p : Fin n, curveFigure
          ((strandTracks (R := R) (n := n) v (lowerLanes σ) (lowerLetter n)).curve (Fin.castAdd n p))
          ((strandTracks (R := R) (n := n) v (lowerLanes σ) (lowerLetter n)).normal (Fin.castAdd n p))
          (outward (!lowerLetter n (Fin.castAdd n p))) (colour v : VectorCat R n v) =
          curveFigure (leftLane σ p.rev) (fun _ => (1, 0, 0)) 1 (colour v) := fun p => by
        simp [lowerLetter, outward]
        congr 1
        funext s
        simp [MovingPoints.curve, Lanes.tracks, lowerLanes_pos_left, leftLane]
      have hr : ∀ q : Fin n, curveFigure
          ((strandTracks (R := R) (n := n) v (lowerLanes σ) (lowerLetter n)).curve (Fin.natAdd n q))
          ((strandTracks (R := R) (n := n) v (lowerLanes σ) (lowerLetter n)).normal (Fin.natAdd n q))
          (outward (!lowerLetter n (Fin.natAdd n q))) (colour v : VectorCat R n v) =
          curveFigure (rightLane q) (fun _ => (1, 0, 0)) (-1) (colour v) := fun q => by
        simp only [lowerLetter, outward, Fin.append_right, Bool.not_true, Bool.false_eq_true,
          if_false]
        congr 1
        funext s
        simp only [MovingPoints.curve, Lanes.tracks, lowerLanes_pos_right, rightLane]
      constructor
      · rintro (⟨i, hz⟩ | ⟨i, hz⟩)
        · refine ⟨Fin.castAdd n i.rev, ?_⟩
          erw [hl, Fin.rev_rev]
          exact hz
        · refine ⟨Fin.natAdd n (σ i), ?_⟩
          erw [hr]
          exact hz
      · rintro ⟨j, hz⟩
        induction j using Fin.addCases with
        | left p => erw [hl] at hz; exact Or.inl ⟨p.rev, hz⟩
        | right q =>
          erw [hr] at hz
          exact Or.inr ⟨σ.symm q, by rwa [Equiv.apply_symm_apply]⟩
    · show _ = (fun z => (squeeze true z.1, fderiv ℝ (squeeze true) z.1 z.2.1,
        fderiv ℝ (squeeze true) z.1 z.2.2.1, z.2.2.2)) '' U.strandFigure
      rw [hU, image_iUnion]
      refine Eq.trans ?_ ((Fin.rev_surjective.comp σ.surjective).iUnion_comp _)
      refine iUnion_congr fun i => ?_
      simp only [Function.comp_apply, Figure.map]
      rfl
  · show H.couponFigure = _
    have hU2 : U.figure.2 = ∅ := hU'
    rw [(figure_of_braidBendShape σ v hH).2, hF, Figure.map, Figure.map, hU2]
    simp [MovingPoints.figure]

end Skein.SLnCounit

end
