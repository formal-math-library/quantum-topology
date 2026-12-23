/-
Level legs and an arc turning back at a wall.
-/
import Canon.Lemmas.Skein.SLnCut.Staged
import Canon.Lemmas.RibbonGraph.MovingPoints

/-!
# An arc turning back at a wall, next to straight legs

An arc leaves the wall, turns back and returns to the wall.  Near both ends it is straight, and
there its height goes from the heights of the ends to `0`.  Straight legs pass outside the strip
of the arc along the wall.

## Main definitions

* `Skein.WallTangle.arcTangle`: straight legs and an arc.
* `Skein.WallTangle.turnTangle`: straight legs and one arc turning back.

## Main results

* `Skein.WallTangle.isTangle_turn`, `Skein.WallTangle.frames_turn`.
* `Skein.WallTangle.vertices_turn`, `Skein.WallTangle.states_turn`.
-/

open scoped Manifold ContDiff Topology
open Set Real

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {n k : ℕ}

/-- The profile of the turning back: `1 + |t|` for `1 ≤ |t|`. -/
def turnProfile (t : ℝ) : ℝ :=
  1 + 2 * t * (smoothTransition ((t + 1) / 2) - 1 / 2)

/-- The profile of the turning back is smooth. -/
theorem contDiff_turnProfile : ContDiff ℝ ∞ turnProfile :=
  contDiff_const.add ((contDiff_const.mul contDiff_id).mul
    ((smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)).sub
      contDiff_const))

/-- Up to time `-1` the profile is `1 - t`. -/
theorem turnProfile_of_le {t : ℝ} (ht : t ≤ -1) : turnProfile t = 1 - t := by
  rw [turnProfile, smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- From time `1` on the profile is `1 + t`. -/
theorem turnProfile_of_ge {t : ℝ} (ht : 1 ≤ t) : turnProfile t = 1 + t := by
  rw [turnProfile, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The smooth transition is symmetric about one half. -/
theorem smoothTransition_one_sub (u : ℝ) :
    smoothTransition (1 - u) = 1 - smoothTransition u := by
  have h := (smoothTransition.pos_denom u).ne'
  unfold smoothTransition
  rw [sub_sub_cancel]
  rw [add_comm] at h
  rw [eq_sub_iff_add_eq, add_comm (expNegInvGlue u) (expNegInvGlue (1 - u)), ← add_div,
    div_self h]

/-- Between the times `-1` and `1` the profile lies between `1` and `2`. -/
theorem turnProfile_mem {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : turnProfile t ∈ Icc (1 : ℝ) 2 := by
  have h0 := smoothTransition.nonneg ((t + 1) / 2)
  have h1 := smoothTransition.le_one ((t + 1) / 2)
  have hhalf := RibbonGraphB.smoothTransition_half
  rw [turnProfile]
  rcases le_total 0 t with h | h
  · have h2 : 1 / 2 ≤ smoothTransition ((t + 1) / 2) :=
      hhalf ▸ smoothTransition.monotone (by linarith)
    constructor <;> nlinarith [ht.2]
  · have h2 : smoothTransition ((t + 1) / 2) ≤ 1 / 2 :=
      hhalf ▸ smoothTransition.monotone (by linarith)
    constructor <;> nlinarith [ht.1]

/-- The distance of the arc from the wall at the time `t ∈ [-3/2, 3/2]`. -/
def turnX (t : ℝ) : ℝ :=
  5 / 2 - turnProfile t

/-- The position of the arc along the wall, from `a` to `b`. -/
def turnY (a b t : ℝ) : ℝ :=
  a + (b - a) * smoothTransition ((t + 1) / 2)

/-- The height of the arc, from `hA` to `hB`. -/
def turnH (hA hB t : ℝ) : ℝ :=
  hA * smoothTransition (5 / 2 - 8 * (t + 3 / 2)) + hB * smoothTransition (5 / 2 - 8 * (3 / 2 - t))

/-- The point of the arc at the time `t`. -/
def turnPoint (a b hA hB t : ℝ) : ModelVec :=
  (!₂[turnX t, turnY a b t], turnH hA hB t)

/-- The velocity of the arc at the time `t`. -/
def turnVelocity (a b hA hB t : ℝ) : ModelVec :=
  (!₂[deriv turnX t, deriv (turnY a b) t], deriv (turnH hA hB) t)

/-- The distance of the arc from the wall is smooth. -/
theorem contDiff_turnX : ContDiff ℝ ∞ turnX :=
  contDiff_const.sub contDiff_turnProfile

/-- The position of the arc along the wall is smooth. -/
theorem contDiff_turnY (a b : ℝ) : ContDiff ℝ ∞ (turnY a b) :=
  contDiff_const.add (contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)))

/-- The height of the arc is smooth. -/
theorem contDiff_turnH (hA hB : ℝ) : ContDiff ℝ ∞ (turnH hA hB) :=
  (contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul (contDiff_id.add contDiff_const))))).add
    (contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.sub
      (contDiff_const.mul (contDiff_const.sub contDiff_id)))))

/-- The arc is smooth. -/
theorem contDiff_turnPoint (a b hA hB : ℝ) : ContDiff ℝ ∞ (turnPoint a b hA hB) := by
  refine ContDiff.prodMk ?_ (contDiff_turnH hA hB)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_turnX
  · exact contDiff_turnY a b

/-- The velocity of the arc is its derivative. -/
theorem hasDerivAt_turnPoint (a b hA hB t : ℝ) :
    HasDerivAt (turnPoint a b hA hB) (turnVelocity a b hA hB t) t := by
  refine HasDerivAt.prodMk ?_ ((contDiff_turnH hA hB).differentiable (by simp) t).hasDerivAt
  have h : HasDerivAt (fun u => ![turnX u, turnY a b u])
      ![deriv turnX t, deriv (turnY a b) t] t :=
    hasDerivAt_pi.2 (Fin.forall_fin_two.2
      ⟨(contDiff_turnX.differentiable (by simp) t).hasDerivAt,
        ((contDiff_turnY a b).differentiable (by simp) t).hasDerivAt⟩)
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t h

/-- Over its time interval the arc keeps within `3/2` on the side of the wall of positive
distance. -/
theorem turnX_nonneg {t : ℝ} (ht : t ∈ Icc (-3 / 2 : ℝ) (3 / 2)) :
    0 ≤ turnX t ∧ turnX t ≤ 3 / 2 := by
  rw [turnX]
  rcases le_total t (-1) with h | h
  · rw [turnProfile_of_le h]
    constructor <;> linarith [ht.1]
  rcases le_total 1 t with h' | h'
  · rw [turnProfile_of_ge h']
    constructor <;> linarith [ht.2]
  · obtain ⟨h1, h2⟩ := turnProfile_mem ⟨h, h'⟩
    constructor <;> linarith

/-- Inside its time interval the arc is off the wall. -/
theorem turnX_pos {t : ℝ} (ht : t ∈ Ioo (-3 / 2 : ℝ) (3 / 2)) : 0 < turnX t := by
  rw [turnX]
  rcases le_total t (-1) with h | h
  · rw [turnProfile_of_le h]
    linarith [ht.1]
  rcases le_total 1 t with h' | h'
  · rw [turnProfile_of_ge h']
    linarith [ht.2]
  · obtain ⟨h1, h2⟩ := turnProfile_mem ⟨h, h'⟩
    linarith

/-- The position along the wall stays between those of the ends. -/
theorem turnY_mem {a b : ℝ} (t : ℝ) : turnY a b t ∈ uIcc a b := by
  rw [turnY]
  have h0 := smoothTransition.nonneg ((t + 1) / 2)
  have h1 := smoothTransition.le_one ((t + 1) / 2)
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith

/-- The height of the arc obeys every bound on the heights of both ends. -/
theorem abs_turnH_le {hA hB c t : ℝ} (ha : |hA| ≤ c) (hb : |hB| ≤ c) : |turnH hA hB t| ≤ c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans ha
  rw [turnH]
  rcases le_total t 0 with h | h
  · rw [smoothTransition.zero_of_nonpos (show 5 / 2 - 8 * (3 / 2 - t) ≤ 0 by linarith), mul_zero,
      add_zero, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _)).trans ha
  · rw [smoothTransition.zero_of_nonpos (show 5 / 2 - 8 * (t + 3 / 2) ≤ 0 by linarith), mul_zero,
      zero_add, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _)).trans hb

/-- Reversing the arc exchanges its ends. -/
theorem turnPoint_neg (a b hA hB t : ℝ) :
    turnPoint a b hA hB (-t) = turnPoint b a hB hA t := by
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i
    · show turnX (-t) = turnX t
      rw [turnX, turnX, turnProfile, turnProfile,
        show (-t + 1) / 2 = 1 - (t + 1) / 2 by ring, smoothTransition_one_sub]
      ring
    · show turnY a b (-t) = turnY b a t
      rw [turnY, turnY, show (-t + 1) / 2 = 1 - (t + 1) / 2 by ring, smoothTransition_one_sub]
      ring
  · show turnH hA hB (-t) = turnH hB hA t
    rw [turnH, turnH, show 5 / 2 - 8 * (-t + 3 / 2) = 5 / 2 - 8 * (3 / 2 - t) by ring,
      show 5 / 2 - 8 * (3 / 2 - -t) = 5 / 2 - 8 * (t + 3 / 2) by ring]
    ring

/-- The height of a straight leg next to an arc: it reaches `0` close to the wall. -/
def nearH (h x : ℝ) : ℝ :=
  h * smoothTransition (5 / 2 - 8 * x)

/-- The height of a straight leg next to an arc is smooth. -/
theorem contDiff_nearH (h : ℝ) : ContDiff ℝ ∞ (nearH h) :=
  contDiff_const.mul (smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- Straight legs on their lines with the heights `h` at the wall and the arc `g`, run through by
`[-3/2, 3/2]`; `sA`, `sB` are the states of its ends. -/
def arcTangle (side : Fin k → Bool) (line h : Fin k → ℝ) (g : ℝ → ModelVec) (st : Fin k → Fin n)
    (sA sB : Fin n) : Data n k 1 :=
  vertical
    (Sum.elim (fun i τ => stagePoint (fun _ => line i) (nearH (h i)) (line i)
      (4 * depth (side i) τ)) fun _ τ => g (3 * τ - 3 / 2))
    (Sum.elim (fun i _ => st i) fun _ e => bif e then sB else sA)

/-- Straight legs and an arc turning back from the position `a` at the height `hA` to the position
`b` at the height `hB`. -/
def turnTangle (side : Fin k → Bool) (line h : Fin k → ℝ) (a b hA hB : ℝ) (st : Fin k → Fin n)
    (sA sB : Fin n) : Data n k 1 :=
  arcTangle side line h (turnPoint a b hA hB) st sA sB

/-- The arc starts on the wall at the position and height of its first end. -/
theorem turnPoint_start (a b hA hB : ℝ) :
    turnPoint a b hA hB (-3 / 2) = (!₂[0, a], hA) := by
  norm_num [turnPoint, turnX, turnY, turnH, turnProfile_of_le, smoothTransition.zero_of_nonpos,
    smoothTransition.one_of_one_le]

/-- The arc ends on the wall at the position and height of its second end. -/
theorem turnPoint_end (a b hA hB : ℝ) : turnPoint a b hA hB (3 / 2) = (!₂[0, b], hB) := by
  norm_num [turnPoint, turnX, turnY, turnH, turnProfile_of_ge, smoothTransition.zero_of_nonpos,
    smoothTransition.one_of_one_le]

variable {side : Fin k → Bool} {line h : Fin k → ℝ} {a b hA hB : ℝ} {st : Fin k → Fin n}
  {sA sB : Fin n} {g g' : ℝ → ModelVec}

/-- The derivative of the arc in the time of the unit interval. -/
theorem hasDerivAt_arc (hd : ∀ t, HasDerivAt g (g' t) t) (τ : ℝ) :
    HasDerivAt (fun τ => g (3 * τ - 3 / 2)) ((3 : ℝ) • g' (3 * τ - 3 / 2)) τ :=
  (hd _).scomp τ (by simpa using ((hasDerivAt_id τ).const_mul (3 : ℝ)).sub_const (3 / 2 : ℝ))

/-- The leg of an arc tangle ends on the wall at its line and height. -/
theorem endPos_arc_inl (i : Fin k) :
    (arcTangle side line h g st sA sB).endPos (.inl i, side i) = (!₂[0, line i], h i) := by
  norm_num [Data.endPos, arcTangle, vertical, depth_endTime, stagePoint, stageY_of_le,
    stageH_of_le, nearH, smoothTransition.one_of_one_le]

/-- The arc of an arc tangle ends at the ends of the curve. -/
theorem endPos_arc_inr (q : Fin 1) (e : Bool) :
    (arcTangle side line h g st sA sB).endPos (.inr q, e) =
      bif e then g (3 / 2) else g (-3 / 2) := by
  cases e
  · show g (3 * endTime false - 3 / 2) = _
    rw [show 3 * endTime false - 3 / 2 = (-3 / 2 : ℝ) by norm_num [endTime]]
    rfl
  · show g (3 * endTime true - 3 / 2) = _
    rw [show 3 * endTime true - 3 / 2 = (3 / 2 : ℝ) by norm_num [endTime]]
    rfl

/-- Straight legs with an embedded arc off their lines which has only its ends on the wall, all
wall heights different, form a tangle. -/
theorem isTangle_arc (hl : ∀ i, |line i| ≤ 3) (hline : Function.Injective line)
    (hh : ∀ i, |h i| ≤ 3) (hd : ∀ t, HasDerivAt g (g' t) t) (hg : ContDiff ℝ ∞ g)
    (hne : ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), (g' t).1 ≠ 0)
    (hbox : ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), g t ∈ box)
    (hpos : ∀ t ∈ Ioo (-3 / 2 : ℝ) (3 / 2), 0 < (g t).1 0)
    (hgi : InjOn g (Icc (-3 / 2 : ℝ) (3 / 2)))
    (hgap : ∀ i, ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), (g t).1 1 ≠ line i)
    (hA : g (-3 / 2) = (!₂[0, a], hA)) (hB : g (3 / 2) = (!₂[0, b], hB))
    (hinj : Function.Injective (Fin.append h ![(g (-3 / 2)).2, (g (3 / 2)).2])) :
    IsTangle side line (arcTangle side line h g st sA sB) := by
  have htime : ∀ τ : ℝ, τ ∈ Icc (0 : ℝ) 1 → 3 * τ - 3 / 2 ∈ Icc (-3 / 2 : ℝ) (3 / 2) :=
    fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hh2 : Function.Injective h := fun i j he =>
    Fin.castAdd_injective _ _ (hinj (by simpa using he :
      Fin.append h ![(g (-3 / 2)).2, (g (3 / 2)).2] (Fin.castAdd 2 i) =
        Fin.append h ![(g (-3 / 2)).2, (g (3 / 2)).2] (Fin.castAdd 2 j)))
  have hstage : IsTangle side line
      (stagedTangle side line (fun i _ => line i) (fun i => nearH (h i)) st) := by
    refine isTangle_staged (fun _ => contDiff_const) (fun i => contDiff_nearH (h i)) hl
      (fun i _ _ => hl i) (fun i x _ => ?_) hline ?_ fun i j hij x _ => .inr ?_
    · rw [nearH, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _)).trans (hh i)
    · intro i j he
      simp only [nearH, smoothTransition.one_of_one_le
        (show 1 ≤ (5 : ℝ) / 2 - 8 * 0 by norm_num), mul_one] at he
      exact hh2 he
    · exact mul_self_pos.2 (sub_ne_zero.2 (hline.ne hij))
  refine isTangle_vertical (fun p => ?_) (fun p t ht => ?_) (fun p t ht => ?_)
    (fun i t ht hd => (hstage.germ i t ht hd).1) (fun i t ht hd => hstage.mem_box_inl i t ht hd)
    (fun p t ht => hbox _ (htime t ht)) (fun p q t ht t' ht' he => ?_) (fun x hx => ?_)
    fun x y hx hy he => ?_
  · rcases p with i | p
    · exact hstage.smooth (.inl i)
    · exact (hg.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffOn
  · rcases p with i | p
    · simp only [Sum.elim_inl]
      rw [(hasDerivAt_stagedLeg contDiff_const (contDiff_nearH (h i)) (line i) (side i) t
        ).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t ht)]
      intro hz
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hz
      cases hs : side i <;> simp [stageVelocity, hs] at h0
    · simp only [Sum.elim_inr]
      rw [(hasDerivAt_arc hd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t ht)]
      simpa using hne _ (htime t ht)
  · rcases p with i | p
    · exact hstage.interior (.inl i) t ht
    · exact hpos _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have hleg : ∀ i τ, ∀ u ∈ Icc (-3 / 2 : ℝ) (3 / 2), stagePoint (fun _ => line i) (nearH (h i))
        (line i) (4 * depth (side i) τ) ≠ g u := fun i τ u hu he => hgap i u hu (by
      rw [← he]
      show stageY (fun _ => line i) (line i) _ = line i
      simp [stageY])
    rcases p with i | p <;> rcases q with j | q
    · simp only [Sum.elim_inl] at he
      have h1 : stageY (fun _ => line i) (line i) (4 * depth (side i) t) =
          stageY (fun _ => line j) (line j) (4 * depth (side j) t') :=
        congrArg (fun v : ModelVec => v.1 1) he
      simp only [stageY, sub_self, zero_mul, add_zero] at h1
      obtain rfl := hline h1
      exact ⟨rfl, depth_injective _ (mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
        (congrArg (fun v : ModelVec => v.1 0) he))⟩
    · exact absurd he (hleg i t _ (htime t' ht'))
    · exact absurd he.symm (hleg j t' _ (htime t ht))
    · obtain rfl : p = q := Subsingleton.elim _ _
      exact ⟨rfl, by linarith [hgi (htime t ht) (htime t' ht') he]⟩
  · obtain ⟨i | p, e⟩ := x
    · obtain rfl : e = side i := hx
      show ((arcTangle side line h g st sA sB).endPos (.inl i, side i)).1 0 = 0
      rw [endPos_arc_inl]
      rfl
    · show ((arcTangle side line h g st sA sB).endPos (.inr p, e)).1 0 = 0
      rw [endPos_arc_inr]
      cases e
      · rw [cond_false, hA]; rfl
      · rw [cond_true, hB]; rfl
  · let idx : (Fin k ⊕ Fin 1) × Bool → Fin (k + 2) := fun z =>
      z.1.elim (fun i => Fin.castAdd 2 i) fun _ => Fin.natAdd k (bif z.2 then 1 else 0)
    have hval : ∀ z, InnerEnd side z → ((arcTangle side line h g st sA sB).endPos z).2 =
        Fin.append h ![(g (-3 / 2)).2, (g (3 / 2)).2] (idx z) := by
      rintro ⟨i | p, e⟩ hz
      · obtain rfl : e = side i := hz
        rw [endPos_arc_inl]
        simp [idx]
      · rw [endPos_arc_inr]
        cases e <;> simp [idx]
    have h2 := hinj ((hval x hx).symm.trans (he.trans (hval y hy)))
    obtain ⟨i | p, e⟩ := x <;> obtain ⟨j | q, e'⟩ := y <;>
      simp only [idx, Sum.elim_inl, Sum.elim_inr] at h2
    · obtain rfl : e = side i := hx
      obtain rfl : e' = side j := hy
      obtain rfl := Fin.castAdd_injective _ _ h2
      rfl
    · exact absurd h2 (Fin.ne_of_lt (by simp [Fin.lt_def]; omega))
    · exact absurd h2.symm (Fin.ne_of_lt (by simp [Fin.lt_def]; omega))
    · obtain rfl : p = q := Subsingleton.elim _ _
      have h3 := Fin.natAdd_injective _ _ h2
      cases e <;> cases e' <;> simp at h3 ⊢

/-- The oriented framed points of straight legs and an arc. -/
theorem frames_arc (hd : ∀ t, HasDerivAt g (g' t) t)
    (hbox : ∀ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), g t ∈ box) :
    frames (arcTangle side line h g st sA sB) =
      (⋃ i, ⋃ x ∈ Icc (0 : ℝ) 4, upPairs (stagePoint (fun _ => line i) (nearH (h i)) (line i) x)
        ((bif side i then (-1 : ℝ) else 1) •
          stageVelocity (fun _ => line i) (nearH (h i)) (line i) x)) ∪
      ⋃ t ∈ Icc (-3 / 2 : ℝ) (3 / 2), upPairs (g t) (g' t) := by
  rw [← frames_staged (side := side) (line := line) (st := st) (fun _ => contDiff_const)
    (fun i => contDiff_nearH (h i))]
  simp only [frames, iUnion_sum, iUnion_of_empty (s := fun p : Fin 0 => _), union_empty]
  refine congrArg₂ (· ∪ ·) rfl ((iSup_unique _).trans ?_)
  refine (framedPoints_modelCurve_up (fun τ _ => (hasDerivAt_arc hd τ).hasDerivWithinAt)
    (fun τ hτ => ?_) (uniqueDiffOn_Icc one_pos)).trans ?_
  · exact (hbox _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).1
  · simp only [upPairs_smul _ _ (by norm_num : (0 : ℝ) < 3)]
    refine subset_antisymm (iUnion₂_subset fun τ hτ => ?_) (iUnion₂_subset fun t ht => ?_)
    · exact fun p hp => mem_iUnion₂.2 ⟨_, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hp⟩
    · refine fun p hp => mem_iUnion₂.2
        ⟨(t + 3 / 2) / 3, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [show 3 * ((t + 3 / 2) / 3) - 3 / 2 = t by ring]
      exact hp

/-- The end points of straight legs and an arc with the state `l`. -/
theorem states_arc (hA : g (-3 / 2) = (!₂[0, a], hA)) (hB : g (3 / 2) = (!₂[0, b], hB))
    (l : Fin n) :
    states side (arcTangle side line h g st sA sB) l =
      {p | ∃ i, Fin.append st ![sA, sB] i = l ∧ p = modelPoint
        (!₂[0, Fin.append line ![a, b] i],
          Fin.append h ![(g (-3 / 2)).2, (g (3 / 2)).2] i)} := by
  ext p
  constructor
  · rintro ⟨⟨q, e⟩, he, -, rfl, rfl⟩
    rcases q with i | q
    · obtain rfl : e = side i := he
      exact ⟨Fin.castAdd 2 i, by simp [arcTangle, vertical], by rw [endPos_arc_inl]; simp⟩
    · rw [endPos_arc_inr]
      refine ⟨Fin.natAdd k (bif e then 1 else 0), ?_, ?_⟩ <;> cases e <;>
        simp [arcTangle, vertical, hA, hB]
  · rintro ⟨i, rfl, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      refine ⟨(.inl i, side i), rfl, ?_⟩
      rw [endPos_arc_inl]
      simp [arcTangle, vertical]
    | right i =>
      refine ⟨(.inr 0, decide (i = 1)), trivial, ?_⟩
      rw [endPos_arc_inr]
      fin_cases i <;> simp [arcTangle, vertical, hA, hB]

/-- Straight legs and an arc with both ends on the wall have no vertices. -/
theorem vertices_arc (hA : g (-3 / 2) = (!₂[0, a], hA)) (hB : g (3 / 2) = (!₂[0, b], hB)) :
    vertices side (arcTangle side line h g st sA sB) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p ⟨⟨q, e⟩, he, hpos, _⟩ => ?_
  rcases q with i | q
  · obtain rfl : e = side i := he
    rw [endPos_arc_inl] at hpos
    exact lt_irrefl (0 : ℝ) hpos
  · rw [endPos_arc_inr, hA, hB] at hpos
    cases e <;> exact lt_irrefl (0 : ℝ) hpos

/-- An arc with ends within the bound `3` stays in the box. -/
theorem turnPoint_mem_box {a b hA hB t : ℝ} (ha : |a| ≤ 3) (hb : |b| ≤ 3) (hA3 : |hA| ≤ 3)
    (hB3 : |hB| ≤ 3) (ht : t ∈ Icc (-3 / 2 : ℝ) (3 / 2)) : turnPoint a b hA hB t ∈ box := by
  obtain ⟨h0, h3⟩ := turnX_nonneg ht
  refine ⟨h0, fun l => ?_, abs_turnH_le hA3 hB3⟩
  fin_cases l
  · show |turnX t| ≤ 3
    rw [abs_of_nonneg h0]
    linarith
  · show |turnY a b t| ≤ 3
    rw [abs_le] at *
    have hm := turnY_mem (a := a) (b := b) t
    rcases le_total a b with hle | hle
    · rw [uIcc_of_le hle] at hm
      constructor <;> linarith [hm.1, hm.2]
    · rw [uIcc_of_ge hle] at hm
      constructor <;> linarith [hm.1, hm.2]

/-- The derivative of the position along the wall. -/
theorem deriv_turnY (a b t : ℝ) :
    deriv (turnY a b) t = (b - a) * (deriv smoothTransition ((t + 1) / 2) * (1 / 2)) :=
  ((((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp t
    (((hasDerivAt_id t).add_const (1 : ℝ)).div_const 2)).const_mul (b - a) |>.const_add a).deriv

/-- Between different positions the velocity of the arc never projects to zero in the surface. -/
theorem turnVelocity_fst_ne {a b hA hB u : ℝ} (hab : a ≠ b) :
    (turnVelocity a b hA hB u).1 ≠ 0 := by
  intro hz
  have h0 : deriv turnX u = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hz
  have h1 : deriv (turnY a b) u = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hz
  rcases lt_or_ge (-1 : ℝ) u with hlo | hlo
  · rcases lt_or_ge u 1 with hhi | hhi
    · have hp := RibbonGraphB.deriv_smoothTransition_pos
        (x := (u + 1) / 2) ⟨by linarith, by linarith⟩
      rw [deriv_turnY] at h1
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact hab (sub_eq_zero.1 h2).symm
      · linarith
    · have hx : HasDerivWithinAt turnX (-1) (Ici 1) u := by
        refine (((hasDerivAt_id u).const_sub (3 / 2 : ℝ)).hasDerivWithinAt).congr
          (fun r hr => ?_) ?_ <;>
        · rw [turnX, turnProfile_of_ge ‹_›]
          simp only [id]
          ring
      have := ((contDiff_turnX.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt
        (s := Ici 1)).derivWithin (uniqueDiffOn_Ici 1 u hhi)
      rw [hx.derivWithin (uniqueDiffOn_Ici 1 u hhi)] at this
      linarith
  · have hx : HasDerivWithinAt turnX 1 (Iic (-1)) u := by
      refine (((hasDerivAt_id u).const_add (3 / 2 : ℝ)).hasDerivWithinAt).congr
        (fun r hr => ?_) ?_ <;>
      · rw [turnX, turnProfile_of_le ‹_›]
        simp only [id]
        ring
    have := ((contDiff_turnX.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt
      (s := Iic (-1))).derivWithin (uniqueDiffOn_Iic (-1) u hlo)
    rw [hx.derivWithin (uniqueDiffOn_Iic (-1) u hlo)] at this
    linarith

/-- An arc between different positions is injective. -/
theorem turnPoint_injOn {a b hA hB : ℝ} (hab : a ≠ b) :
    InjOn (turnPoint a b hA hB) (Icc (-3 / 2 : ℝ) (3 / 2)) := by
  intro u _ u' _ he
  have hx : turnX u = turnX u' := congrArg (fun v : ModelVec => v.1 0) he
  have hy : turnY a b u = turnY a b u' := congrArg (fun v : ModelVec => v.1 1) he
  have hS : smoothTransition ((u + 1) / 2) = smoothTransition ((u' + 1) / 2) := by
    simp only [turnY] at hy
    exact mul_left_cancel₀ (sub_ne_zero.2 hab.symm) (by linarith)
  rcases le_total u (-1) with hu1 | hu1
  · have h' : u' ≤ -1 := by
      rw [smoothTransition.zero_of_nonpos (show (u + 1) / 2 ≤ 0 by linarith)] at hS
      linarith [smoothTransition.zero_iff_nonpos.1 hS.symm]
    rw [turnX, turnX, turnProfile_of_le hu1, turnProfile_of_le h'] at hx
    linarith
  rcases le_total 1 u with hu2 | hu2
  · have h' : 1 ≤ u' := by
      rw [smoothTransition.one_of_one_le (show 1 ≤ (u + 1) / 2 by linarith)] at hS
      linarith [smoothTransition.eq_one_iff_one_le.1 hS.symm]
    rw [turnX, turnX, turnProfile_of_ge hu2, turnProfile_of_ge h'] at hx
    linarith
  rcases le_total u' (-1) with hu3 | hu3
  · have h' : u ≤ -1 := by
      rw [smoothTransition.zero_of_nonpos (show (u' + 1) / 2 ≤ 0 by linarith)] at hS
      linarith [smoothTransition.zero_iff_nonpos.1 hS]
    rw [turnX, turnX, turnProfile_of_le h', turnProfile_of_le hu3] at hx
    linarith
  rcases le_total 1 u' with hu4 | hu4
  · have h' : 1 ≤ u := by
      rw [smoothTransition.one_of_one_le (show 1 ≤ (u' + 1) / 2 by linarith)] at hS
      linarith [smoothTransition.eq_one_iff_one_le.1 hS]
    rw [turnX, turnX, turnProfile_of_ge h', turnProfile_of_ge hu4] at hx
    linarith
  · have := RibbonGraphB.strictMonoOn_smoothTransition.injOn
      (x₁ := (u + 1) / 2) (x₂ := (u' + 1) / 2) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hS
    linarith

/-- Straight legs outside the strip of the arc, with all wall heights different, form a tangle
with it. -/
theorem isTangle_turn (hl : ∀ i, |line i| ≤ 3) (hline : Function.Injective line)
    (hh : ∀ i, |h i| ≤ 3) (ha : |a| ≤ 3) (hb : |b| ≤ 3) (hA3 : |hA| ≤ 3) (hB3 : |hB| ≤ 3)
    (hab : a ≠ b) (hgap : ∀ i, line i ∉ uIcc a b)
    (hinj : Function.Injective (Fin.append h ![hA, hB])) :
    IsTangle side line (turnTangle side line h a b hA hB st sA sB) :=
  isTangle_arc hl hline hh (hasDerivAt_turnPoint a b hA hB) (contDiff_turnPoint a b hA hB)
    (fun _ _ => turnVelocity_fst_ne hab) (fun _ ht => turnPoint_mem_box ha hb hA3 hB3 ht)
    (fun _ ht => turnX_pos ht) (turnPoint_injOn hab)
    (fun i _ _ he => hgap i (he ▸ turnY_mem _)) (turnPoint_start a b hA hB)
    (turnPoint_end a b hA hB) (by simpa [turnPoint_start, turnPoint_end] using hinj)

/-- The oriented framed points of straight legs and an arc turning back. -/
theorem frames_turn (ha : |a| ≤ 3) (hb : |b| ≤ 3) (hA3 : |hA| ≤ 3) (hB3 : |hB| ≤ 3) :
    frames (turnTangle side line h a b hA hB st sA sB) =
      (⋃ i, ⋃ x ∈ Icc (0 : ℝ) 4, upPairs (stagePoint (fun _ => line i) (nearH (h i)) (line i) x)
        ((bif side i then (-1 : ℝ) else 1) •
          stageVelocity (fun _ => line i) (nearH (h i)) (line i) x)) ∪
      ⋃ t ∈ Icc (-3 / 2 : ℝ) (3 / 2),
        upPairs (turnPoint a b hA hB t) (turnVelocity a b hA hB t) :=
  frames_arc (hasDerivAt_turnPoint a b hA hB) fun _ ht => turnPoint_mem_box ha hb hA3 hB3 ht

/-- The end points of straight legs and an arc turning back with the state `l`. -/
theorem states_turn (l : Fin n) :
    states side (turnTangle side line h a b hA hB st sA sB) l =
      {p | ∃ i, Fin.append st ![sA, sB] i = l ∧ p = modelPoint
        (!₂[0, Fin.append line ![a, b] i], Fin.append h ![hA, hB] i)} := by
  rw [turnTangle, states_arc (turnPoint_start a b hA hB) (turnPoint_end a b hA hB),
    turnPoint_start, turnPoint_end]

/-- Straight legs and an arc turning back have no vertices. -/
theorem vertices_turn : vertices side (turnTangle side line h a b hA hB st sA sB) = ∅ :=
  vertices_arc (turnPoint_start a b hA hB) (turnPoint_end a b hA hB)

end WallTangle

end Skein
