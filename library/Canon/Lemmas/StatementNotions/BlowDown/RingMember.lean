/-
The cable turned below and between the bends of a ring with two legs.
-/
import Canon.Lemmas.StatementNotions.BlowDown.CableRing
import Canon.Lemmas.StatementNotions.BlowDown.RingProfile

/-!
# The member of the class of a twisted circle

A cable makes `-ε` turns near the bottom of its box; then the ring is born on its right, the
cable and the rising leg make `ε` turns about the axis of the cable, and the ring dies.  Above,
below and between these steps the tangle is flat: in the plane `y = 0` with the blackboard
framing.

## Main definitions

* `StatementNotions.BlowDown.memberPhase`, `memberCircle`, `memberFrame`: the data.

## Main results

* `StatementNotions.BlowDown.IsRingRoom.isCableRing_member`
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace StatementNotions.BlowDown

open TangleB.Curve (graphRays graphFrames spunPath)

/-- Heights, in units of the height of the box, at which the member is flat. -/
def flatLevels : Set ℝ :=
  Iio (1 / 20) ∪ Ioo (3 / 20) (2 / 5) ∪ Ioi (3 / 5)

/-- The flat levels form an open set. -/
theorem isOpen_flatLevels : IsOpen flatLevels :=
  (isOpen_Iio.union isOpen_Ioo).union isOpen_Ioi

/-- The phase of the cable: `-ε` turns near the bottom, `ε` turns in the middle. -/
def memberPhase (H : ℝ) (ε : ℤ) (z : ℝ) : ℝ :=
  2 * π * ε * (middleTurn (z / H) - lowerTurn (z / H))

/-- The ring with two legs, turned by the sweep. -/
def memberCircle (x₀ r ρ H : ℝ) (ε : ℤ) (s : ℝ) : ℝ × ℝ × ℝ :=
  cylPoint x₀ (r + ρ * ringRadial s) (2 * π * ε * ringSweep s) (H * ringLevel s)

/-- The framing of the ring: against the angle. -/
def memberFrame (ε : ℤ) (s : ℝ) : ℝ × ℝ × ℝ :=
  cylVec (2 * π * ε * ringSweep s) 0 (-1) 0

/-- The cosine and the sine of whole turns. -/
theorem cos_sin_turn (ε n : ℤ) :
    cos (2 * π * ε * n) = 1 ∧ sin (2 * π * ε * n) = 0 := by
  have e : 2 * π * (ε : ℝ) * n = ((ε * n : ℤ) : ℝ) * (2 * π) := by push_cast; ring
  rw [e, cos_int_mul_two_pi]
  exact ⟨rfl, sin_eq_zero_iff.2 ⟨2 * (ε * n), by push_cast; ring⟩⟩

theorem continuous_sin_turn : Continuous fun t : ℝ => sin (2 * π * t) := by
  fun_prop

/-- On a flat level the cable has made a whole number of turns. -/
theorem exists_turns_eq_intCast {x : ℝ} (h : x ∈ flatLevels) :
    ∃ n : ℤ, middleTurn x - lowerTurn x = n := by
  rcases h with (h | ⟨h1, h2⟩) | h
  · exact ⟨0, by rw [middleTurn_of_le (by linarith [mem_Iio.1 h]), lowerTurn_of_le (mem_Iio.1 h).le]
                 simp⟩
  · exact ⟨-1, by rw [middleTurn_of_le h2.le, lowerTurn_of_ge h1.le]; simp⟩
  · exact ⟨0, by rw [middleTurn_of_ge (mem_Ioi.1 h).le,
      lowerTurn_of_ge (by linarith [mem_Ioi.1 h])]; simp⟩

/-- On a flat level the phase is trivial. -/
theorem cos_sin_memberPhase {H z : ℝ} (ε : ℤ) (h : z / H ∈ flatLevels) :
    cos (memberPhase H ε z) = 1 ∧ sin (memberPhase H ε z) = 0 := by
  obtain ⟨n, hn⟩ := exists_turns_eq_intCast h
  rw [memberPhase, hn]
  exact cos_sin_turn ε n

/-- On a flat level a strand of the cable stands over its own abscissa, vertically. -/
theorem spunPath_memberPhase {H z : ℝ} (x₀ x : ℝ) (ε : ℤ) (h : z / H ∈ flatLevels) :
    spunPath x₀ x (memberPhase H ε) z = (x, 0) ∧
      deriv (spunPath x₀ x (memberPhase H ε)) z = 0 := by
  have hval : ∀ y, y / H ∈ flatLevels → spunPath x₀ x (memberPhase H ε) y = (x, 0) := fun y hy => by
    obtain ⟨hc, hs⟩ := cos_sin_memberPhase ε hy
    simp [spunPath, hc, hs]
  have hev : spunPath x₀ x (memberPhase H ε) =ᶠ[𝓝 z] fun _ => (x, 0) :=
    ((continuous_id.div_const H).continuousAt.eventually
      (isOpen_flatLevels.mem_nhds h)).mono hval
  exact ⟨hval z h, by rw [hev.deriv_eq, deriv_const]⟩

section Circle

variable (x₀ r ρ H : ℝ) (ε : ℤ)

/-- On a flat level the ring lies in the plane `y = 0` with the blackboard framing. -/
theorem memberCircle_of_flat {s : ℝ} (h : ringLevel s ≤ 2 / 5 ∨ 3 / 5 ≤ ringLevel s) :
    memberCircle x₀ r ρ H ε s = (x₀ + (r + ρ * ringRadial s), 0, H * ringLevel s) ∧
      memberFrame ε s = (0, -1, 0) := by
  obtain ⟨n, hn⟩ := exists_ringSweep_eq_intCast h
  obtain ⟨hc, hs⟩ := cos_sin_turn ε n
  simp [memberCircle, memberFrame, cylPoint, cylVec, hn, hc, hs]

/-- The ring is differentiable. -/
theorem differentiable_memberCircle : Differentiable ℝ (memberCircle x₀ r ρ H ε) := by
  have hΘ : ContDiff ℝ ∞ fun s => 2 * π * (ε : ℝ) * ringSweep s :=
    contDiff_const.mul contDiff_ringSweep
  have hR : ContDiff ℝ ∞ fun s => r + ρ * ringRadial s :=
    contDiff_const.add (contDiff_const.mul contDiff_ringRadial)
  exact ((contDiff_const.add (hR.mul (contDiff_cos.comp hΘ))).prodMk
    ((hR.mul (contDiff_sin.comp hΘ)).prodMk
      (contDiff_const.mul contDiff_ringLevel))).differentiable (by simp)

/-- The vertical velocity of the ring. -/
theorem deriv_memberCircle_height (s : ℝ) :
    (deriv (memberCircle x₀ r ρ H ε) s).2.2 = H * (π / 2 * sin (2 * π * s)) := by
  have h : HasDerivAt (fun t => (memberCircle x₀ r ρ H ε t).2.2)
      (deriv (memberCircle x₀ r ρ H ε) s).2.2 s :=
    ((differentiable_memberCircle x₀ r ρ H ε) s).hasDerivAt.snd.snd
  exact h.unique ((hasDerivAt_ringLevel s).const_mul H)

/-- The velocity of the ring at a level point. -/
theorem deriv_memberCircle_of_sin_eq_zero {s : ℝ} (h : sin (2 * π * s) = 0) :
    (deriv (memberCircle x₀ r ρ H ε) s).1 = -(ρ * (8 * π * cos (2 * π * s))) := by
  have hev : (fun t => (memberCircle x₀ r ρ H ε t).1) =ᶠ[𝓝 s]
      fun t => x₀ + (r + ρ * ringRadial t) := by
    have hl : ringLevel s < 2 / 5 ∨ 3 / 5 < ringLevel s := by
      have := sin_sq_add_cos_sq (2 * π * s)
      rw [h] at this
      rcases le_or_gt 0 (cos (2 * π * s)) with hc | hc
      · exact Or.inl (by simp only [ringLevel]; nlinarith)
      · exact Or.inr (by simp only [ringLevel]; nlinarith)
    have hc := contDiff_ringLevel.continuous.continuousAt (x := s)
    rcases hl with hl | hl
    · filter_upwards [hc.eventually (gt_mem_nhds hl)] with t ht
      rw [(memberCircle_of_flat x₀ r ρ H ε (Or.inl ht.le)).1]
    · filter_upwards [hc.eventually (lt_mem_nhds hl)] with t ht
      rw [(memberCircle_of_flat x₀ r ρ H ε (Or.inr ht.le)).1]
  have h1 : HasDerivAt (fun t => (memberCircle x₀ r ρ H ε t).1)
      (deriv (memberCircle x₀ r ρ H ε) s).1 s :=
    ((differentiable_memberCircle x₀ r ρ H ε) s).hasDerivAt.fst
  have h2 : HasDerivAt (fun t => x₀ + (r + ρ * ringRadial t)) (ρ * deriv ringRadial s) s :=
    ((((contDiff_ringRadial.differentiable (by simp)) s).hasDerivAt.const_mul ρ).const_add
      r).const_add x₀
  rw [h1.unique (h2.congr_of_eventuallyEq hev), deriv_ringRadial_of_sin_eq_zero h]
  ring

/-- The rising leg: a strand at the distance `r - ρ` from the axis, turned in the middle. -/
theorem memberCircle_of_half_lt_sin {s : ℝ} (h : 1 / 2 < sin (2 * π * s)) :
    memberCircle x₀ r ρ H ε s =
        (x₀ + (r - ρ) * cos (2 * π * ε * middleTurn (ringLevel s)),
          (r - ρ) * sin (2 * π * ε * middleTurn (ringLevel s)), H * ringLevel s) ∧
      memberFrame ε s = (sin (2 * π * ε * middleTurn (ringLevel s)),
        -cos (2 * π * ε * middleTurn (ringLevel s)), 0) := by
  obtain ⟨n, hn, -⟩ := exists_ringSweep_eq s
  have hX : ringRadial s = -1 := saturation_of_le (by linarith)
  have e : 2 * π * (ε : ℝ) * ringSweep s =
      2 * π * ε * middleTurn (ringLevel s) + ((ε * n : ℤ) : ℝ) * (2 * π) := by
    rw [hn (by linarith)]
    push_cast
    ring
  simp only [memberCircle, memberFrame, cylPoint, cylVec, hX, e, cos_add_int_mul_two_pi,
    sin_add_int_mul_two_pi, Prod.mk.injEq]
  refine ⟨⟨by ring, by ring, trivial⟩, by ring, by ring, trivial⟩

/-- The falling leg: a vertical strand at the distance `r + ρ` from the axis. -/
theorem memberCircle_of_sin_lt {s : ℝ} (h : sin (2 * π * s) < -(1 / 2)) :
    memberCircle x₀ r ρ H ε s = (x₀ + (r + ρ), 0, H * ringLevel s) ∧
      memberFrame ε s = (0, -1, 0) := by
  obtain ⟨n, -, hn⟩ := exists_ringSweep_eq s
  have hX : ringRadial s = 1 := saturation_of_ge (by linarith)
  obtain ⟨hc, hs⟩ := cos_sin_turn ε n
  simp [memberCircle, memberFrame, cylPoint, cylVec, hX, hn (by linarith), hc, hs]

/-- The velocity on the rising leg is a positive multiple of that of the turned strand. -/
theorem deriv_memberCircle_of_half_lt_sin (hH : H ≠ 0) {s : ℝ}
    (h : 1 / 2 < sin (2 * π * s)) :
    deriv (memberCircle x₀ r ρ H ε) s = (H * (π / 2 * sin (2 * π * s))) •
      ((deriv (spunPath x₀ (x₀ + (r - ρ)) fun z => 2 * π * ε * middleTurn (z / H))
          (H * ringLevel s)).1,
        (deriv (spunPath x₀ (x₀ + (r - ρ)) fun z => 2 * π * ε * middleTurn (z / H))
          (H * ringLevel s)).2, (1 : ℝ)) := by
  set φ : ℝ → ℝ := fun z => 2 * π * ε * middleTurn (z / H) with hφ
  set P := spunPath x₀ (x₀ + (r - ρ)) φ with hP
  have hφd : Differentiable ℝ φ :=
    (contDiff_const.mul (contDiff_middleTurn.comp (contDiff_id.div_const H))).differentiable
      (by simp)
  have hP' := TangleB.Curve.hasDerivAt_spunPath x₀ (x₀ + (r - ρ)) (hφd (H * ringLevel s))
  rw [← hP] at hP'
  have hev : memberCircle x₀ r ρ H ε =ᶠ[𝓝 s]
      fun t => ((P (H * ringLevel t)).1, (P (H * ringLevel t)).2, H * ringLevel t) := by
    filter_upwards [(continuous_sin_turn.continuousAt (x := s)).eventually
      (lt_mem_nhds h)] with t ht
    rw [(memberCircle_of_half_lt_sin x₀ r ρ H ε ht).1]
    simp [hP, hφ, spunPath, mul_div_cancel_left₀ _ hH]
  have hl := (hasDerivAt_ringLevel s).const_mul H
  have hc := hP'.scomp s hl
  have hc1 : HasDerivAt (fun t => (P (H * ringLevel t)).1) _ s := hc.fst
  have hc2 : HasDerivAt (fun t => (P (H * ringLevel t)).2) _ s := hc.snd
  have hd := HasDerivAt.prodMk hc1 (HasDerivAt.prodMk hc2 hl)
  rw [(HasDerivAt.congr_of_eventuallyEq hd hev).deriv, hP'.deriv]
  simp only [Prod.smul_mk, smul_eq_mul, mul_one]

/-- The velocity on the falling leg is vertical. -/
theorem deriv_memberCircle_of_sin_lt {s : ℝ} (h : sin (2 * π * s) < -(1 / 2)) :
    deriv (memberCircle x₀ r ρ H ε) s = (0, 0, H * (π / 2 * sin (2 * π * s))) := by
  have hev : memberCircle x₀ r ρ H ε =ᶠ[𝓝 s] fun t => (x₀ + (r + ρ), 0, H * ringLevel t) := by
    filter_upwards [(continuous_sin_turn.continuousAt (x := s)).eventually
      (gt_mem_nhds h)] with t ht
    exact (memberCircle_of_sin_lt x₀ r ρ H ε ht).1
  have hd : HasDerivAt (fun t => (x₀ + (r + ρ), (0 : ℝ), H * ringLevel t))
      (0, 0, H * (π / 2 * sin (2 * π * s))) s :=
    (hasDerivAt_const s _).prodMk
      ((hasDerivAt_const s _).prodMk ((hasDerivAt_ringLevel s).const_mul H))
  exact (hd.congr_of_eventuallyEq hev).deriv

end Circle

variable {cable : List (ℝ × Bool)} {x₀ r ρ H : ℝ}

/-- **The data of the member are a turned cable with a ring round it.** -/
theorem IsRingRoom.isCableRing_member (hr : IsRingRoom cable x₀ r ρ H) (ε : ℤ) :
    IsCableRing cable x₀ r ρ H (memberPhase H ε) (memberCircle x₀ r ρ H ε) (memberFrame ε) := by
  have hρ := hr.pos
  have hH := hr.height_pos
  refine isCableRing_cylindrical hr ?_ ?_ ?_
    (contDiff_const.add (contDiff_const.mul contDiff_ringRadial))
    (contDiff_const.mul contDiff_ringSweep) (contDiff_const.mul contDiff_ringLevel)
    contDiff_const contDiff_const contDiff_const ε (fun s => ?_) (fun s => ?_)
    (fun s hs s' hs' eR eZ _ _ => ?_) (fun s => ?_) fun s c e1 e2 e3 => ?_
  · exact contDiff_const.mul ((contDiff_middleTurn.comp (contDiff_id.div_const H)).sub
      (contDiff_lowerTurn.comp (contDiff_id.div_const H)))
  · simp [memberPhase, middleTurn_of_le (show (0 : ℝ) ≤ 2 / 5 by norm_num),
      lowerTurn_of_le (show (0 : ℝ) ≤ 1 / 20 by norm_num)]
  · simp [memberPhase, div_self hH.ne', middleTurn_of_ge (show (3 / 5 : ℝ) ≤ 1 by norm_num),
      lowerTurn_of_ge (show (3 / 20 : ℝ) ≤ 1 by norm_num)]
  · refine ⟨by rw [ringRadial_periodic], ?_, by rw [ringLevel_periodic], rfl, rfl, rfl⟩
    rw [ringSweep_add_one]
    ring
  · have hX := abs_le.1 (abs_saturation_le (-sin (2 * π * s)))
    have hl := ringLevel_mem s
    simp only [ringRadial]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [hl.1, hl.2]
  · exact eq_of_ringRadial_eq hs hs' (mul_left_cancel₀ hρ.1.ne' (by linarith))
      (mul_left_cancel₀ hH.ne' eZ)
  · by_cases h : sin (2 * π * s) = 0
    · refine Or.inl ?_
      have hd : HasDerivAt (fun s => r + ρ * ringRadial s) (ρ * deriv ringRadial s) s :=
        (((contDiff_ringRadial.differentiable (by simp)) s).hasDerivAt.const_mul ρ).const_add r
      rw [hd.deriv, deriv_ringRadial_of_sin_eq_zero h]
      have hc : cos (2 * π * s) ≠ 0 := fun hc => by
        have := sin_sq_add_cos_sq (2 * π * s)
        rw [h, hc] at this
        norm_num at this
      simp [hρ.1.ne', hc, pi_ne_zero]
    · exact Or.inr (Or.inr (by
        rw [((hasDerivAt_ringLevel s).const_mul H).deriv]
        simp [hH.ne', h, pi_ne_zero]))
  · -- a multiple of the velocity without radial and vertical part is zero
    have hc : c = 0 := by
      by_contra hc
      have hd : HasDerivAt (fun s => r + ρ * ringRadial s) (ρ * deriv ringRadial s) s :=
        (((contDiff_ringRadial.differentiable (by simp)) s).hasDerivAt.const_mul ρ).const_add r
      rw [hd.deriv] at e1
      rw [((hasDerivAt_ringLevel s).const_mul H).deriv] at e3
      have hs : sin (2 * π * s) = 0 := by
        simpa [hc, hH.ne', pi_ne_zero] using e3.symm
      have hcos : cos (2 * π * s) = 0 := by
        rw [deriv_ringRadial_of_sin_eq_zero hs] at e1
        simpa [hc, hρ.1.ne', pi_ne_zero] using e1.symm
      have := sin_sq_add_cos_sq (2 * π * s)
      rw [hs, hcos] at this
      norm_num at this
    simp [hc] at e2

/-- At a height inside the box where it meets neither a bend nor a turn the member is in the
plane `y = 0` and vertical. -/
theorem IsRingRoom.member_vertical (hr : IsRingRoom cable x₀ r ρ H) (ε : ℤ)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ (hr.isCableRing_member ε).tangle.toTangleB.jets)
    (hf : j.1.2.2 / H ∈ flatLevels)
    (hb : j.1.2.2 / H < 1 / 4 ∨ j.1.2.2 / H ∈ Ioo (1 / 3 : ℝ) (2 / 3) ∨ 3 / 4 < j.1.2.2 / H) :
    j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0 := by
  have hH := hr.height_pos
  rcases ((hr.isCableRing_member ε).mem_jets_tangle).1 hj with hj | ⟨s, rfl⟩
  · obtain ⟨i, z, -, rfl⟩ :=
      ((hr.isCableRing_member ε).isGraphBraid.mem_jets_tangle fun i => (cable.get i).2).1 hj
    obtain ⟨hv, hd⟩ := spunPath_memberPhase x₀ (cable.get i).1 ε hf
    simp only [hv, hd, Prod.smul_mk, Prod.fst_zero, Prod.snd_zero, smul_zero, and_self]
  · have hz : (memberCircle x₀ r ρ H ε s).2.2 / H = ringLevel s := mul_div_cancel_left₀ _ hH.ne'
    rw [hz] at hf hb
    obtain ⟨hl1, hl2⟩ := ringLevel_mem s
    obtain ⟨ha, hb⟩ : ringLevel s ∈ Ioo (1 / 3 : ℝ) (2 / 3) := by
      rcases hb with h | h | h
      · linarith
      · exact h
      · linarith
    have hfl : ringLevel s ≤ 2 / 5 ∨ 3 / 5 ≤ ringLevel s := by
      rcases hf with (h | h) | h
      · exact Or.inl (by linarith [mem_Iio.1 h])
      · exact Or.inl h.2.le
      · exact Or.inr (mem_Ioi.1 h).le
    have hsc := sin_sq_add_cos_sq (2 * π * s)
    simp only [ringLevel] at ha hb
    rcases le_or_gt 0 (sin (2 * π * s)) with hs | hs
    · have h2 : 1 / 2 < sin (2 * π * s) := by nlinarith
      have hev : memberCircle x₀ r ρ H ε =ᶠ[𝓝 s]
          fun t => (x₀ + (r - ρ), 0, H * ringLevel t) := by
        filter_upwards [(continuous_sin_turn.continuousAt (x := s)).eventually (lt_mem_nhds h2),
          (contDiff_ringLevel.continuous.continuousAt (x := s)).eventually
            (isOpen_flatLevels.mem_nhds hf)] with t ht hft
        have hfl : ringLevel t ≤ 2 / 5 ∨ 3 / 5 ≤ ringLevel t := by
          rcases hft with (h | h) | h
          · exact Or.inl (by linarith [mem_Iio.1 h])
          · exact Or.inl h.2.le
          · exact Or.inr (mem_Ioi.1 h).le
        rw [(memberCircle_of_flat x₀ r ρ H ε hfl).1,
          show ringRadial t = -1 from saturation_of_le (by linarith)]
        simp [sub_eq_add_neg]
      have hd : HasDerivAt (fun t => (x₀ + (r - ρ), (0 : ℝ), H * ringLevel t))
          (0, 0, H * (π / 2 * sin (2 * π * s))) s :=
        (hasDerivAt_const s _).prodMk
          ((hasDerivAt_const s _).prodMk ((hasDerivAt_ringLevel s).const_mul H))
      simp only [(memberCircle_of_flat x₀ r ρ H ε hfl).1, (hd.congr_of_eventuallyEq hev).deriv,
        and_self]
    · have h2 : sin (2 * π * s) < -(1 / 2) := by nlinarith
      simp only [(memberCircle_of_sin_lt x₀ r ρ H ε h2).1,
        deriv_memberCircle_of_sin_lt x₀ r ρ H ε h2, and_self]

/-- On the flat levels the framing of the member is `(0, -1, 0)`. -/
theorem IsRingRoom.member_flat (hr : IsRingRoom cable x₀ r ρ H) (ε : ℤ)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ (hr.isCableRing_member ε).tangle.framing)
    (hf : q.1.2.2 / H ∈ flatLevels) : q.2 = (0, -1, 0) := by
  rw [(hr.isCableRing_member ε).framing_tangle] at hq
  rcases hq with hq | ⟨s, rfl⟩
  · simp only [mem_iUnion] at hq
    obtain ⟨b, -, z, -, rfl⟩ := hq
    obtain ⟨hc, hs⟩ := cos_sin_memberPhase ε hf
    simp [hc, hs]
  · have hz : (memberCircle x₀ r ρ H ε s).2.2 / H = ringLevel s :=
      mul_div_cancel_left₀ _ hr.height_pos.ne'
    rw [hz] at hf
    refine (memberCircle_of_flat x₀ r ρ H ε ?_).2
    rcases hf with (h | h) | h
    · exact Or.inl (by linarith [mem_Iio.1 h])
    · exact Or.inl h.2.le
    · exact Or.inr (mem_Ioi.1 h).le

end StatementNotions.BlowDown

end
