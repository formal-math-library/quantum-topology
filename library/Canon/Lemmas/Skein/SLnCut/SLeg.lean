/-
A straight leg bent into two turns in front of a wall.
-/
import Canon.Lemmas.Skein.SLnCut.LegTangle

/-!
# A leg bent into two turns in front of a wall

A leg whose line is the highest can be bent upwards from the wall: it leaves the wall below its
line, turns back, turns again close to the wall and leaves along its line.  Bending is monotone
along the wall, so it is an isotopy away from the lower legs.

## Main definitions

* `Skein.WallTangle.sPoint`: the bent leg.

## Main results

* `Skein.WallTangle.IsBase.mk_plug_level_sLeg`: bending does not change the class of the web.
-/

open scoped Manifold ContDiff Topology
open Set Real Filter

universe u

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

/-- The distance of the bent leg from the wall, at the time `u ≥ 0`. -/
def sX (u : ℝ) : ℝ :=
  turnX (u - 3 / 2) + turnProfile (8 * u - 23) / 8 - (3 - u)

/-- The position along the wall of the bent leg: from `l - 4 μ` by `l - μ` to the line `l`. -/
def sY (l μ u : ℝ) : ℝ :=
  l - 4 * μ + 3 * μ * smoothTransition ((u - 1 / 2) / 2) + μ * smoothTransition (4 * u - 11)

/-- The height of the bent leg: `-2` at the wall. -/
def sH (u : ℝ) : ℝ :=
  -2 * smoothTransition (5 / 2 - 8 * u)

/-- The point of the bent leg at the time `u ≥ 0`. -/
def sPoint (l μ u : ℝ) : ModelVec :=
  (!₂[sX u, sY l μ u], sH u)

/-- The time of the bent leg at the depth `d`. -/
def sTime (d : ℝ) : ℝ :=
  4 * d + 11 / 4 * smoothTransition (4 * d / 3)

/-- The position along the wall of a leg climbing from `l - 4 μ` to its line `l`. -/
def climbY (l μ d : ℝ) : ℝ :=
  l - 4 * μ + 4 * μ * smoothTransition (4 * d / 3)

/-- A climbing leg, `r` of the way from the straight one. -/
def climbPoint (l μ r d : ℝ) : ModelVec :=
  (!₂[4 * d, (1 - r) * l + r * climbY l μ d], -2 * smoothTransition (5 / 2 - 8 * (4 * d)))

/-- A leg `r` of the way from the climbing one to the bent one. -/
def bendPoint (l μ r d : ℝ) : ModelVec :=
  (1 - r) • climbPoint l μ 1 d + r • sPoint l μ (sTime d)

/-- The turn profile is at least `1`. -/
theorem one_le_turnProfile (t : ℝ) : 1 ≤ turnProfile t := by
  rcases le_total t (-1) with h | h
  · rw [turnProfile_of_le h]
    linarith
  rcases le_total 1 t with h' | h'
  · rw [turnProfile_of_ge h']
    linarith
  · exact (turnProfile_mem ⟨h, h'⟩).1

/-- Up to `11 / 4` the distance is that of the first turn. -/
theorem sX_of_le {u : ℝ} (h : u ≤ 11 / 4) : sX u = turnX (u - 3 / 2) := by
  rw [sX, turnProfile_of_le (by linarith)]
  ring

/-- From `5 / 2` on the distance is that of the second turn. -/
theorem sX_of_ge {u : ℝ} (h : 5 / 2 ≤ u) : sX u = turnProfile (8 * u - 23) / 8 := by
  rw [sX, turnX, turnProfile_of_ge (show 1 ≤ u - 3 / 2 by linarith)]
  ring

/-- From `3` on the distance grows linearly. -/
theorem sX_of_top {u : ℝ} (h : 3 ≤ u) : sX u = u - 11 / 4 := by
  rw [sX_of_ge (by linarith), turnProfile_of_ge (by linarith)]
  ring

/-- Up to `1 / 2` the distance is the time. -/
theorem sX_of_bot {u : ℝ} (h : u ≤ 1 / 2) : sX u = u := by
  rw [sX_of_le (by linarith), turnX, turnProfile_of_le (by linarith)]
  ring

/-- Up to `11 / 4` the position is that of the first turn. -/
theorem sY_of_le (l μ : ℝ) {u : ℝ} (h : u ≤ 11 / 4) :
    sY l μ u = turnY (l - 4 * μ) (l - μ) (u - 3 / 2) := by
  rw [sY, turnY, smoothTransition.zero_of_nonpos (show 4 * u - 11 ≤ 0 by linarith),
    show (u - 3 / 2 + 1) / 2 = (u - 1 / 2) / 2 by ring]
  ring

/-- From `5 / 2` on the position is that of the second turn. -/
theorem sY_of_ge (l μ : ℝ) {u : ℝ} (h : 5 / 2 ≤ u) :
    sY l μ u = l - μ / 2 + μ * turnY (-1 / 2) (1 / 2) (8 * u - 23) := by
  rw [sY, turnY, smoothTransition.one_of_one_le (show 1 ≤ (u - 1 / 2) / 2 by linarith),
    show (8 * u - 23 + 1) / 2 = 4 * u - 11 by ring]
  ring

/-- From `5 / 16` on the bent leg has height zero. -/
theorem sH_of_ge {u : ℝ} (h : 5 / 16 ≤ u) : sH u = 0 := by
  rw [sH, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The distance of the bent leg is smooth. -/
theorem contDiff_sX : ContDiff ℝ ∞ sX :=
  ((contDiff_turnX.comp (contDiff_id.sub contDiff_const)).add
    ((contDiff_turnProfile.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const
      8)).sub (contDiff_const.sub contDiff_id)

/-- The position of the bent leg is smooth. -/
theorem contDiff_sY (l μ : ℝ) : ContDiff ℝ ∞ (sY l μ) :=
  (contDiff_const.add (contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const 2)))).add
    (contDiff_const.mul (smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- The height of the bent leg is smooth. -/
theorem contDiff_sH : ContDiff ℝ ∞ sH :=
  contDiff_const.mul (smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- The bent leg is smooth. -/
theorem contDiff_sPoint (l μ : ℝ) : ContDiff ℝ ∞ (sPoint l μ) := by
  refine ContDiff.prodMk ?_ contDiff_sH
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_sX
  · exact contDiff_sY l μ

/-- The velocity of the bent leg. -/
def sVelocity (l μ u : ℝ) : ModelVec :=
  (!₂[deriv sX u, deriv (sY l μ) u], deriv sH u)

/-- The velocity of the bent leg is `sVelocity`. -/
theorem hasDerivAt_sPoint (l μ u : ℝ) : HasDerivAt (sPoint l μ) (sVelocity l μ u) u := by
  refine HasDerivAt.prodMk ?_ (contDiff_sH.differentiable (by simp) u).hasDerivAt
  have h : HasDerivAt (fun w => ![sX w, sY l μ w]) ![deriv sX u, deriv (sY l μ) u] u :=
    hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨(contDiff_sX.differentiable (by simp) u).hasDerivAt,
      ((contDiff_sY l μ).differentiable (by simp) u).hasDerivAt⟩)
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt u h

/-- The bent leg never stops in the half-plane. -/
theorem sVelocity_fst_ne {l μ u : ℝ} (hμ : 0 < μ) : (sVelocity l μ u).1 ≠ 0 := by
  intro hz
  have h0 : deriv sX u = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hz
  have h1 : deriv (sY l μ) u = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hz
  rcases lt_or_ge u (11 / 4) with h | h
  · have hm : Iio (11 / 4 : ℝ) ∈ 𝓝 u := Iio_mem_nhds h
    rw [(eventuallyEq_of_mem hm fun w hw => sX_of_le (le_of_lt hw)).deriv_eq,
      deriv_comp_sub_const (f := turnX)] at h0
    rw [(eventuallyEq_of_mem hm fun w hw => sY_of_le l μ (le_of_lt hw)).deriv_eq,
      deriv_comp_sub_const (f := turnY (l - 4 * μ) (l - μ))] at h1
    refine turnVelocity_fst_ne (hA := 0) (hB := 0) (u := u - 3 / 2)
      (show l - 4 * μ ≠ l - μ by intro h; linarith) ?_
    ext i
    fin_cases i <;> assumption
  · have hm : Ioi (5 / 2 : ℝ) ∈ 𝓝 u := Ioi_mem_nhds (by linarith)
    have hin : HasDerivAt (fun w : ℝ => 8 * w - 23) 8 u := by
      simpa using ((hasDerivAt_id u).const_mul (8 : ℝ)).sub_const 23
    have hx : HasDerivAt (fun w => (5 / 2 - turnX (8 * w - 23)) / 8)
        (-(deriv turnX (8 * u - 23) * 8) / 8) u :=
      (((contDiff_turnX.differentiable (by simp) _).hasDerivAt.comp u hin).const_sub _).div_const 8
    have hy : HasDerivAt (fun w => l - μ / 2 + μ * turnY (-1 / 2) (1 / 2) (8 * w - 23))
        (μ * (deriv (turnY (-1 / 2) (1 / 2)) (8 * u - 23) * 8)) u :=
      ((((contDiff_turnY _ _).differentiable (by simp) _).hasDerivAt.comp u hin).const_mul μ
        ).const_add _
    rw [(eventuallyEq_of_mem hm fun w hw => show sX w = (5 / 2 - turnX (8 * w - 23)) / 8 by
      rw [sX_of_ge (le_of_lt hw), turnX]; ring).deriv_eq, hx.deriv] at h0
    rw [(eventuallyEq_of_mem hm fun w hw => sY_of_ge l μ (le_of_lt hw)).deriv_eq, hy.deriv] at h1
    refine turnVelocity_fst_ne (hA := 0) (hB := 0) (u := 8 * u - 23)
      (show (-1 / 2 : ℝ) ≠ 1 / 2 by norm_num) ?_
    ext i
    fin_cases i
    · show deriv turnX (8 * u - 23) = 0
      linarith
    · show deriv (turnY (-1 / 2) (1 / 2)) (8 * u - 23) = 0
      rcases mul_eq_zero.1 h1 with h2 | h2
      · linarith
      · linarith

/-- The position of the bent leg is monotone. -/
theorem sY_monotone (l : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) : Monotone (sY l μ) := fun p q h => by
  have h1 := mul_le_mul_of_nonneg_left (smoothTransition.monotone
    (show (p - 1 / 2) / 2 ≤ (q - 1 / 2) / 2 by linarith)) (show (0 : ℝ) ≤ 3 * μ by positivity)
  have h2 := mul_le_mul_of_nonneg_left (smoothTransition.monotone
    (show 4 * p - 11 ≤ 4 * q - 11 by linarith)) hμ
  simp only [sY]
  linarith

/-- The bent leg stays between `l - 4 μ` and `l` along the wall. -/
theorem sY_mem (l : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (u : ℝ) : sY l μ u ∈ Icc (l - 4 * μ) l := by
  have a := smoothTransition.nonneg ((u - 1 / 2) / 2)
  have b := smoothTransition.le_one ((u - 1 / 2) / 2)
  have c := smoothTransition.nonneg (4 * u - 11)
  have d := smoothTransition.le_one (4 * u - 11)
  constructor <;> simp only [sY] <;> nlinarith

/-- The bent leg does not meet itself. -/
theorem sPoint_injOn (l : ℝ) {μ : ℝ} (hμ : 0 < μ) : InjOn (sPoint l μ) (Ici 0) := by
  intro p _ q _ he
  wlog hpq : p ≤ q generalizing p q with H
  · exact (H ‹_› ‹_› he.symm (le_of_not_ge hpq)).symm
  have hx : sX p = sX q := congrArg (fun v : ModelVec => v.1 0) he
  have hy : sY l μ p = sY l μ q := congrArg (fun v : ModelVec => v.1 1) he
  have m1 := smoothTransition.monotone (show (p - 1 / 2) / 2 ≤ (q - 1 / 2) / 2 by linarith)
  have m2 := smoothTransition.monotone (show 4 * p - 11 ≤ 4 * q - 11 by linarith)
  simp only [sY] at hy
  have e1 : smoothTransition ((p - 1 / 2) / 2) = smoothTransition ((q - 1 / 2) / 2) :=
    le_antisymm m1 (by nlinarith)
  have e2 : smoothTransition (4 * p - 11) = smoothTransition (4 * q - 11) :=
    le_antisymm m2 (by nlinarith)
  rcases le_total p (1 / 2) with h1 | h1
  · rw [smoothTransition.zero_of_nonpos (show (p - 1 / 2) / 2 ≤ 0 by linarith)] at e1
    have h2 : q ≤ 1 / 2 := by linarith [smoothTransition.zero_iff_nonpos.1 e1.symm]
    rwa [sX_of_bot h1, sX_of_bot h2] at hx
  rcases lt_or_ge p (5 / 2) with h2 | h2
  · rcases le_total (5 / 2) q with h3 | h3
    · rw [smoothTransition.one_of_one_le (show 1 ≤ (q - 1 / 2) / 2 by linarith)] at e1
      linarith [smoothTransition.eq_one_iff_one_le.1 e1]
    · linarith [RibbonGraphB.strictMonoOn_smoothTransition.injOn
        (x₁ := (p - 1 / 2) / 2) (x₂ := (q - 1 / 2) / 2) ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ e1]
  rcases le_total p (11 / 4) with h3 | h3
  · rw [smoothTransition.zero_of_nonpos (show 4 * p - 11 ≤ 0 by linarith)] at e2
    have h4 : q ≤ 11 / 4 := by linarith [smoothTransition.zero_iff_nonpos.1 e2.symm]
    rw [sX_of_le h3, sX_of_le h4, turnX, turnX,
      turnProfile_of_ge (show 1 ≤ p - 3 / 2 by linarith),
      turnProfile_of_ge (show 1 ≤ q - 3 / 2 by linarith)] at hx
    linarith
  rcases lt_or_ge p 3 with h4 | h4
  · rcases le_total 3 q with h5 | h5
    · rw [smoothTransition.one_of_one_le (show 1 ≤ 4 * q - 11 by linarith)] at e2
      linarith [smoothTransition.eq_one_iff_one_le.1 e2]
    · linarith [RibbonGraphB.strictMonoOn_smoothTransition.injOn
        (x₁ := 4 * p - 11) (x₂ := 4 * q - 11) ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ e2]
  · rw [sX_of_top h4, sX_of_top (h4.trans hpq)] at hx
    linarith

/-- After time zero the bent leg is off the wall. -/
theorem sX_pos {u : ℝ} (hu : 0 < u) : 0 < sX u := by
  rcases le_total u (11 / 4) with h | h
  · rw [sX_of_le h]
    exact turnX_pos ⟨by linarith, by linarith⟩
  · rw [sX_of_ge (by linarith)]
    linarith [one_le_turnProfile (8 * u - 23)]

/-- Up to time `23 / 4` the distance lies in `[0, 3]`. -/
theorem sX_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (23 / 4)) : sX u ∈ Icc (0 : ℝ) 3 := by
  rcases le_total u (11 / 4) with h | h
  · rw [sX_of_le h]
    obtain ⟨h0, h1⟩ := turnX_nonneg (t := u - 3 / 2) ⟨by linarith [hu.1], by linarith⟩
    exact ⟨h0, by linarith⟩
  rcases le_total u 3 with h' | h'
  · rw [sX_of_ge (by linarith)]
    obtain ⟨h0, h1⟩ := turnProfile_mem (t := 8 * u - 23) ⟨by linarith, by linarith⟩
    exact ⟨by linarith, by linarith⟩
  · rw [sX_of_top h']
    exact ⟨by linarith, by linarith [hu.2]⟩

/-- The change of time is smooth. -/
theorem contDiff_sTime : ContDiff ℝ ∞ sTime :=
  (contDiff_const.mul contDiff_id).add (contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).div_const 3)))

/-- The change of time fixes zero. -/
theorem sTime_zero : sTime 0 = 0 := by
  simp [sTime, smoothTransition.zero_of_nonpos]

/-- From depth `3 / 4` on the time is affine in the depth. -/
theorem sTime_of_ge {d : ℝ} (hd : 3 / 4 ≤ d) : sTime d = 4 * d + 11 / 4 := by
  rw [sTime, smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The change of time is strictly increasing. -/
theorem strictMono_sTime : StrictMono sTime := fun p q h => by
  have := smoothTransition.monotone (show 4 * p / 3 ≤ 4 * q / 3 by linarith)
  simp only [sTime]
  linarith

/-- The transition is stationary outside the open unit interval. -/
theorem deriv_smoothTransition_eq_zero {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) :
    deriv smoothTransition x = 0 := by
  rcases hx with h | h
  · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => by
      rw [smoothTransition.zero_of_nonpos h]; exact smoothTransition.nonneg y)
  · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => by
      rw [smoothTransition.one_of_one_le h]; exact smoothTransition.le_one y)

/-- The derivative of the change of time. -/
theorem hasDerivAt_sTime (d : ℝ) :
    HasDerivAt sTime (4 + 11 / 3 * deriv smoothTransition (4 * d / 3)) d := by
  have h := ((hasDerivAt_id d).const_mul (4 : ℝ)).add
    ((((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) (4 * d / 3)).hasDerivAt.comp d
      (((hasDerivAt_id d).const_mul (4 : ℝ)).div_const 3)).const_mul (11 / 4 : ℝ))
  exact h.congr_deriv (by ring)

/-- The climbing position is smooth. -/
theorem contDiff_climbY (l μ : ℝ) : ContDiff ℝ ∞ (climbY l μ) :=
  contDiff_const.add (contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).div_const 3)))

/-- A climbing leg stays between `l - 4 μ` and `l` along the wall. -/
theorem climbY_mem (l : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (d : ℝ) :
    climbY l μ d ∈ Icc (l - 4 * μ) l := by
  have a := smoothTransition.nonneg (4 * d / 3)
  have b := smoothTransition.le_one (4 * d / 3)
  constructor <;> simp only [climbY] <;> nlinarith

/-- From depth `3 / 4` on a climbing leg is on its line. -/
theorem climbY_of_ge (l μ : ℝ) {d : ℝ} (hd : 3 / 4 ≤ d) : climbY l μ d = l := by
  rw [climbY, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Up to depth `3 / 4` a climbing leg climbs strictly. -/
theorem climbY_strictMonoOn (l : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    StrictMonoOn (climbY l μ) (Icc 0 (3 / 4)) := fun p hp q hq h => by
  have := RibbonGraphB.strictMonoOn_smoothTransition (a := 4 * p / 3) (b := 4 * q / 3)
    ⟨by linarith [hp.1], by linarith [hp.2]⟩ ⟨by linarith [hq.1], by linarith [hq.2]⟩
    (by linarith)
  simp only [climbY]
  nlinarith

/-- A climbing leg depends smoothly on weight and depth. -/
theorem contDiff_climbPoint (l μ : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => climbPoint l μ p.1 p.2 := by
  refine ContDiff.prodMk ?_ (contDiff_const.mul (smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_const.mul contDiff_snd)))))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.mul contDiff_snd
  · exact ((contDiff_const.sub contDiff_fst).mul contDiff_const).add
      (contDiff_fst.mul ((contDiff_climbY l μ).comp contDiff_snd))

/-- A bending leg depends smoothly on weight and depth. -/
theorem contDiff_bendPoint (l μ : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => bendPoint l μ p.1 p.2 :=
  ((contDiff_const.sub contDiff_fst).smul
    ((contDiff_climbPoint l μ).comp (contDiff_const.prodMk contDiff_snd))).add
    (contDiff_fst.smul ((contDiff_sPoint l μ).comp (contDiff_sTime.comp contDiff_snd)))

/-- The climbing family starts at the straight leg. -/
theorem climbPoint_zero (l μ d : ℝ) :
    climbPoint l μ 0 d = stagePoint (fun _ => l) (nearH (-2)) l (4 * d) := by
  refine Prod.ext ?_ ?_
  · simp [climbPoint, stagePoint, stageY]
  · show -2 * smoothTransition (5 / 2 - 8 * (4 * d)) = stageH (nearH (-2)) (4 * d)
    rw [stageH, nearH]
    rcases le_total (4 * d) (3 / 2) with h | h
    · rw [smoothTransition.one_of_one_le (show 1 ≤ 5 / 2 - 4 * d by linarith), mul_one]
    · rw [smoothTransition.zero_of_nonpos (show 5 / 2 - 8 * (4 * d) ≤ 0 by linarith), mul_zero,
        zero_mul]

variable {n k : ℕ} {side : Fin k → Bool} {line h : Fin k → ℝ} {j : Fin k} {μ : ℝ}
  {st : Fin k → Fin n}

/-- Every stage of climbing is a tangle. -/
theorem isTangle_climb (hl : ∀ i, |line i| ≤ 3) (hline : Function.Injective line)
    (hh : ∀ i, |h i| ≤ 3) (hinj : Function.Injective h) (hj : h j = -2) (hμ : 0 < μ)
    (hlow : -3 ≤ line j - 4 * μ) (hgap : ∀ i, i ≠ j → line i < line j - 4 * μ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    IsTangle side line (legTangle side line h j (climbPoint (line j) μ r) st) := by
  have hP : ContDiff ℝ ∞ (climbPoint (line j) μ r) :=
    (contDiff_climbPoint _ _).comp (contDiff_const.prodMk contDiff_id)
  have hd : ∀ d, HasDerivAt (climbPoint (line j) μ r) (deriv (climbPoint (line j) μ r) d) d :=
    fun d => (hP.differentiable (by simp) d).hasDerivAt
  have hYm : ∀ d, (climbPoint (line j) μ r d).1 1 ∈ Icc (line j - 4 * μ) (line j) := fun d =>
    (convex_Icc _ _) ⟨by linarith, le_rfl⟩ (climbY_mem _ hμ.le d) (sub_nonneg.2 hr.2) hr.1
      (by ring)
  have h3 := (abs_le.1 (hl j)).2
  refine isTangle_leg hl hline hh hP hd (fun d _ hz => ?_) (fun d hd34 => ?_) (fun d hdm => ?_)
    ?_ (fun d hdm => ?_) (fun p _ q _ he => ?_) (fun i hi d _ he => ?_) ?_
  · have hx : HasDerivAt (fun w => (climbPoint (line j) μ r w).1 0)
        ((deriv (climbPoint (line j) μ r) d).1 0) d :=
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).hasFDerivAt.comp_hasDerivAt d
          (hd d)
    have h4 : HasDerivAt (fun w : ℝ => 4 * w) 4 d := by
      simpa using (hasDerivAt_id d).const_mul (4 : ℝ)
    have := hx.unique h4
    rw [hz] at this
    simp at this
  · refine Prod.ext ?_ ?_
    · simp [climbPoint, climbY_of_ge _ _ hd34]
      ring
    · show -2 * smoothTransition (5 / 2 - 8 * (4 * d)) = 0
      rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  · refine ⟨show 0 ≤ 4 * d by linarith [hdm.1], fun i => ?_, ?_⟩
    · fin_cases i
      · show |4 * d| ≤ 3
        rw [abs_le]
        constructor <;> linarith [hdm.1, hdm.2]
      · show |(climbPoint (line j) μ r d).1 1| ≤ 3
        rw [abs_le]
        constructor <;> linarith [(hYm d).1, (hYm d).2]
    · show |-2 * smoothTransition _| ≤ 3
      rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
      norm_num
      linarith [smoothTransition.le_one (5 / 2 - 8 * (4 * d))]
  · show 4 * (0 : ℝ) = 0
    norm_num
  · show 0 < 4 * d
    linarith [hdm.1]
  · have : 4 * p = 4 * q := congrArg (fun v : ModelVec => v.1 0) he
    linarith
  · linarith [(hYm d).1, hgap i hi]
  · have : (climbPoint (line j) μ r 0).2 = h j := by
      rw [hj]
      norm_num [climbPoint, smoothTransition.one_of_one_le]
    rw [this, Function.update_eq_self]
    exact hinj

/-- Bending starts at the climbing leg. -/
theorem bendPoint_zero (l μ d : ℝ) : bendPoint l μ 0 d = climbPoint l μ 1 d := by
  simp [bendPoint]

/-- Bending ends at the bent leg. -/
theorem bendPoint_one (l μ d : ℝ) : bendPoint l μ 1 d = sPoint l μ (sTime d) := by
  simp [bendPoint]

/-- Every stage of bending is a tangle. -/
theorem isTangle_bend (hl : ∀ i, |line i| ≤ 3) (hline : Function.Injective line)
    (hh : ∀ i, |h i| ≤ 3) (hinj : Function.Injective h) (hj : h j = -2) (hμ : 0 < μ)
    (hlow : -3 ≤ line j - 4 * μ) (hgap : ∀ i, i ≠ j → line i < line j - 4 * μ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    IsTangle side line (legTangle side line h j (bendPoint (line j) μ r) st) := by
  set l := line j with hlj
  have h3 := (abs_le.1 (hl j)).2
  have hP : ContDiff ℝ ∞ (bendPoint l μ r) :=
    (contDiff_bendPoint _ _).comp (contDiff_const.prodMk contDiff_id)
  have hd : ∀ d, HasDerivAt (bendPoint l μ r) (deriv (bendPoint l μ r) d) d :=
    fun d => (hP.differentiable (by simp) d).hasDerivAt
  have hX : ∀ d, (bendPoint l μ r d).1 0 = (1 - r) * (4 * d) + r * sX (sTime d) := fun d => rfl
  have hY : ∀ d, (bendPoint l μ r d).1 1 = (1 - r) * climbY l μ d + r * sY l μ (sTime d) := by
    intro d
    show (1 - r) * ((1 - 1) * l + 1 * climbY l μ d) + r * sY l μ (sTime d) = _
    ring
  have hYm : ∀ d, (bendPoint l μ r d).1 1 ∈ Icc (l - 4 * μ) l := fun d => by
    rw [hY]
    exact (convex_Icc _ _) (climbY_mem _ hμ.le d) (sY_mem _ hμ.le _) (sub_nonneg.2 hr.2) hr.1
      (by ring)
  have htime : ∀ d ∈ Icc (0 : ℝ) (3 / 4), sTime d ∈ Icc (0 : ℝ) (23 / 4) := fun d hdm => by
    have h1 := strictMono_sTime.monotone hdm.1
    have h2 := strictMono_sTime.monotone hdm.2
    rw [sTime_zero] at h1
    rw [sTime_of_ge (le_refl (3 / 4 : ℝ))] at h2
    exact ⟨h1, by linarith⟩
  refine isTangle_leg hl hline hh hP hd (fun d hdm hz => ?_) (fun d hd34 => ?_) (fun d hdm => ?_)
    ?_ (fun d hdm => ?_) ?_ (fun i hi d _ he => ?_) ?_
  · rcases hr.2.lt_or_eq with hr1 | hr1
    swap
    · subst hr1
      have h1 : HasDerivAt (bendPoint l μ 1)
          ((4 + 11 / 3 * deriv smoothTransition (4 * d / 3)) • sVelocity l μ (sTime d)) d := by
        rw [show bendPoint l μ 1 = fun w => sPoint l μ (sTime w) from funext (bendPoint_one l μ)]
        exact (hasDerivAt_sPoint l μ _).scomp d (hasDerivAt_sTime d)
      rw [h1.deriv] at hz
      have hpos : 0 < 4 + 11 / 3 * deriv smoothTransition (4 * d / 3) := by
        have := (smoothTransition.monotone).deriv_nonneg (x := 4 * d / 3)
        linarith
      exact sVelocity_fst_ne hμ ((smul_eq_zero.1 (by simpa using hz)).resolve_left hpos.ne')
    have hx0 : HasDerivAt (fun w => (bendPoint l μ r w).1 0) ((deriv (bendPoint l μ r) d).1 0) d :=
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).hasFDerivAt.comp_hasDerivAt d
          (hd d)
    have hy0 : HasDerivAt (fun w => (bendPoint l μ r w).1 1) ((deriv (bendPoint l μ r) d).1 1) d :=
      ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).hasFDerivAt.comp_hasDerivAt d
          (hd d)
    have hx1 : HasDerivAt (fun w => (1 - r) * (4 * w) + r * sX (sTime w))
        ((1 - r) * 4 + r * (deriv sX (sTime d) *
          (4 + 11 / 3 * deriv smoothTransition (4 * d / 3)))) d :=
      (((hasDerivAt_id d).const_mul (4 : ℝ)).congr_deriv (mul_one _) |>.const_mul (1 - r)).add
        (((contDiff_sX.differentiable (by simp) _).hasDerivAt.comp d
          (hasDerivAt_sTime d)).const_mul r)
    have hy1 : HasDerivAt (fun w => (1 - r) * climbY l μ w + r * sY l μ (sTime w))
        ((1 - r) * (4 * μ * (deriv smoothTransition (4 * d / 3) * (4 / 3))) +
          r * (deriv (sY l μ) (sTime d) *
            (4 + 11 / 3 * deriv smoothTransition (4 * d / 3)))) d := by
      have hc : HasDerivAt (climbY l μ)
          (4 * μ * (deriv smoothTransition (4 * d / 3) * (4 / 3))) d := by
        have h := (((((smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
          (4 * d / 3)).hasDerivAt.comp d (((hasDerivAt_id d).const_mul (4 : ℝ)).div_const 3))
          ).const_mul (4 * μ)).const_add (l - 4 * μ)
        exact h.congr_deriv (by simp)
      exact (hc.const_mul (1 - r)).add
        ((((contDiff_sY l μ).differentiable (by simp) _).hasDerivAt.comp d
          (hasDerivAt_sTime d)).const_mul r)
    have ex := (funext hX ▸ hx0).unique hx1
    have ey := (funext hY ▸ hy0).unique hy1
    rw [hz] at ex ey
    by_cases hflat : 4 * d / 3 ≤ 0 ∨ 1 ≤ 4 * d / 3
    · have hdX : deriv sX (sTime d) = 1 := by
        rcases hflat with hf | hf
        · have : d = 0 := le_antisymm (by linarith) hdm.1
          subst this
          rw [sTime_zero, (eventuallyEq_of_mem (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
            fun w hw => sX_of_bot (le_of_lt hw)).deriv_eq]
          simp
        · rw [(eventuallyEq_of_mem (Ioi_mem_nhds (show 3 < sTime d by
              rw [sTime_of_ge (by linarith)]; linarith))
            fun w hw => sX_of_top (le_of_lt hw)).deriv_eq]
          simp
      rw [hdX, deriv_smoothTransition_eq_zero hflat] at ex
      simp at ex
      linarith [hr.1]
    · simp only [not_or, not_le] at hflat
      have h0 := RibbonGraphB.deriv_smoothTransition_pos (x := 4 * d / 3) hflat
      have h1 : 0 ≤ deriv (sY l μ) (sTime d) := (sY_monotone l hμ.le).deriv_nonneg
      have h2 : 0 < (1 - r) * (4 * μ * (deriv smoothTransition (4 * d / 3) * (4 / 3))) :=
        mul_pos (sub_pos.2 hr1) (mul_pos (by linarith) (mul_pos h0 (by norm_num)))
      have h4 : 0 ≤ r * (deriv (sY l μ) (sTime d) *
          (4 + 11 / 3 * deriv smoothTransition (4 * d / 3))) :=
        mul_nonneg hr.1 (mul_nonneg h1 (by linarith))
      simp at ey
      linarith
  · have hu : 23 / 4 ≤ sTime d := by rw [sTime_of_ge hd34]; linarith
    have hsY : sY l μ (sTime d) = l := by
      rw [sY, smoothTransition.one_of_one_le (show 1 ≤ (sTime d - 1 / 2) / 2 by linarith),
        smoothTransition.one_of_one_le (show 1 ≤ 4 * sTime d - 11 by linarith)]
      ring
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i
      · show (1 - r) * (4 * d) + r * sX (sTime d) = 4 * d
        rw [sX_of_top (by linarith), sTime_of_ge hd34]
        ring
      · show (bendPoint l μ r d).1 1 = l
        rw [hY, climbY_of_ge _ _ hd34, hsY]
        ring
    · show (1 - r) * (-2 * smoothTransition (5 / 2 - 8 * (4 * d))) + r * sH (sTime d) = 0
      rw [sH_of_ge (by linarith), smoothTransition.zero_of_nonpos (by linarith)]
      ring
  · obtain ⟨x0, x3⟩ := sX_mem (htime d hdm)
    refine ⟨?_, fun i => ?_, ?_⟩
    · rw [hX]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 hr.2) (by linarith [hdm.1])) (mul_nonneg hr.1 x0)
    · fin_cases i
      · show |(bendPoint l μ r d).1 0| ≤ 3
        rw [hX]
        exact abs_interp_le (abs_le.2 ⟨by linarith [hdm.1], by linarith [hdm.2]⟩)
          (abs_le.2 ⟨by linarith, x3⟩) hr
      · show |(bendPoint l μ r d).1 1| ≤ 3
        rw [abs_le]
        constructor <;> linarith [(hYm d).1, (hYm d).2]
    · have hb : ∀ w : ℝ, |-2 * smoothTransition w| ≤ 3 := fun w => by
        rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
        norm_num
        linarith [smoothTransition.le_one w]
      exact abs_interp_le (hb _) (hb _) hr
  · rw [hX, sTime_zero, sX_of_bot (by norm_num)]
    ring
  · rw [hX]
    have h1 : 0 < sX (sTime d) := sX_pos (sTime_zero ▸ strictMono_sTime hdm.1)
    rcases hr.2.lt_or_eq with hr1 | hr1
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hr1) (by linarith [hdm.1]))
        (mul_nonneg hr.1 h1.le)
    · subst hr1
      simpa using h1
  · intro p hp q hq he
    rcases hr.2.lt_or_eq with hr1 | hr1
    swap
    · subst hr1
      rw [bendPoint_one, bendPoint_one] at he
      have hm : ∀ w ∈ Icc (0 : ℝ) 1, sTime w ∈ Ici (0 : ℝ) := fun w hw =>
        sTime_zero ▸ strictMono_sTime.monotone hw.1
      exact strictMono_sTime.injective (sPoint_injOn l hμ (hm p hp) (hm q hq) he)
    have hy : (bendPoint l μ r p).1 1 = (bendPoint l μ r q).1 1 := by rw [he]
    have hsm : StrictMonoOn (fun w => (bendPoint l μ r w).1 1) (Icc 0 (3 / 4)) :=
      fun a ha b hb hab => by
        simp only [hY]
        exact add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left (climbY_strictMonoOn l hμ ha hb hab) (sub_pos.2 hr1))
          (mul_le_mul_of_nonneg_left (sY_monotone l hμ.le (strictMono_sTime hab).le) hr.1)
    have htop : ∀ w, 3 / 4 ≤ w →
        (bendPoint l μ r w).1 1 = (bendPoint l μ r (3 / 4)).1 1 ∧
          (bendPoint l μ r w).1 0 = 4 * w := by
      intro w hw
      have hs : ∀ v, 3 / 4 ≤ v → sY l μ (sTime v) = l := fun v hv => by
        rw [sY, sTime_of_ge hv,
          smoothTransition.one_of_one_le (show 1 ≤ (4 * v + 11 / 4 - 1 / 2) / 2 by linarith),
          smoothTransition.one_of_one_le (show 1 ≤ 4 * (4 * v + 11 / 4) - 11 by linarith)]
        ring
      refine ⟨?_, ?_⟩
      · rw [hY, hY, climbY_of_ge _ _ hw, climbY_of_ge _ _ le_rfl, hs w hw, hs _ le_rfl]
      · rw [hX, sX_of_top (by rw [sTime_of_ge hw]; linarith), sTime_of_ge hw]
        ring
    rcases le_total p (3 / 4) with hp' | hp' <;> rcases le_total q (3 / 4) with hq' | hq'
    · exact hsm.injOn ⟨hp.1, hp'⟩ ⟨hq.1, hq'⟩ hy
    · have hp34 : p = 3 / 4 := hsm.injOn ⟨hp.1, hp'⟩ ⟨by norm_num, le_rfl⟩
        (hy.trans (htop q hq').1)
      have e := congrArg (fun v : ModelVec => v.1 0) he
      simp only [(htop p hp34.ge).2, (htop q hq').2] at e
      linarith
    · have hq34 : q = 3 / 4 := hsm.injOn ⟨hq.1, hq'⟩ ⟨by norm_num, le_rfl⟩
        (hy.symm.trans (htop p hp').1)
      have e := congrArg (fun v : ModelVec => v.1 0) he
      simp only [(htop p hp').2, (htop q hq34.ge).2] at e
      linarith
    · have e := congrArg (fun v : ModelVec => v.1 0) he
      simp only [(htop p hp').2, (htop q hq').2] at e
      linarith
  · linarith [(hYm d).1, hgap i hi]
  · have : (bendPoint l μ r 0).2 = h j := by
      show (1 - r) * (-2 * smoothTransition (5 / 2 - 8 * (4 * 0))) + r * sH (sTime 0) = h j
      rw [hj, sTime_zero, sH]
      norm_num [smoothTransition.one_of_one_le]
      ring
    rw [this, Function.update_eq_self]
    exact hinj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {nC nE : ℕ}
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin k → Fin nE × Bool} {δ : Fin k → ℝ}
  {R : Type*} [CommRing R] {v : Rˣ}

/-- A level leg at the height `-2` whose line is the highest can be bent into two turns. -/
theorem IsBase.mk_plug_level_sLeg (hbase : IsBase o ψ f n c e loc δ line)
    (s : Fin nE → Bool → Fin n) (hl : ∀ i, |line i| ≤ 3) (hline : Function.Injective line)
    (hh : ∀ i, |h i| ≤ 3) (hinj : Function.Injective h) (hj : h j = -2) (hμ : 0 < μ)
    (hlow : -3 ≤ line j - 4 * μ) (hgap : ∀ i, i ≠ j → line i < line j - 4 * μ)
    (hL : IsTangle (fun i => (loc i).2) line (levelTangle (fun i => (loc i).2) line line h st))
    (hT : IsTangle (fun i => (loc i).2) line (legTangle (fun i => (loc i).2) line h j
      (fun d => sPoint (line j) μ (sTime d)) st)) :
    StatedSLnSkein.mk o R v (hbase.plug s hL) = StatedSLnSkein.mk o R v (hbase.plug s hT) := by
  have hN : IsTangle (fun i => (loc i).2) line (stagedTangle (fun i => (loc i).2) line
      (fun i _ => line i) (fun i => nearH (h i)) st) := isTangle_near hl hline hh hinj
  have hC := hbase.mk_plug_leg_congr (R := R) (v := v) (h := h) (j := j) (st := st) s
    (contDiff_climbPoint (line j) μ)
    (fun r hr => isTangle_climb hl hline hh hinj hj hμ hlow hgap hr)
  have hB := hbase.mk_plug_leg_congr (R := R) (v := v) (h := h) (j := j) (st := st) s
    (contDiff_bendPoint (line j) μ)
    (fun r hr => isTangle_bend hl hline hh hinj hj hμ hlow hgap hr)
  have e0 : legTangle (fun i => (loc i).2) line h j (climbPoint (line j) μ 0) st =
      stagedTangle (fun i => (loc i).2) line (fun i _ => line i) (fun i => nearH (h i)) st := by
    unfold legTangle stagedTangle
    congr 1
    funext a τ
    rcases a with i | a
    swap
    · exact a.elim0
    by_cases hij : i = j
    · subst hij
      simp only [Sum.elim_inl, if_true, climbPoint_zero, hj]
    · simp only [Sum.elim_inl, if_neg hij]
  have e1 : legTangle (fun i => (loc i).2) line h j (bendPoint (line j) μ 0) st =
      legTangle (fun i => (loc i).2) line h j (climbPoint (line j) μ 1) st := by
    rw [show bendPoint (line j) μ 0 = climbPoint (line j) μ 1 from funext (bendPoint_zero _ _)]
  have e2 : legTangle (fun i => (loc i).2) line h j (bendPoint (line j) μ 1) st =
      legTangle (fun i => (loc i).2) line h j (fun d => sPoint (line j) μ (sTime d)) st := by
    rw [show bendPoint (line j) μ 1 = fun d => sPoint (line j) μ (sTime d) from
      funext (bendPoint_one _ _)]
  simp only [e0] at hC
  simp only [e1, e2] at hB
  exact ((hbase.mk_plug_near_level s hl hline hh hinj hN hL).symm.trans hC).trans hB

end WallTangle

end Skein
