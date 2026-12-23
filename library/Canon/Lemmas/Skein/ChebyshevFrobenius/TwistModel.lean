/-
The twisted strip seen in a tube: the turning angle along the axis and the two model bands.
-/
import Canon.Lemmas.Skein.CoverFrame
import Canon.Lemmas.Skein.TwistCount
import Canon.Lemmas.Skein.TwistSurgery
import Canon.Skein.Kauffman

/-!
# The twisted strip in a tube

A tube around a band of a framed link which passes an oriented ball as the flat strip can be
chosen so that on the window of the ball it is the chart of the ball, the coordinate along the
axis of the tube being `x` with `8 (x - 1/2)` the first coordinate of the ball, the second
coordinate of the tube `8` times finer than that of the ball (`Skein.KCF.IsAdaptedTube`).  In such a
tube the band, made thinner, is the flat band `Skein.KCF.flatLift`, and the band with the flat strip
replaced by the twisted strip is the band `Skein.KCF.twistLift`, which turns once per period about
the axis by the angle `Skein.KCF.turnAngle`, with elliptic cross-sections.

## Main definitions

* `Skein.KCF.turnAngle`: the angle of the twisted strip continued along the axis.
* `Skein.KCF.flatLift`, `Skein.KCF.twistLift`: the flat band and the turning band along the axis.

## Main results

* `Skein.KCF.turnAngle_eq`, `Skein.KCF.contDiff_turnAngle`, `Skein.KCF.turnAngle_add_one`: the
  turning angle on a period, its smoothness and its advance by one full turn per period.
* `Skein.KCF.isBandFamilyMod_axisBand`: a band along the first axis whose cross-sections are
  segments in the direction of a smooth periodic field of non-zero vectors normal to the axis is
  a band modulo the integer translations along the axis.
* `Skein.KCF.isBandFamilyMod_flatLift`, `Skein.KCF.isBandFamilyMod_twistLift`: the flat band and
  the turning band are bands modulo the integer translations along the axis.
* `Skein.KCF.inner_coreField_twistLift_pos`: the turning band lies on the side of the frame of
  the flat band turned by the turning angle.
-/

open Set Filter Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace Skein.KCF

/-! ### The turning angle -/

/-- The angle of the twisted strip continued along the axis of a tube: on the period around
`x = 1/2 + k`, for an integer `k`, it is `twistAngle (8 (x - 1/2 - k)) + 2 π k`.  It is constant
near the integers and advances by one full turn per period. -/
def turnAngle (x : ℝ) : ℝ :=
  twistAngle (8 * (x - 1 / 2 - round (x - 1 / 2))) + round (x - 1 / 2) * (2 * Real.pi)

/-- The turning angle on the period around `1/2 + k`. -/
theorem turnAngle_eq {x : ℝ} {k : ℤ} (h : |x - 1 / 2 - k| ≤ 1 / 2) :
    turnAngle x = twistAngle (8 * (x - 1 / 2 - k)) + k * (2 * Real.pi) := by
  unfold turnAngle
  set y : ℝ := x - 1 / 2 with hy
  have hr := abs_sub_round y
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨h3, h4⟩ := abs_le.1 hr
  have hlt : ((k : ℝ) - round y) < 2 ∧ -2 < ((k : ℝ) - round y) := ⟨by linarith, by linarith⟩
  have hk : k - round y < 2 ∧ -2 < k - round y := by
    constructor
    · exact_mod_cast hlt.1
    · exact_mod_cast hlt.2
  obtain hk0 | hk1 | hk2 : k - round y = 0 ∨ k - round y = 1 ∨ k - round y = -1 := by omega
  · have : round y = k := by omega
    rw [this]
  · have hkr : (k : ℝ) = round y + 1 := by
      have : k = round y + 1 := by omega
      exact_mod_cast this
    have e1 : y - round y = 1 / 2 := by linarith
    have e2 : y - k = -(1 / 2) := by linarith
    rw [e1, e2, StripSurgery.twistAngle_of_ge (by norm_num),
      StripSurgery.twistAngle_of_le (by norm_num), hkr]
    ring
  · have hkr : (k : ℝ) = round y - 1 := by
      have : k = round y - 1 := by omega
      exact_mod_cast this
    have e1 : y - round y = -(1 / 2) := by linarith
    have e2 : y - k = 1 / 2 := by linarith
    rw [e1, e2, StripSurgery.twistAngle_of_le (by norm_num),
      StripSurgery.twistAngle_of_ge (by norm_num), hkr]
    ring

/-- The turning angle advances by full turns when the parameter advances by an integer. -/
theorem turnAngle_add_intCast (x : ℝ) (k : ℤ) :
    turnAngle (x + k) = turnAngle x + k * (2 * Real.pi) := by
  unfold turnAngle
  have h : x + k - 1 / 2 = x - 1 / 2 + k := by ring
  rw [h, round_add_intCast]
  push_cast
  rw [show x - 1 / 2 + k - (round (x - 1 / 2) + k) = x - 1 / 2 - round (x - 1 / 2) by ring]
  ring

/-- The turning angle advances by one full turn per period. -/
theorem turnAngle_add_one (x : ℝ) : turnAngle (x + 1) = turnAngle x + 2 * Real.pi := by
  have h := turnAngle_add_intCast x 1
  simpa using h

/-- Near an integer `n` the turning angle is the constant `2 π n`. -/
theorem turnAngle_of_abs_sub_le {x : ℝ} {n : ℤ} (h : |x - n| ≤ 3 / 8) :
    turnAngle x = n * (2 * Real.pi) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_total x n with hx | hx
  · have hk : |x - 1 / 2 - ((n - 1 : ℤ) : ℝ)| ≤ 1 / 2 := by
      push_cast
      rw [abs_le]
      constructor <;> linarith
    rw [turnAngle_eq hk, StripSurgery.twistAngle_of_ge (by push_cast; linarith)]
    push_cast
    ring
  · have hk : |x - 1 / 2 - (n : ℝ)| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    rw [turnAngle_eq hk, StripSurgery.twistAngle_of_le (by linarith), zero_add]

/-- The turning angle is smooth. -/
theorem contDiff_turnAngle : ContDiff ℝ ∞ turnAngle := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = ⌊x⌋
  · -- near an integer the angle is constant
    have hev : turnAngle =ᶠ[𝓝 x] fun _ => (⌊x⌋ : ℝ) * (2 * Real.pi) := by
      have hopen : Ioo (x - 3 / 8) (x + 3 / 8) ∈ 𝓝 x :=
        Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [hopen] with z hz
      refine turnAngle_of_abs_sub_le ?_
      rw [← hx, abs_le]
      constructor <;> linarith [hz.1, hz.2]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · -- between two integers the angle is the angle of the twisted strip
    have h1 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (Ne.symm hx)
    have h2 : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
    have hev : turnAngle =ᶠ[𝓝 x]
        fun z => twistAngle (8 * (z - 1 / 2 - ⌊x⌋)) + ⌊x⌋ * (2 * Real.pi) := by
      filter_upwards [Ioo_mem_nhds h1 h2] with z hz
      refine turnAngle_eq ?_
      rw [abs_le]
      constructor <;> linarith [hz.1, hz.2]
    have hsm : ContDiff ℝ ∞ fun z : ℝ =>
        twistAngle (8 * (z - 1 / 2 - ⌊x⌋)) + ⌊x⌋ * (2 * Real.pi) :=
      (StripSurgery.contDiff_twistAngle.comp (by fun_prop)).add contDiff_const
    exact hsm.contDiffAt.congr_of_eventuallyEq hev

/-! ### Bands along the axis -/

/-- The band along the first axis of `ℝ³` whose cross-section at the parameter `s` is the
segment from `-u s` to `u s` through the point `(s, 0, 0)` of the axis. -/
def axisBand (u : ℝ → EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  p.1 • EuclideanSpace.single 0 1 + p.2 • u p.1

/-- A band along the axis with smooth cross-sections is smooth. -/
theorem contDiff_axisBand {u : ℝ → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (axisBand u) :=
  (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul (hu.comp contDiff_fst))

/-- The derivative of a band along the axis across the band is the direction of its
cross-section. -/
theorem fderiv_axisBand_snd {u : ℝ → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) (s t : ℝ) :
    fderiv ℝ (axisBand u) (s, t) (0, 1) = u s := by
  have h1 := hasDerivAt_snd_of_contDiff (contDiff_axisBand hu) s t
  have h3 : HasDerivAt (fun r : ℝ => r • u s) (u s) t := by
    simpa using (hasDerivAt_id t).smul_const (u s)
  have h2 : HasDerivAt
      (fun r : ℝ => s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) + r • u s) (u s) t :=
    h3.const_add _
  exact h1.unique h2

/-- The derivative of a band along the axis at a point of the axis, along the axis, is the unit
vector of the axis. -/
theorem fderiv_axisBand_fst {u : ℝ → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) (s : ℝ) :
    fderiv ℝ (axisBand u) (s, 0) (1, 0) = EuclideanSpace.single 0 1 := by
  have h1 := hasDerivAt_fst_of_contDiff (contDiff_axisBand hu) s 0
  have h2 : HasDerivAt (fun r : ℝ => axisBand u (r, 0)) (EuclideanSpace.single 0 1) s := by
    have h3 : HasDerivAt (fun r : ℝ => r • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace.single 0 1) s := by
      simpa using
        (hasDerivAt_id s).smul_const (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))
    have h4 : (fun r : ℝ => axisBand u (r, 0)) =
        fun r : ℝ => r • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
      funext r
      simp [axisBand]
    rw [h4]
    exact h3
  exact h1.unique h2

/-- The first coordinate of a band along the axis whose cross-sections are normal to the axis is
the parameter along the band. -/
theorem axisBand_apply_zero {u : ℝ → EuclideanSpace ℝ (Fin 3)} (h0 : ∀ s, u s 0 = 0)
    (p : ℝ × ℝ) : axisBand u p 0 = p.1 := by
  simp [axisBand, h0]

/-- A band along the first axis of `ℝ³` whose cross-sections are segments in the direction of a
smooth field of non-zero vectors normal to the axis, of period `1`, is a band modulo the integer
translations along the axis. -/
theorem isBandFamilyMod_axisBand {u : ℝ → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u)
    (h0 : ∀ s, u s 0 = 0) (hne : ∀ s, u s ≠ 0) (hper : ∀ (s : ℝ) (k : ℤ), u (s + k) = u s) :
    IsBandFamilyMod (AddSubgroup.zmultiples
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) fun _ : Fin 1 => axisBand u := by
  have hsm := contDiff_axisBand hu
  refine ⟨fun _ => hsm, fun _ s t => ?_, fun _ s t _ => ?_, fun i j s t s' t' _ _ h => ?_⟩
  · refine AddSubgroup.mem_zmultiples_iff.2 ⟨1, ?_⟩
    have h1 := hper s 1
    rw [Int.cast_one] at h1
    simp only [axisBand, h1, one_zsmul]
    module
  · -- the derivative keeps the first coordinate, and across the band it is the cross-section
    set L := fderiv ℝ (axisBand u) (s, t) with hL
    have hfst : ∀ v : ℝ × ℝ, L v 0 = v.1 := by
      intro v
      have hd : HasFDerivAt (axisBand u) L (s, t) :=
        (hsm.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hp : HasFDerivAt (fun p : ℝ × ℝ => axisBand u p 0)
          ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp L) (s, t) :=
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp
          (s, t) hd
      have hq : HasFDerivAt (fun p : ℝ × ℝ => axisBand u p 0)
          (ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) := by
        have : (fun p : ℝ × ℝ => axisBand u p 0) = fun p => p.1 := by
          funext p
          exact axisBand_apply_zero h0 p
        rw [this]
        exact hasFDerivAt_fst
      have := congrArg (fun f : ℝ × ℝ →L[ℝ] ℝ => f v) (hp.unique hq)
      simpa using this
    have hzero : ∀ v : ℝ × ℝ, L v = 0 → v = 0 := by
      intro v hv
      have hv1 : v.1 = 0 := by
        rw [← hfst v, hv]
        rfl
      have hv2 : v = v.2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp [hv1]
      have hLv : L v = v.2 • u s := by
        conv_lhs => rw [hv2]
        rw [map_smul, hL, fderiv_axisBand_snd hu]
      rw [hLv] at hv
      have hv3 : v.2 = 0 := (smul_eq_zero.1 hv).resolve_right (hne s)
      rw [hv2, hv3, zero_smul]
    intro v w hvw
    have := hzero (v - w) (by rw [map_sub, hvw, sub_self])
    exact sub_eq_zero.1 this
  · obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 h
    have hm0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hm
    simp only [PiLp.sub_apply, axisBand_apply_zero h0] at hm0
    have hs : s' = s + ((-m : ℤ) : ℝ) := by
      have : (m : ℝ) = s - s' := by simpa using hm0
      push_cast
      linarith
    have hu' : u s' = u s := by rw [hs, hper]
    have hdiff : (t - t') • u s = 0 := by
      have h1 : axisBand u (s, t) - axisBand u (s', t') =
          (s - s') • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) + (t - t') • u s := by
        simp only [axisBand, hu']
        module
      have h2 : m • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) =
          (s - s') • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
        have : (m : ℝ) = s - s' := by simpa using hm0
        rw [← this, Int.cast_smul_eq_zsmul]
      rw [h1, ← h2] at hm
      exact add_left_cancel (hm.symm.trans (add_zero _).symm)
    have ht : t = t' := sub_eq_zero.1 ((smul_eq_zero.1 hdiff).resolve_right (hne s))
    exact ⟨Subsingleton.elim _ _, ht, -m, hs⟩

/-! ### The flat band and the turning band -/

/-- The flat band of half-width `a` along the first axis of `ℝ³`: the point `(x, a t, 0)`. -/
def flatLift (a : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1, a * p.2, 0]

/-- The band along the first axis of `ℝ³` which makes one full right-handed turn per period: its
cross-section at `x` is the segment of the flat band turned about the axis by the angle
`turnAngle x`, with the third coordinate stretched by `8`: the point
`(x, a t cos (turnAngle x), 8 a t sin (turnAngle x))`. -/
def twistLift (a : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1, a * p.2 * Real.cos (turnAngle p.1), 8 * a * p.2 * Real.sin (turnAngle p.1)]

/-- The flat band is the band along the axis with constant cross-sections. -/
theorem flatLift_eq_axisBand (a : ℝ) : flatLift a = axisBand fun _ => !₂[0, a, 0] := by
  funext p
  ext i
  fin_cases i <;> simp [flatLift, axisBand, mul_comm]

/-- The turning band is the band along the axis whose cross-sections turn by the turning
angle. -/
theorem twistLift_eq_axisBand (a : ℝ) :
    twistLift a =
      axisBand fun s => !₂[0, a * Real.cos (turnAngle s), 8 * a * Real.sin (turnAngle s)] := by
  funext p
  ext i
  fin_cases i <;> simp [twistLift, axisBand] <;> ring

/-- The cross-sections of the turning band depend smoothly on the parameter. -/
theorem contDiff_twistLift_section (a : ℝ) :
    ContDiff ℝ ∞ fun s : ℝ =>
      (!₂[0, a * Real.cos (turnAngle s), 8 * a * Real.sin (turnAngle s)] :
        EuclideanSpace ℝ (Fin 3)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (0 : ℝ))
  · simpa using (contDiff_const.mul contDiff_turnAngle.cos :
      ContDiff ℝ ∞ fun s : ℝ => a * Real.cos (turnAngle s))
  · simpa using (contDiff_const.mul contDiff_turnAngle.sin :
      ContDiff ℝ ∞ fun s : ℝ => 8 * a * Real.sin (turnAngle s))

/-- The flat band is a band modulo the period of the tube. -/
theorem isBandFamilyMod_flatLift {a : ℝ} (ha : a ≠ 0) :
    IsBandFamilyMod (AddSubgroup.zmultiples
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) fun _ : Fin 1 => flatLift a := by
  rw [flatLift_eq_axisBand]
  refine isBandFamilyMod_axisBand contDiff_const (fun _ => by simp) (fun _ h => ha ?_)
    fun _ _ => rfl
  simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h

/-- The turning band is a band modulo the period of the tube. -/
theorem isBandFamilyMod_twistLift {a : ℝ} (ha : a ≠ 0) :
    IsBandFamilyMod (AddSubgroup.zmultiples
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) fun _ : Fin 1 => twistLift a := by
  rw [twistLift_eq_axisBand]
  refine isBandFamilyMod_axisBand (contDiff_twistLift_section a) (fun _ => by simp)
    (fun s h => ?_) fun s k => ?_
  · have h1 : a * Real.cos (turnAngle s) = 0 := by
      simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
    have h2 : 8 * a * Real.sin (turnAngle s) = 0 := by
      simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
    have hc : Real.cos (turnAngle s) = 0 := (mul_eq_zero.1 h1).resolve_left ha
    have hs : Real.sin (turnAngle s) = 0 :=
      (mul_eq_zero.1 h2).resolve_left (mul_ne_zero (by norm_num) ha)
    have := Real.cos_sq_add_sin_sq (turnAngle s)
    rw [hc, hs] at this
    norm_num at this
  · rw [turnAngle_add_intCast, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The turning band lies on the side of the frame of the flat band turned by `turnAngle`. -/
theorem inner_coreField_twistLift_pos {a : ℝ} (ha : a ≠ 0) (s : ℝ) :
    0 < ⟪coreField (fun _ : Fin 1 => twistLift a) 0 s,
      frameField (fun _ : Fin 1 => flatLift a) (fun _ => turnAngle) 0 s⟫_ℝ := by
  have h1 : coreField (fun _ : Fin 1 => twistLift a) 0 s =
      !₂[0, a * Real.cos (turnAngle s), 8 * a * Real.sin (turnAngle s)] := by
    rw [coreField, twistLift_eq_axisBand, fderiv_axisBand_snd (contDiff_twistLift_section a)]
  have h2 : coreVel (fun _ : Fin 1 => flatLift a) 0 s = EuclideanSpace.single 0 1 := by
    rw [coreVel, flatLift_eq_axisBand, fderiv_axisBand_fst contDiff_const]
  have h3 : coreField (fun _ : Fin 1 => flatLift a) 0 s = !₂[0, a, 0] := by
    rw [coreField, flatLift_eq_axisBand, fderiv_axisBand_snd contDiff_const]
  have h4 : frameField (fun _ : Fin 1 => flatLift a) (fun _ => turnAngle) 0 s =
      !₂[0, a * Real.cos (turnAngle s), a * Real.sin (turnAngle s)] := by
    rw [frameField, coreNormal, h2, h3]
    ext i
    fin_cases i <;>
      simp [Knot.normalRot, Knot.normalPart, Knot.normalQuarter, Knot.cross, Knot.inner_eq_three,
        mul_comm]
  rw [h1, h4, Knot.inner_eq_three]
  have hcs := Real.cos_sq_add_sin_sq (turnAngle s)
  have ha2 : 0 < a ^ 2 := by positivity
  have e : ∀ c d : ℝ, (!₂[0, a * c, 8 * a * d] : EuclideanSpace ℝ (Fin 3)) 0 *
      (!₂[0, a * c, a * d] : EuclideanSpace ℝ (Fin 3)) 0 +
      (!₂[0, a * c, 8 * a * d] : EuclideanSpace ℝ (Fin 3)) 1 *
      (!₂[0, a * c, a * d] : EuclideanSpace ℝ (Fin 3)) 1 +
      (!₂[0, a * c, 8 * a * d] : EuclideanSpace ℝ (Fin 3)) 2 *
      (!₂[0, a * c, a * d] : EuclideanSpace ℝ (Fin 3)) 2 = a ^ 2 * (c ^ 2 + 8 * d ^ 2) := by
    intro c d
    simp
    ring
  rw [e]
  have hpos : 0 < Real.cos (turnAngle s) ^ 2 + 8 * Real.sin (turnAngle s) ^ 2 := by
    nlinarith [sq_nonneg (Real.sin (turnAngle s))]
  positivity

end Skein.KCF
