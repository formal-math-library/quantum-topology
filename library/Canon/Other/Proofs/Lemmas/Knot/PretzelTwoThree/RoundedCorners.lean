import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.StraightChart
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.TurnWindow

/-!
# Rounded corners in straight coordinates

Paths in pieces, paths continued by an advance in every unit, and the rounded corners of two
straight strands, which are the branches of the smoothing hyperbolas.

## Main definitions

* `Canon.PretzelTwoThree.switchPath`
* `Canon.PretzelTwoThree.unitRepeat`
* `Canon.PretzelTwoThree.cornerPoint`

## Main results

* `Canon.PretzelTwoThree.isStraightKnot_unitRepeat`
* `Canon.PretzelTwoThree.exists_cornerPoint_eq`
-/

noncomputable section

open Real Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

/-! ### Paths in pieces -/

section Pieces

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The path that is `lo` up to `a`, then `mid`, and `hi` from `b` on. -/
def switchPath (a b : ℝ) (lo mid hi : ℝ → X) (z : ℝ) : X :=
  if z ≤ a then lo z else if z < b then mid z else hi z

variable {a b r z : ℝ} {lo mid hi : ℝ → X}

section

omit [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma switchPath_of_le (h : z ≤ a) : switchPath a b lo mid hi z = lo z := if_pos h

lemma switchPath_of_mem (h : z ∈ Ioo a b) : switchPath a b lo mid hi z = mid z := by
  rw [switchPath, if_neg h.1.not_ge, if_pos h.2]

lemma switchPath_of_ge (hab : a < b) (h : b ≤ z) : switchPath a b lo mid hi z = hi z := by
  rw [switchPath, if_neg (hab.trans_le h).not_ge, if_neg h.not_gt]

end

/-- Pieces that agree round the changes give a smooth path. -/
lemma contDiff_switchPath (hr : 0 < r) (hab : a + r < b) (hlo : ContDiff ℝ ∞ lo)
    (hmid : ContDiff ℝ ∞ mid) (hhi : ContDiff ℝ ∞ hi)
    (ha : ∀ z, |z - a| < r → lo z = mid z) (hb : ∀ z, |z - b| < r → mid z = hi z) :
    ContDiff ℝ ∞ (switchPath a b lo mid hi) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases lt_or_ge z a with h | h
  · exact hlo.contDiffAt.congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds h) fun y hy => switchPath_of_le (le_of_lt hy))
  rcases lt_or_ge z b with h' | h'
  · refine hmid.contDiffAt.congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds (show a - r < z by linarith) h') fun y hy => ?_)
    rcases le_or_gt y a with c | c
    · rw [switchPath_of_le c]
      exact ha y (abs_lt.2 ⟨by linarith [hy.1], by linarith⟩)
    · exact switchPath_of_mem ⟨c, hy.2⟩
  · refine hhi.contDiffAt.congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds (show b - r < z by linarith)) fun y hy => ?_)
    have hy' : b - r < y := hy
    rcases lt_or_ge y b with c | c
    · rw [switchPath_of_mem ⟨by linarith, c⟩]
      exact hb y (abs_lt.2 ⟨by linarith, by linarith⟩)
    · exact switchPath_of_ge (by linarith) c

/-- The continuation of a path on the unit interval that advances by `v` in every unit. -/
def unitRepeat (v : X) (f : ℝ → X) (t : ℝ) : X := f (Int.fract t) + (⌊t⌋ : ℝ) • v

variable {v : X} {f : ℝ → X}

lemma unitRepeat_add_one (v : X) (f : ℝ → X) (t : ℝ) :
    unitRepeat v f (t + 1) = unitRepeat v f t + v := by
  simp only [unitRepeat, Int.fract_add_one, Int.floor_add_one, Int.cast_add, Int.cast_one,
    add_smul, one_smul, add_assoc]

lemma eventually_unitRepeat (hfit : ∀ᶠ x in 𝓝 0, f (x + 1) = f x + v) (t : ℝ) :
    unitRepeat v f =ᶠ[𝓝 t] fun x => f (x - ⌊t⌋) + (⌊t⌋ : ℝ) • v := by
  have hc : Tendsto (fun x : ℝ => x - ⌊t⌋) (𝓝 t) (𝓝 (Int.fract t)) :=
    (continuous_id.sub continuous_const).tendsto t
  rcases (Int.fract_nonneg t).eq_or_lt with e | h
  · rw [← e] at hc
    filter_upwards [hc.eventually (hfit.and (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos))]
      with x ⟨hx, h1, h2⟩
    rcases lt_or_ge (x - ⌊t⌋) 0 with c | c
    · have hf : ⌊x⌋ = ⌊t⌋ - 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [unitRepeat, Int.fract, hf, Int.cast_sub, Int.cast_one,
        show x - ((⌊t⌋ : ℝ) - 1) = x - ⌊t⌋ + 1 by ring, hx, sub_smul, one_smul]
      abel
    · rw [unitRepeat, Int.fract, Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩]
  · filter_upwards [hc.eventually (Ioo_mem_nhds h (Int.fract_lt_one t))] with x hx
    rw [unitRepeat, Int.fract, Int.floor_eq_iff.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩]

lemma contDiff_unitRepeat (hf : ContDiff ℝ ∞ f) (hfit : ∀ᶠ x in 𝓝 0, f (x + 1) = f x + v) :
    ContDiff ℝ ∞ (unitRepeat v f) :=
  contDiff_iff_contDiffAt.2 fun t =>
    ((hf.comp (contDiff_id.sub contDiff_const)).add contDiff_const).contDiffAt
      |>.congr_of_eventuallyEq (eventually_unitRepeat hfit t)

lemma deriv_unitRepeat (hfit : ∀ᶠ x in 𝓝 0, f (x + 1) = f x + v) (t : ℝ) :
    deriv (unitRepeat v f) t = deriv f (Int.fract t) := by
  rw [(eventually_unitRepeat hfit t).deriv_eq, deriv_add_const, deriv_comp_sub_const]
  rfl

end Pieces

/-- A path on the unit interval that is injective modulo the periods repeats to one. -/
lemma exists_int_of_unitRepeat_eq {f : ℝ → ℝ × ℝ × ℝ} {K J : ℤ}
    (hinj : ∀ x ∈ Ico (0 : ℝ) 1, ∀ y ∈ Ico (0 : ℝ) 1, ∀ k l : ℤ,
      f x = f y + ((k : ℝ), (l : ℝ), 0) → x = y) (a b : ℝ)
    (h : ∃ k l : ℤ, unitRepeat ((K : ℝ), (J : ℝ), 0) f a =
      unitRepeat ((K : ℝ), (J : ℝ), 0) f b + ((k : ℝ), (l : ℝ), 0)) : ∃ m : ℤ, b = a + m := by
  obtain ⟨k, l, e⟩ := h
  have e' : f (Int.fract a) = f (Int.fract b) + (((k + (⌊b⌋ - ⌊a⌋) * K : ℤ) : ℝ),
      ((l + (⌊b⌋ - ⌊a⌋) * J : ℤ) : ℝ), 0) := by
    rw [unitRepeat, unitRepeat] at e
    rw [eq_sub_of_add_eq e]
    simp [Prod.ext_iff]
    exact ⟨by ring, by ring⟩
  have h := hinj _ ⟨Int.fract_nonneg a, Int.fract_lt_one a⟩ _
    ⟨Int.fract_nonneg b, Int.fract_lt_one b⟩ _ _ e'
  exact ⟨⌊b⌋ - ⌊a⌋, by push_cast; linarith [Int.fract_add_floor a, Int.fract_add_floor b]⟩

/-- A path on the unit interval that fits with an advance by whole periods, stays between the top
and the bottom, is injective modulo the periods and whose angles move repeats to a knot in
straight coordinates. -/
theorem isStraightKnot_unitRepeat {f : ℝ → ℝ × ℝ × ℝ} {K J : ℤ} (hf : ContDiff ℝ ∞ f)
    (hfit : ∀ᶠ x in 𝓝 0, f (x + 1) = f x + ((K : ℝ), (J : ℝ), 0))
    (htime : ∀ x ∈ Ico (0 : ℝ) 1, (f x).2.2 ∈ Icc (3 / 20 : ℝ) (9 / 20))
    (hinj : ∀ x ∈ Ico (0 : ℝ) 1, ∀ y ∈ Ico (0 : ℝ) 1, ∀ k l : ℤ,
      f x = f y + ((k : ℝ), (l : ℝ), 0) → x = y)
    (hmov : ∀ x ∈ Ico (0 : ℝ) 1, (deriv f x).1 ≠ 0 ∨ (deriv f x).2.1 ≠ 0) :
    IsStraightKnot (unitRepeat ((K : ℝ), (J : ℝ), 0) f) where
  smooth := contDiff_unitRepeat hf hfit
  time_mem t := by
    simpa [unitRepeat] using htime _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  periodic t := ⟨K, J, unitRepeat_add_one _ _ t⟩
  injective a b h := exists_int_of_unitRepeat_eq hinj a b h
  moving t := by
    rw [deriv_unitRepeat hfit]
    exact hmov _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩

lemma periodShifts_range_unitRepeat (f : ℝ → ℝ × ℝ × ℝ) (K J : ℤ) :
    periodShifts (range (unitRepeat ((K : ℝ), (J : ℝ), (0 : ℝ)) f)) =
      periodShifts (f '' Ico 0 1) := by
  ext y
  constructor
  · rintro ⟨k, l, t, e⟩
    refine ⟨k - ⌊t⌋ * K, l - ⌊t⌋ * J, Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_⟩
    rw [unitRepeat] at e
    rw [eq_sub_of_add_eq e]
    simp [Prod.ext_iff]
    exact ⟨by ring, by ring⟩
  · rintro ⟨k, l, x, hx, e⟩
    refine ⟨k, l, x, ?_⟩
    rw [unitRepeat, Int.fract_eq_self.2 hx, Int.floor_eq_zero_iff.2 hx, Int.cast_zero, zero_smul,
      add_zero, e]

/-! ### Rounded corners -/

lemma neg_one_mul_self : (-1 : ℝ) * -1 = 1 := by norm_num

variable {s q : ℝ}

/-- The rounded corner at the scale `s` with the signs `a`, `b` of the edges and `e` of the side,
as offsets in straight coordinates. -/
def cornerPoint (s a b e q : ℝ) : ℝ × ℝ × ℝ :=
  (a * (q + e * roundedDist s q) / 2, b * (q - e * roundedDist s q) / 2, 0)

lemma contDiff_cornerPoint (hs : 0 < s) (a b e : ℝ) : ContDiff ℝ ∞ (cornerPoint s a b e) :=
  (((contDiff_const.mul (contDiff_id.add (contDiff_const.mul (contDiff_roundedDist hs)))).div_const
    2)).prodMk ((((contDiff_const.mul
      (contDiff_id.sub (contDiff_const.mul (contDiff_roundedDist hs)))).div_const 2)).prodMk
        contDiff_const)

lemma cornerPoint_of_ge (hs : 0 < s) (a b : ℝ) (h : s / 2 ≤ q) :
    cornerPoint s a b 1 q = (a * q, 0, 0) ∧ cornerPoint s a b (-1) q = (0, b * q, 0) := by
  have e : roundedDist s q = q := by
    rw [roundedDist_eq_abs hs (h.trans (le_abs_self _)), abs_of_nonneg (by linarith)]
  constructor <;> simp [cornerPoint, e] <;> ring

lemma cornerPoint_of_le (hs : 0 < s) (a b : ℝ) (h : q ≤ -(s / 2)) :
    cornerPoint s a b 1 q = (0, b * q, 0) ∧ cornerPoint s a b (-1) q = (a * q, 0, 0) := by
  have e : roundedDist s q = -q := by
    rw [roundedDist_eq_abs hs (by rw [abs_of_nonpos] <;> linarith), abs_of_nonpos (by linarith)]
  constructor <;> simp [cornerPoint, e] <;> ring

variable {a b e : ℝ}

/-- The rounded distance grows no faster than the distance. -/
lemma abs_deriv_roundedDist_le (hs : 0 < s) (q : ℝ) : |deriv (roundedDist s) q| ≤ 1 := by
  set c := (q / s) ^ 2
  set b := deriv smoothTransition (1 - 4 * c)
  have hb : b ∈ Icc (0 : ℝ) 2 :=
    ⟨smoothTransition.monotone.deriv_nonneg, deriv_smoothTransition_le_two _⟩
  have hbend : HasDerivAt Skein.bend (b * (-4) / 16) c :=
    ((smoothTransition.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).hasDerivAt.comp
      (h₂ := smoothTransition) c
      ((((hasDerivAt_id c).const_mul 4).const_sub 1).congr_deriv (by ring))).div_const 16
  have hg : HasDerivAt (fun x => x ^ 2 + 4 * s ^ 2 * Skein.bend ((x / s) ^ 2))
      (2 * q * (1 - b)) q :=
    (((hasDerivAt_id q).pow 2).add ((hbend.comp (h₂ := Skein.bend) q
      (((hasDerivAt_id q).div_const s).pow 2)).const_mul (4 * s ^ 2))).congr_deriv (by
        simp only [id, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
        field_simp [hs.ne']
        ring)
  have hd : HasDerivAt (roundedDist s) (2 * q * (1 - b) / (2 * roundedDist s q)) q :=
    hg.sqrt (roundedDist_arg_pos hs q).ne'
  rw [hd.deriv, abs_div, abs_of_pos (mul_pos two_pos (roundedDist_pos hs q)),
    div_le_one (mul_pos two_pos (roundedDist_pos hs q)), abs_mul, abs_mul, abs_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ two_pos.le
  exact (mul_le_of_le_one_right (abs_nonneg q)
    (abs_le.2 ⟨by linarith [hb.2], by linarith [hb.1]⟩)).trans (abs_le_roundedDist hs q)

/-- Along a corner each angle moves one way, and the two speeds add up to one. -/
lemma deriv_cornerPoint (hs : 0 < s) (a b e q : ℝ) :
    deriv (cornerPoint s a b e) q = (a * (1 + e * deriv (roundedDist s) q) / 2,
      b * (1 - e * deriv (roundedDist s) q) / 2, 0) := by
  have h := ((contDiff_roundedDist hs).differentiable (by simp) q).hasDerivAt
  exact ((((((hasDerivAt_id q).add (h.const_mul e))).const_mul a).div_const 2).prodMk
    (((((hasDerivAt_id q).sub (h.const_mul e))).const_mul b).div_const 2 |>.prodMk
      (hasDerivAt_const q (0 : ℝ)))).deriv

/-- A corner has moving angles. -/
lemma deriv_cornerPoint_ne_zero (hs : 0 < s) (ha : a * a = 1) (hb : b * b = 1) (q : ℝ) :
    (deriv (cornerPoint s a b e) q).1 ≠ 0 ∨ (deriv (cornerPoint s a b e) q).2.1 ≠ 0 := by
  have hd : HasDerivAt (cornerPoint s a b e) (deriv (cornerPoint s a b e) q) q :=
    ((contDiff_cornerPoint hs a b e).differentiable (by simp) q).hasDerivAt
  have h1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt q hd
  have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt q hd
  have h3 : HasDerivAt (fun x => a * (cornerPoint s a b e x).1 + b * (cornerPoint s a b e x).2.1)
      (a * (deriv (cornerPoint s a b e) q).1 + b * (deriv (cornerPoint s a b e) q).2.1) q :=
    (h1.const_mul a).add (h2.const_mul b)
  have h4 : (fun x => a * (cornerPoint s a b e x).1 + b * (cornerPoint s a b e x).2.1) = id :=
    funext fun x => by
      simp only [cornerPoint, id]
      linear_combination (x + e * roundedDist s x) / 2 * ha + (x - e * roundedDist s x) / 2 * hb
  rw [h4] at h3
  by_contra hc
  push Not at hc
  have := h3.unique (hasDerivAt_id q)
  rw [hc.1, hc.2] at this
  simp at this

/-- A corner is a branch of a smoothing hyperbola and lies in its box. -/
lemma cornerPoint_mem (hs : 0 < s) (ha : a * a = 1) (hb : b * b = 1) (he : e * e = 1)
    (h : |q| < s) :
    |(cornerPoint s a b e q).1| < s ∧ |(cornerPoint s a b e q).2.1| < s ∧
      a * (cornerPoint s a b e q).1 + b * (cornerPoint s a b e q).2.1 = q ∧
      (cornerPoint s a b e q).1 * (cornerPoint s a b e q).2.1 =
        -(a * b * (s ^ 2 * Skein.bend ((q / s) ^ 2))) := by
  have hD := roundedDist_sq hs q
  have hle : roundedDist s q < 2 * s - |q| := by
    rcases lt_or_ge |q| (s / 2) with h' | h'
    · linarith [roundedDist_le hs q]
    · rw [roundedDist_eq_abs hs h']; linarith
  have hab : ∀ {c : ℝ}, c * c = 1 → |c| = 1 := fun hc => by
    rcases mul_self_eq_one_iff.1 hc with rfl | rfl <;> simp
  have hmain : ∀ c : ℝ, |c| = 1 → |(q + c * roundedDist s q) / 2| < s := fun c hc => by
    have := abs_add_le q (c * roundedDist s q)
    rw [abs_mul, hc, one_mul, abs_of_pos (roundedDist_pos hs q)] at this
    rw [abs_div, abs_of_pos (two_pos (α := ℝ))]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [cornerPoint, mul_div_assoc, abs_mul, hab ha, one_mul]
    exact hmain e (hab he)
  · simp only [cornerPoint, mul_div_assoc, abs_mul, hab hb, one_mul]
    have := hmain (-e) (by rw [abs_neg, hab he])
    rwa [neg_mul, ← sub_eq_add_neg] at this
  · simp only [cornerPoint]
    linear_combination (q + e * roundedDist s q) / 2 * ha + (q - e * roundedDist s q) / 2 * hb
  · simp only [cornerPoint]
    linear_combination -(a * b) / 4 * roundedDist s q ^ 2 * he - a * b / 4 * hD

/-- Every point of a smoothing hyperbola in the box lies on one of its two corners. -/
lemma exists_cornerPoint_eq (hs : 0 < s) (ha : a * a = 1) (hb : b * b = 1) {u w : ℝ}
    (hu : |u| < s) (hw : |w| < s)
    (h : u * w = -(a * b * (s ^ 2 * Skein.bend (((a * u + b * w) / s) ^ 2)))) :
    |a * u + b * w| < s ∧ ((u, w, 0) = cornerPoint s a b 1 (a * u + b * w) ∨
      (u, w, 0) = cornerPoint s a b (-1) (a * u + b * w)) := by
  set q := a * u + b * w with hq
  have hD := roundedDist_sq hs q
  have hsq : (a * u - b * w) ^ 2 = roundedDist s q ^ 2 := by
    rw [hD, hq]
    linear_combination -4 * a * b * h +
      4 * s ^ 2 * Skein.bend ((q / s) ^ 2) * (a * a * hb + ha)
  refine ⟨?_, ?_⟩
  · by_contra hc
    push Not at hc
    have hzero : u * w = 0 := by
      rw [h, Skein.bend_eq_zero]
      · ring
      · rw [← sq_abs, abs_div, abs_of_pos hs, div_pow, le_div_iff₀ (by positivity)]
        nlinarith
    have hle : |q| ≤ |u| + |w| := by
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rcases mul_self_eq_one_iff.1 ha with rfl | rfl <;>
        rcases mul_self_eq_one_iff.1 hb with rfl | rfl <;> simp
    rcases mul_eq_zero.1 hzero with rfl | rfl <;> simp at hle <;> linarith
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with c | c
    · refine .inl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> simp only [cornerPoint] <;> rw [← c, hq]
      · linear_combination -u * ha
      · linear_combination -w * hb
    · refine .inr (Prod.ext ?_ (Prod.ext ?_ rfl)) <;>
        simp only [cornerPoint] <;> rw [show roundedDist s q = -(a * u - b * w) by linarith, hq]
      · linear_combination -u * ha
      · linear_combination -w * hb

/-- The two corners of a hyperbola are apart. -/
lemma cornerPoint_ne (hs : 0 < s) (ha : a * a = 1) (hb : b * b = 1) (p q : ℝ) :
    cornerPoint s a b 1 p ≠ cornerPoint s a b (-1) q := fun h => by
  have h1 := congrArg (fun v : ℝ × ℝ × ℝ => a * v.1) h
  have h2 := congrArg (fun v : ℝ × ℝ × ℝ => b * v.2.1) h
  simp only [cornerPoint] at h1 h2
  have e1 : (p + roundedDist s p) / 2 = (q - roundedDist s q) / 2 := by
    linear_combination h1 - ((p + roundedDist s p) / 2 - (q - roundedDist s q) / 2) * ha
  have e2 : (p - roundedDist s p) / 2 = (q + roundedDist s q) / 2 := by
    linear_combination h2 - ((p - roundedDist s p) / 2 - (q + roundedDist s q) / 2) * hb
  linarith [roundedDist_pos hs p, roundedDist_pos hs q]

end Canon.PretzelTwoThree

end
