/-
The limaçon of the kinked outer loop as a curve which winds twice about a point of its small
loop.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.CurlSqueeze
import Canon.Lemmas.Skein.TwicePuncturedDisc.RadialFamily
import Canon.Lemmas.Skein.VerticalTangle

/-!
# The kinked outer loop about a point of its small loop

In complex notation the limaçon `Skein.TwicePuncturedDisc.curlCurve` is
`z = z₀ - (3i / 2) ζ²` with `z₀ = -24i / 25` and `ζ = e^{iθ} + 4i / 5`, where `θ = 2πt`.  The
point `ζ` runs once around the circle of radius `1` about `4i / 5`, which contains the origin; in
the direction of half-angle `α` it is `ζ = m (cos α, sin α)` with the modulus
`m = 4 / 5 sin α + √(1 - 16 / 25 cos² α)`, the positive root of `m² - 8 / 5 m sin α = 9 / 25`.
Hence the limaçon is the curve `z₀ + 3 / 2 m² (sin 2α, -cos 2α)`, which winds twice about
`z₀ = (0, -24 / 25)`: its big loop is `sin α > 0`, its small loop `sin α < 0`, and the double
point lies straight below `z₀`.

## Main definitions and results

* `Skein.TwicePuncturedDisc.curlRoot`: the modulus `m` as a function of the half-angle.
* `Skein.TwicePuncturedDisc.curlCurve_eq_doubleAngle`: the limaçon in this form.
* `Skein.TwicePuncturedDisc.curl_one_lt`: the rays from `z₀` beyond the big loop miss the holes.
* `Skein.TwicePuncturedDisc.thread_verticalKnot_doubleAngle_curl`: threading a polynomial along
  the vertically framed knot over the limaçon run through with any increasing half-angle, at
  the heights `-cos α`, is threading it along the kinked loop
  `Skein.TwicePuncturedDisc.curlLoop`.
-/

open Real Set Polynomial TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### The modulus of the square root -/

/-- The distance from the origin to the point of half-angle `α` of the circle of radius `1` about
`(0, 4 / 5)`. -/
def curlRoot (α : ℝ) : ℝ := 4 / 5 * sin α + √(1 - 16 / 25 * cos α ^ 2)

/-- The quantity under the square root of `curlRoot` is at least `9 / 25`. -/
theorem curlRoot_radicand (α : ℝ) : 9 / 25 ≤ 1 - 16 / 25 * cos α ^ 2 := by
  nlinarith [cos_sq_le_one α]

/-- The modulus `m = curlRoot α` satisfies `m² - 8 / 5 m sin α = 9 / 25`. -/
theorem curlRoot_sq (α : ℝ) : curlRoot α ^ 2 - 8 / 5 * curlRoot α * sin α = 9 / 25 := by
  have h := Real.sq_sqrt (show 0 ≤ 1 - 16 / 25 * cos α ^ 2 by linarith [curlRoot_radicand α])
  have h1 := sin_sq_add_cos_sq α
  unfold curlRoot
  linear_combination h - (16 / 25 : ℝ) * h1

/-- The modulus is positive. -/
theorem curlRoot_pos (α : ℝ) : 0 < curlRoot α := by
  have h := Real.sq_sqrt (show 0 ≤ 1 - 16 / 25 * cos α ^ 2 by linarith [curlRoot_radicand α])
  have h0 := Real.sqrt_nonneg (1 - 16 / 25 * cos α ^ 2)
  have h1 := sin_sq_add_cos_sq α
  unfold curlRoot
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith

/-- The modulus is the only positive root of `m² - 8 / 5 m sin α = 9 / 25`. -/
theorem eq_curlRoot {m α : ℝ} (hm : 0 < m) (h : m ^ 2 - 8 / 5 * m * sin α = 9 / 25) :
    m = curlRoot α := by
  have h1 := curlRoot_sq α
  have h2 := curlRoot_pos α
  have h3 : 0 < curlRoot α - 8 / 5 * sin α := by
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith
  have e : (m - curlRoot α) * (m + (curlRoot α - 8 / 5 * sin α)) = 0 := by
    linear_combination h - h1
  rcases mul_eq_zero.1 e with e | e
  · linarith
  · linarith

/-- The modulus along a smooth half-angle is smooth. -/
theorem contDiff_curlRoot {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) :
    ContDiff ℝ ∞ fun t => curlRoot (α t) := by
  have hs : ContDiff ℝ ∞ fun t => sin (α t) := contDiff_sin.comp hα
  have hc : ContDiff ℝ ∞ fun t => cos (α t) := contDiff_cos.comp hα
  exact (contDiff_const.mul hs).add
    ((contDiff_const.sub (contDiff_const.mul (hc.pow 2))).sqrt fun t => by
      have := curlRoot_radicand (α t)
      exact ne_of_gt (by linarith))

/-- The modulus only depends on the half-angle modulo `2π`. -/
theorem curlRoot_add_two_pi (α : ℝ) : curlRoot (α + 2 * π) = curlRoot α := by
  simp only [curlRoot, sin_add_two_pi, cos_add_two_pi]

/-- **The small loop of the limaçon is inside its big loop.**  If `sin α > 0` and
`(cos α', sin α')` is opposite to `(cos α, sin α)`, the modulus at `α'` is smaller than the
modulus at `α`. -/
theorem curlRoot_lt_of_antipodal {α α' : ℝ} (hpos : 0 < sin α) (hs : sin α' = -sin α)
    (hc : cos α' = -cos α) : curlRoot α' < curlRoot α := by
  unfold curlRoot
  rw [hs, hc, neg_sq]
  linarith

/-- On the small loop, `sin α ≤ 0`, the modulus is at most `3 / 5`. -/
theorem curlRoot_le {α : ℝ} (hs : sin α ≤ 0) : curlRoot α ≤ 3 / 5 := by
  have h1 := curlRoot_sq α
  have h2 := curlRoot_pos α
  by_contra hcon
  rw [not_le] at hcon
  nlinarith

/-! ### The limaçon in double-angle form -/

/-- **The limaçon winds twice about `(0, -24 / 25)`.**  If the point `(cos θ, sin θ + 4 / 5)`,
with `θ = 2πt`, has the half-angle `α`, the point of parameter `t` of the limaçon is
`(0, -24 / 25) + 3 / 2 m² (sin 2α, -cos 2α)` with `m = curlRoot α`. -/
theorem curlCurve_eq_doubleAngle {t α : ℝ} (hc : cos (angle t) = curlRoot α * cos α)
    (hs : sin (angle t) = curlRoot α * sin α - 4 / 5) :
    curlCurve t = !₂[3 / 2 * curlRoot α ^ 2 * sin (2 * α),
      -(24 / 25) - 3 / 2 * curlRoot α ^ 2 * cos (2 * α)] := by
  have h1 := curlRoot_sq α
  have h2 := sin_sq_add_cos_sq α
  unfold curlCurve
  rw [hc, hs, sin_two_mul, cos_two_mul]
  refine euclidean_two_eq_iff.2 ⟨by ring, ?_⟩
  linear_combination (3 / 2 : ℝ) * h1 + 3 * curlRoot α ^ 2 * h2

/-- Every half-angle is the half-angle of a point `(cos θ, sin θ + 4 / 5)`, `θ = 2πt`. -/
theorem exists_angle_of_halfAngle (α : ℝ) :
    ∃ t : ℝ, cos (angle t) = curlRoot α * cos α ∧ sin (angle t) = curlRoot α * sin α - 4 / 5 := by
  have h1 := curlRoot_sq α
  have h2 := sin_sq_add_cos_sq α
  exact exists_cos_eq_sin_eq (a := curlRoot α * cos α) (b := curlRoot α * sin α - 4 / 5)
    (by linear_combination h1 + curlRoot α ^ 2 * h2)

/-- Every point `(cos θ, sin θ + 4 / 5)`, `θ = 2πt`, has a half-angle. -/
theorem exists_halfAngle_of_angle (t : ℝ) :
    ∃ α : ℝ, cos (angle t) = curlRoot α * cos α ∧ sin (angle t) = curlRoot α * sin α - 4 / 5 := by
  have h1 := sin_sq_add_cos_sq (angle t)
  have hE : 1 / 25 ≤ 41 / 25 + 8 / 5 * sin (angle t) := by linarith [neg_one_le_sin (angle t)]
  obtain ⟨m, hm, hmsq⟩ : ∃ m : ℝ, 0 < m ∧ m ^ 2 = 41 / 25 + 8 / 5 * sin (angle t) :=
    ⟨√(41 / 25 + 8 / 5 * sin (angle t)), Real.sqrt_pos.2 (by linarith),
      Real.sq_sqrt (by linarith)⟩
  obtain ⟨a, ha1, ha2⟩ := exists_cos_eq_sin_eq (a := cos (angle t) / m)
    (b := (sin (angle t) + 4 / 5) / m) (by
      field_simp
      linear_combination 25 * h1 - 25 * hmsq)
  have hc : cos (angle t) = m * cos (2 * π * a) := by
    rw [ha1]
    field_simp
  have hs : sin (angle t) + 4 / 5 = m * sin (2 * π * a) := by
    rw [ha2]
    field_simp
  have e : m = curlRoot (2 * π * a) := eq_curlRoot hm (by
    linear_combination hmsq + (8 / 5 : ℝ) * hs)
  exact ⟨2 * π * a, by rw [← e]; exact hc, by rw [← e]; linarith⟩

/-- The point of the limaçon of half-angle `α` is at distance less than `4` from the centre of
the disc. -/
theorem curl_sq_lt (α : ℝ) :
    (3 / 2 * curlRoot α ^ 2 * sin (2 * α)) ^ 2 +
      (-(24 / 25) - 3 / 2 * curlRoot α ^ 2 * cos (2 * α)) ^ 2 < 16 := by
  obtain ⟨t, hc, hs⟩ := exists_angle_of_halfAngle α
  have h := curlCurve_sq_add_sq t
  rw [curlCurve_eq_doubleAngle hc hs] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h]
  linarith [sin_le_one (angle t)]

/-- **Rays beyond the big loop of the limaçon.**  For `sin α ≥ 0`, the points of the ray from
`(0, -24 / 25)` in the direction `(sin 2α, -cos 2α)` at distance at least the radius
`3 / 2 m²` of the limaçon are at distance more than `1` from the centres of the two holes. -/
theorem curl_one_lt {α ρ : ℝ} (hα : 0 ≤ sin α) (hρ : 3 / 2 * curlRoot α ^ 2 ≤ ρ) :
    1 < (ρ * sin (2 * α) - 2) ^ 2 + (-(24 / 25) - ρ * cos (2 * α)) ^ 2 ∧
      1 < (ρ * sin (2 * α) + 2) ^ 2 + (-(24 / 25) - ρ * cos (2 * α)) ^ 2 := by
  obtain ⟨t, hc, hs⟩ := exists_angle_of_halfAngle α
  have hm := curlRoot_pos α
  have h2 := sin_sq_add_cos_sq (2 * α)
  have hc2 := abs_le.1 (abs_cos_le_one (2 * α))
  have hsq := curlCurve_sq_add_sq t
  have hy : curlCurve t 1 = -(3 / 2) + (12 / 5 + 3 * sin (angle t)) * sin (angle t) := by
    simp [curlCurve]
  rw [curlCurve_eq_doubleAngle hc hs] at hsq hy
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsq hy
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 3 / 2 * curlRoot α ^ 2 := ⟨_, rfl⟩
  rw [← hr] at hsq hy hρ
  have hr0 : 0 < r := by rw [hr]; positivity
  have hσ : -(4 / 5) ≤ sin (angle t) := by
    rw [hs]
    nlinarith
  rcases le_total (3 / 20) (sin (angle t)) with h3 | h3
  · -- far from the centre of the disc
    refine one_lt_of_nine_lt ?_
    have h9 : 909 / 100 ≤ (r * sin (2 * α)) ^ 2 + (-(24 / 25) - r * cos (2 * α)) ^ 2 := by
      rw [hsq]
      linarith
    have hr2 : 2 ≤ r := by
      by_contra hcon
      rw [not_le] at hcon
      have e0 : (r * sin (2 * α)) ^ 2 + (-(24 / 25) - r * cos (2 * α)) ^ 2 =
          r ^ 2 + 48 / 25 * (r * cos (2 * α)) + 576 / 625 := by
        linear_combination r ^ 2 * h2
      have e1 : r * cos (2 * α) ≤ r := by nlinarith [hc2.2]
      nlinarith
    have e : (ρ * sin (2 * α)) ^ 2 + (-(24 / 25) - ρ * cos (2 * α)) ^ 2 =
        (r * sin (2 * α)) ^ 2 + (-(24 / 25) - r * cos (2 * α)) ^ 2 +
          (ρ - r) * (ρ + r + 48 / 25 * cos (2 * α)) := by
      linear_combination (ρ ^ 2 - r ^ 2) * h2
    have h4 : 0 ≤ (ρ - r) * (ρ + r + 48 / 25 * cos (2 * α)) :=
      mul_nonneg (by linarith) (by linarith [hc2.1])
    linarith
  · -- below the holes
    refine one_lt_of_one_lt_sq _ ?_
    have h5 : -(24 / 25) - r * cos (2 * α) ≤ -(429 / 400) := by
      rw [hy]
      nlinarith
    have h6 : 0 < cos (2 * α) := by
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith
    have h7 : -(24 / 25) - ρ * cos (2 * α) ≤ -(429 / 400) := by nlinarith
    nlinarith

/-! ### Threading along the limaçon -/

/-- The height `-cos α` of the point of the limaçon of half-angle `α`, as a function of the
parameter `t` of the limaçon: `-cos θ / √(41 / 25 + 8 / 5 sin θ)` with `θ = 2πt`. -/
def curlHeight (t : ℝ) : ℝ := -cos (angle t) / √(41 / 25 + 8 / 5 * sin (angle t))

/-- The height `curlHeight` is `-cos α` at the point of half-angle `α`. -/
theorem curlHeight_eq {t α : ℝ} (hc : cos (angle t) = curlRoot α * cos α)
    (hs : sin (angle t) = curlRoot α * sin α - 4 / 5) : curlHeight t = -cos α := by
  have h1 := curlRoot_sq α
  have hm := curlRoot_pos α
  have e : 41 / 25 + 8 / 5 * sin (angle t) = curlRoot α ^ 2 := by
    rw [hs]
    linear_combination -h1
  unfold curlHeight
  rw [e, Real.sqrt_sq hm.le, hc]
  field_simp

/-- The height `curlHeight` is smooth. -/
theorem contDiff_curlHeight : ContDiff ℝ ∞ curlHeight := by
  have hs : ContDiff ℝ ∞ fun t => sin (angle t) := contDiff_sin.comp contDiff_angle
  have hc : ContDiff ℝ ∞ fun t => cos (angle t) := contDiff_cos.comp contDiff_angle
  exact hc.neg.div ((contDiff_const.add (contDiff_const.mul hs)).sqrt fun t => by
      have := neg_one_le_sin (angle t)
      exact ne_of_gt (by linarith))
    fun t => (Real.sqrt_pos.2 (by linarith [neg_one_le_sin (angle t)])).ne'

/-- The height `curlHeight` has period `1`. -/
theorem curlHeight_add_one (t : ℝ) : curlHeight (t + 1) = curlHeight t := by
  simp only [curlHeight, angle_add_one, cos_add_two_pi, sin_add_two_pi]

/-- The limaçon is a smooth curve. -/
theorem contDiff_curlCurve : ContDiff ℝ ∞ curlCurve := by
  have e : curlCurve = fun t => squeezeCurve (0, t) := funext fun t => (squeezeCurve_zero t).symm
  rw [e]
  exact contDiff_squeezeCurve.comp (contDiff_const.prodMk contDiff_id)

/-- The velocity of the limaçon. -/
theorem hasDerivAt_curlCurve (t : ℝ) : HasDerivAt curlCurve (squeezeVel (0, t)) t := by
  have e : curlCurve = fun t => squeezeCurve (0, t) := funext fun t => (squeezeCurve_zero t).symm
  rw [e]
  exact hasDerivAt_squeezeCurve 0 t

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- At the double point of the limaçon the heights `curlHeight` of the two branches are `1` and
`-1`. -/
theorem curlHeight_of_sin_eq {t : ℝ} (hs : sin (angle t) = -(4 / 5)) :
    curlHeight t = -(5 / 3 * cos (angle t)) := by
  have e : √(41 / 25 + 8 / 5 * sin (angle t)) = 3 / 5 := by
    rw [hs, show (41 / 25 + 8 / 5 * -(4 / 5) : ℝ) = (3 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  unfold curlHeight
  rw [e]
  ring

/-- **Threading along the limaçon at the heights `curlHeight`** is threading along the kinked
loop: at the double point the same branch is on top for the heights `curlHeight` and `-cos θ`. -/
theorem thread_verticalKnot_curlHeight (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand (fun t => toDisc (curlCurve t)) curlHeight (1 / 4)) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p) fun _ => curlLoop := by
  have hc : ContDiff ℝ ∞ fun t => -cos (angle t) := (contDiff_cos.comp contDiff_angle).neg
  refine thread_verticalBand_eq_of_heights A (c := curlCurve) (h₁ := fun t => -cos (angle t))
    (ρ₀ := 1 / 4) (ρ₁ := 1 / 4)
    contDiff_curlCurve curlCurve_add_one curlCurve_mem_interior hasDerivAt_curlCurve
    (fun t => squeezeVel_ne_zero ⟨le_rfl, zero_le_one⟩ t) contDiff_curlHeight
    hc curlHeight_add_one
    (fun t => by simp only [angle_add_one, cos_add_two_pi]) (by norm_num) (by norm_num)
    (fun t t' heq => ?_) p
  rcases curlCurve_eq_iff heq with hk | ⟨hs, hs', hc, habs⟩
  · exact Or.inl hk
  · right
    rw [curlHeight_of_sin_eq hs, curlHeight_of_sin_eq hs', hc]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 5) |>.1 habs with h | h
    · right
      rw [h]
      constructor <;> norm_num
    · left
      rw [h]
      constructor <;> norm_num

/-- **Threading along the limaçon run through with a half-angle.**  Let `α` be a smooth
increasing function which gains `2π` in a period.  Threading a polynomial along the vertically
framed knot over the curve `(0, -24 / 25) + 3 / 2 m² (sin 2α, -cos 2α)`, `m = curlRoot α`, at the
heights `-cos α`, is threading it along the kinked loop: the curve is the limaçon, run through
in another way. -/
theorem thread_verticalKnot_doubleAngle_curl {α α' : ℝ → ℝ} (hα : ContDiff ℝ ∞ α)
    (hαp : ∀ t, α (t + 1) = α t + 2 * π) (hαd : ∀ t, HasDerivAt α (α' t) t)
    (hαpos : ∀ t, 0 < α' t) (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand
          (fun t => toDisc !₂[0 + 3 / 2 * curlRoot (α t) ^ 2 * sin (2 * α t),
            -(24 / 25) - 3 / 2 * curlRoot (α t) ^ 2 * cos (2 * α t)])
          (fun t => -cos (α t)) (1 / 4)) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p) fun _ => curlLoop := by
  rw [← thread_verticalKnot_curlHeight A p]
  -- the two knots sweep out the same set
  have hpt : ∀ t s, cos (angle s) = curlRoot (α t) * cos (α t) →
      sin (angle s) = curlRoot (α t) * sin (α t) - 4 / 5 →
      toDisc (!₂[0 + 3 / 2 * curlRoot (α t) ^ 2 * sin (2 * α t),
        -(24 / 25) - 3 / 2 * curlRoot (α t) ^ 2 * cos (2 * α t)] : EuclideanSpace ℝ (Fin 2)) =
        toDisc (curlCurve s) := fun t s hc hs => by
    rw [curlCurve_eq_doubleAngle hc hs, zero_add]
  have hsurj : ∀ a : ℝ, ∃ t, α t = a := by
    intro a
    have hmono : StrictMono α := strictMono_of_deriv_pos fun t => by
      rw [(hαd t).deriv]
      exact hαpos t
    obtain ⟨n, hn⟩ := exists_int_gt ((a - α 0) / (2 * π))
    obtain ⟨m, hm⟩ := exists_int_lt ((a - α 0) / (2 * π))
    have hpi : 0 < 2 * π := by positivity
    have h1 : a < α (0 + n) := by
      rw [angle_add_int hαp 0 n]
      have := (div_lt_iff₀ hpi).1 hn
      linarith
    have h2 : α (0 + m) < a := by
      rw [angle_add_int hαp 0 m]
      have := (lt_div_iff₀ hpi).1 hm
      linarith
    have hmn : (0 : ℝ) + m ≤ 0 + n := (hmono.lt_iff_lt.1 (h2.trans h1)).le
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc hmn hα.continuous.continuousOn
      (show a ∈ Icc (α (0 + m)) (α (0 + n)) from ⟨h2.le, h1.le⟩)
    exact ⟨t, ht⟩
  have hset : bandSet (fun _ : Fin 1 => verticalBand
        (fun t => toDisc !₂[0 + 3 / 2 * curlRoot (α t) ^ 2 * sin (2 * α t),
          -(24 / 25) - 3 / 2 * curlRoot (α t) ^ 2 * cos (2 * α t)])
        (fun t => -cos (α t)) (1 / 4)) =
      bandSet (fun _ : Fin 1 => verticalBand (fun t => toDisc (curlCurve t))
        curlHeight (1 / 4)) := by
    rw [bandSet_verticalBand_fin_one, bandSet_verticalBand_fin_one]
    ext q
    constructor
    · rintro ⟨t, h1, h2⟩
      obtain ⟨s, hc, hs⟩ := exists_angle_of_halfAngle (α t)
      exact ⟨s, by rw [h1, hpt t s hc hs], by rw [curlHeight_eq hc hs]; exact h2⟩
    · rintro ⟨s, h1, h2⟩
      obtain ⟨a, hc, hs⟩ := exists_halfAngle_of_angle s
      obtain ⟨t, rfl⟩ := hsurj a
      exact ⟨t, by rw [h1, hpt t s hc hs], by rw [← curlHeight_eq hc hs]; exact h2⟩
  refine (thread_const_eq_of_bandSet_eq (thickenedOrientation orientation) A ?_ ?_ hset p).symm
  · have h := isBandFamily_verticalKnot_doubleAngle (ρ := fun t => 3 / 2 * curlRoot (α t) ^ 2)
      0 (-(24 / 25)) hα hαp hαd hαpos (contDiff_const.mul ((contDiff_curlRoot hα).pow 2))
      (fun t => by simp only [hαp t, curlRoot_add_two_pi])
      (fun t => by have := curlRoot_pos (α t); positivity)
      (fun t => by
        obtain ⟨s, hc, hs⟩ := exists_angle_of_halfAngle (α t)
        have := curlCurve_mem_interior s
        rwa [curlCurve_eq_doubleAngle hc hs, ← zero_add (3 / 2 * curlRoot (α t) ^ 2 *
          sin (2 * α t))] at this)
      (fun t t' hpos hs hc => by
        have h1 := curlRoot_lt_of_antipodal hpos hs hc
        have h2 := curlRoot_pos (α t')
        nlinarith)
    exact h
  · exact isBandFamily_verticalKnot_planeCurve curlCurve_mem_interior contDiff_curlCurve
      contDiff_curlHeight curlCurve_add_one curlHeight_add_one hasDerivAt_curlCurve
      (fun t => squeezeVel_ne_zero ⟨le_rfl, zero_le_one⟩ t) (fun t t' heq => by
        rcases curlCurve_eq_iff heq with hk | ⟨hs, hs', hc, habs⟩
        · exact Or.inl hk
        · right
          rw [curlHeight_of_sin_eq hs, curlHeight_of_sin_eq hs', hc]
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 3 / 5) |>.1 habs with h | h <;>
            rw [h] <;> norm_num)

end Skein.TwicePuncturedDisc
