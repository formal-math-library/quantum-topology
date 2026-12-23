/-
Model cocycles for the standard crossing and its two smoothings.
-/
import Canon.Lemmas.FundamentalGroup.PlaneSign
import Canon.Lemmas.Skein.LinkingSign.CrossShell

/-!
# Model cocycles for a crossing and its smoothings

In the cube of half-side `3` the cores of the standard crossing and of its two smoothings are
zero sets of maps to the plane: the two cores of the crossing are the zero sets of
`Skein.CrossShell.overFun` and `Skein.CrossShell.underFun`, and the cores of the smoothings those
of `Skein.CrossShell.zeroFun` and `Skein.CrossShell.inftyFun`.  The sign cocycle of the
punctured plane `VanKampen.planeSign`, composed with these maps, gives cocycles with values `±1`
on the paths which avoid the cores, with the value `-1` on the meridians of the four stubs
between the box of half-side `5/2` and the cube.  With the gauge theorem of the shell
`Skein.CrossShell.exists_eq_trivial_gauge`, these are the data which
`Skein.IsOrientedBall.exists_isCocycleOn_implant` implants in a coordinate ball.

## Main definitions

* `Skein.CrossShell.shellMeridian`: the meridians of the four stubs, as loops of `ℝ³`.
* `Skein.CrossShell.crossCocycle`, `Skein.CrossShell.zeroCocycle`,
  `Skein.CrossShell.inftyCocycle`: the model cocycles.

## Main results

* `Skein.CrossShell.cube_diff_crossBox_diff_crossArcs` and its two companions: between the box
  and the cube the three pictures are the shell without the axes.
* `Skein.CrossShell.isCocycleOn_crossCocycle` and its two companions: the models are cocycles
  on the paths which avoid the cores.
* `Skein.CrossShell.crossCocycle_shellMeridian` and its two companions: the models take the
  value `-1` on the meridians.
* `Skein.CrossShell.crossCocycle_eq_one`, `Skein.CrossShell.crossCocycle_eq_neg_one`,
  `Skein.CrossShell.zeroCocycle_eq_one`, `Skein.CrossShell.inftyCocycle_eq_one`: the values of
  the models on paths which pass on one side of the cores.
-/

open Set Topology unitInterval

noncomputable section

namespace Skein.CrossShell

open Skein.KauffmanSphere (E3 axis crossBox crossArcs zeroArcs inftyArcs)
open VanKampen

/-! ### The shell of half-side `5/2` -/

/-- The meridian of the stub of direction `axis d` in the shell around the box of half-side
`5/2`: the circle of radius `3/2` around the half-axis, in the plane at the distance `11/4` from
the origin, as a loop of `ℝ³`. -/
def shellMeridian (d : Fin 4) :
    Path (stubCircle (11 / 4) (3 / 2) d 0) (stubCircle (11 / 4) (3 / 2) d 0) where
  toFun t := stubCircle (11 / 4) (3 / 2) d t
  continuous_toFun := (continuous_stubCircle _ _ d).comp continuous_subtype_val
  source' := by simp
  target' := by simp [stubCircle]

/-- The points of the meridian of a stub. -/
@[simp]
theorem shellMeridian_apply (d : Fin 4) (t : I) :
    shellMeridian d t = stubCircle (11 / 4) (3 / 2) d t :=
  rfl

/-- The meridians of the stubs lie in the shell of half-side `5/2` without the axes. -/
theorem shellMeridian_mem (d : Fin 4) (t : I) :
    shellMeridian d t ∈ crossRegion (5 / 2) (5 / 2) 0 := by
  have h := stubCircle_mem (c := 5 / 2) (h := 5 / 2) (r := 0) le_rfl (by norm_num) (by norm_num)
    d t
  have e1 : ((5 : ℝ) / 2 + 3) / 2 = 11 / 4 := by norm_num
  have e2 : ((0 : ℝ) + 3) / 2 = 3 / 2 := by norm_num
  rw [e1, e2] at h
  exact h

/-- A point of the cube of half-side `3` off the box of half-side `5/2` lies beyond the box in
one of the three directions. -/
theorem mem_cube_diff_crossBox_iff {q : E3} :
    q ∈ {q : E3 | ∀ k, |q k| < 3} \ crossBox ↔
      (∀ k, |q k| < 3) ∧ (5 / 2 < |q 0| ∨ 5 / 2 < |q 1| ∨ 5 / 2 < |q 2|) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    refine h2 fun k => ?_
    fin_cases k
    · exact hcon.1
    · exact hcon.2.1
    · exact hcon.2.2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun hbox => ?_⟩
    rcases h2 with h2 | h2 | h2
    · exact absurd (hbox 0) (not_le.2 h2)
    · exact absurd (hbox 1) (not_le.2 h2)
    · exact absurd (hbox 2) (not_le.2 h2)

/-- A set which, between the box and the cube, is the pair of coordinate axes of the plane
`z = 0` has the shell without the axes as its complement there. -/
theorem cube_diff_crossBox_diff_eq {K : Set E3}
    (hK : ∀ q : E3, (5 / 2 < |q 0| ∨ 5 / 2 < |q 1| ∨ 5 / 2 < |q 2|) →
      (q ∈ K ↔ q 2 = 0 ∧ (q 0 = 0 ∨ q 1 = 0))) :
    ({q : E3 | ∀ k, |q k| < 3} \ crossBox) \ K = crossRegion (5 / 2) (5 / 2) 0 := by
  ext q
  rw [mem_sdiff, mem_cube_diff_crossBox_iff]
  simp only [crossRegion, mem_ofPred_eq, abs_nonpos_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun h4 => h3 ((hK q h2).2 h4)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun h4 => h3 ((hK q h2).1 h4)⟩


/-- Between the box and the cube the cores of the standard crossing are the coordinate axes of
the plane `z = 0`. -/
theorem mem_crossArcs_iff_of_off_box {q : E3}
    (hq : 5 / 2 < |q 0| ∨ 5 / 2 < |q 1| ∨ 5 / 2 < |q 2|) :
    q ∈ crossArcs ↔ q 2 = 0 ∧ (q 0 = 0 ∨ q 1 = 0) := by
  have hz : ∀ x : ℝ, 5 / 2 < |x| → hill x = 0 := fun x hx => hill_of_one_le (by linarith)
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h0 : 5 / 2 < |q 0| := by
        rcases hq with hq | hq | hq
        · exact hq
        · rw [h1, abs_zero] at hq
          linarith
        · rw [h2, abs_of_nonneg (hill_nonneg _)] at hq
          linarith [hill_le_one (q 0)]
      exact ⟨by rw [h2, hz _ h0], Or.inr h1⟩
    · have h0 : 5 / 2 < |q 1| := by
        rcases hq with hq | hq | hq
        · rw [h1, abs_zero] at hq
          linarith
        · exact hq
        · rw [h2, abs_neg, abs_of_nonneg (hill_nonneg _)] at hq
          linarith [hill_le_one (q 1)]
      exact ⟨by rw [h2, hz _ h0, neg_zero], Or.inl h1⟩
  · rintro ⟨h2, h1 | h1⟩
    · have h0 : 5 / 2 < |q 1| := by
        rcases hq with hq | hq | hq
        · rw [h1, abs_zero] at hq
          linarith
        · exact hq
        · rw [h2, abs_zero] at hq
          linarith
      exact Or.inr ⟨h1, by rw [h2, hz _ h0, neg_zero]⟩
    · have h0 : 5 / 2 < |q 0| := by
        rcases hq with hq | hq | hq
        · exact hq
        · rw [h1, abs_zero] at hq
          linarith
        · rw [h2, abs_zero] at hq
          linarith
      exact Or.inl ⟨h1, by rw [h2, hz _ h0]⟩

/-- Two numbers one of which is large, with `|v| = smoothAbs u` for their sum `u` and their
difference `v` in some order, have product zero. -/
theorem mul_eq_zero_of_abs_eq_smoothAbs {x y u v : ℝ} (hxy : 5 / 2 < |x| ∨ 5 / 2 < |y|)
    (hu : |u| = |x + y| ∧ |v| = |x - y| ∨ |u| = |x - y| ∧ |v| = |x + y|)
    (h : |v| = smoothAbs u) : x = 0 ∨ y = 0 := by
  have hu32 : 3 / 2 ≤ |u| := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : |v| < 5 / 2 := by
      rw [h]
      linarith [smoothAbs_le u]
    have h2 : |x + y| + |x - y| < 4 := by
      rcases hu with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2] <;> linarith
    have h3 : |x| < 2 := by
      have := abs_add_le (x + y) (x - y)
      rw [show x + y + (x - y) = 2 * x by ring, abs_mul, abs_two] at this
      linarith
    have h4 : |y| < 2 := by
      have := abs_sub (x + y) (x - y)
      rw [show x + y - (x - y) = 2 * y by ring, abs_mul, abs_two] at this
      linarith
    rcases hxy with hxy | hxy <;> linarith
  rw [smoothAbs_eq_abs_of_le hu32] at h
  have h5 : |x + y| = |x - y| := by
    rcases hu with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← e1, ← e2, h]
    · rw [← e1, ← e2, h]
  have h6 : (x + y) ^ 2 = (x - y) ^ 2 := by
    rw [← sq_abs (x + y), ← sq_abs (x - y), h5]
  have h7 : x * y = 0 := by nlinarith
  exact mul_eq_zero.1 h7

/-- Between the box and the cube the cores of the standard `0`-smoothing are the coordinate
axes of the plane `z = 0`. -/
theorem mem_zeroArcs_iff_of_off_box {q : E3}
    (hq : 5 / 2 < |q 0| ∨ 5 / 2 < |q 1| ∨ 5 / 2 < |q 2|) :
    q ∈ zeroArcs ↔ q 2 = 0 ∧ (q 0 = 0 ∨ q 1 = 0) := by
  constructor
  · rintro ⟨h2, h1⟩
    have hq' : 5 / 2 < |q 0| ∨ 5 / 2 < |q 1| := by
      rcases hq with hq | hq | hq
      · exact Or.inl hq
      · exact Or.inr hq
      · rw [h2, abs_zero] at hq
        linarith
    exact ⟨h2, mul_eq_zero_of_abs_eq_smoothAbs hq'
      (Or.inl ⟨rfl, by rw [abs_sub_comm]⟩) h1⟩
  · rintro ⟨h2, h1 | h1⟩
    · have h0 : 5 / 2 < |q 1| := by
        rcases hq with hq | hq | hq
        · rw [h1, abs_zero] at hq
          linarith
        · exact hq
        · rw [h2, abs_zero] at hq
          linarith
      refine ⟨h2, ?_⟩
      rw [h1, sub_zero, zero_add, smoothAbs_eq_abs_of_le (by linarith)]
    · have h0 : 5 / 2 < |q 0| := by
        rcases hq with hq | hq | hq
        · exact hq
        · rw [h1, abs_zero] at hq
          linarith
        · rw [h2, abs_zero] at hq
          linarith
      refine ⟨h2, ?_⟩
      rw [h1, zero_sub, add_zero, abs_neg, smoothAbs_eq_abs_of_le (by linarith)]

/-- Between the box and the cube the cores of the standard `∞`-smoothing are the coordinate
axes of the plane `z = 0`. -/
theorem mem_inftyArcs_iff_of_off_box {q : E3}
    (hq : 5 / 2 < |q 0| ∨ 5 / 2 < |q 1| ∨ 5 / 2 < |q 2|) :
    q ∈ inftyArcs ↔ q 2 = 0 ∧ (q 0 = 0 ∨ q 1 = 0) := by
  constructor
  · rintro ⟨h2, h1⟩
    have hq' : 5 / 2 < |q 0| ∨ 5 / 2 < |q 1| := by
      rcases hq with hq | hq | hq
      · exact Or.inl hq
      · exact Or.inr hq
      · rw [h2, abs_zero] at hq
        linarith
    exact ⟨h2, mul_eq_zero_of_abs_eq_smoothAbs hq'
      (Or.inr ⟨by rw [abs_sub_comm], rfl⟩) h1⟩
  · rintro ⟨h2, h1 | h1⟩
    · have h0 : 5 / 2 < |q 1| := by
        rcases hq with hq | hq | hq
        · rw [h1, abs_zero] at hq
          linarith
        · exact hq
        · rw [h2, abs_zero] at hq
          linarith
      refine ⟨h2, ?_⟩
      rw [h1, sub_zero, zero_add, smoothAbs_eq_abs_of_le (by linarith)]
    · have h0 : 5 / 2 < |q 0| := by
        rcases hq with hq | hq | hq
        · exact hq
        · rw [h1, abs_zero] at hq
          linarith
        · rw [h2, abs_zero] at hq
          linarith
      refine ⟨h2, ?_⟩
      rw [h1, zero_sub, add_zero, smoothAbs_neg, smoothAbs_eq_abs_of_le (by linarith)]

/-- The shell without the cores of the standard crossing. -/
theorem cube_diff_crossBox_diff_crossArcs :
    ({q : E3 | ∀ k, |q k| < 3} \ crossBox) \ crossArcs = crossRegion (5 / 2) (5 / 2) 0 :=
  cube_diff_crossBox_diff_eq fun _ hq => mem_crossArcs_iff_of_off_box hq

/-- The shell without the cores of the standard `0`-smoothing. -/
theorem cube_diff_crossBox_diff_zeroArcs :
    ({q : E3 | ∀ k, |q k| < 3} \ crossBox) \ zeroArcs = crossRegion (5 / 2) (5 / 2) 0 :=
  cube_diff_crossBox_diff_eq fun _ hq => mem_zeroArcs_iff_of_off_box hq

/-- The shell without the cores of the standard `∞`-smoothing. -/
theorem cube_diff_crossBox_diff_inftyArcs :
    ({q : E3 | ∀ k, |q k| < 3} \ crossBox) \ inftyArcs = crossRegion (5 / 2) (5 / 2) 0 :=
  cube_diff_crossBox_diff_eq fun _ hq => mem_inftyArcs_iff_of_off_box hq

/-! ### The model functions -/

/-- A function to the plane which vanishes exactly on the core of the upper band of the standard
crossing: `(x, y, z) ↦ -y + i (z - hill x)`. -/
def overFun (q : E3) : ℂ := ((-q 1 : ℝ) : ℂ) + ((q 2 - hill (q 0) : ℝ) : ℂ) * Complex.I

/-- A function to the plane which vanishes exactly on the core of the lower band of the standard
crossing: `(x, y, z) ↦ x + i (z + hill y)`. -/
def underFun (q : E3) : ℂ := ((q 0 : ℝ) : ℂ) + ((q 2 + hill (q 1) : ℝ) : ℂ) * Complex.I

/-- A function to the plane which vanishes exactly on the cores of the standard `0`-smoothing:
`(x, y, z) ↦ smoothAbs (x + y) - |y - x| + i z`. -/
def zeroFun (q : E3) : ℂ :=
  ((smoothAbs (q 0 + q 1) - |q 1 - q 0| : ℝ) : ℂ) + ((q 2 : ℝ) : ℂ) * Complex.I

/-- A function to the plane which vanishes exactly on the cores of the standard `∞`-smoothing:
`(x, y, z) ↦ smoothAbs (y - x) - |x + y| + i z`. -/
def inftyFun (q : E3) : ℂ :=
  ((smoothAbs (q 1 - q 0) - |q 0 + q 1| : ℝ) : ℂ) + ((q 2 : ℝ) : ℂ) * Complex.I

/-- The real part of the model function of the upper core. -/
@[simp]
theorem overFun_re (q : E3) : (overFun q).re = -q 1 := by simp [overFun]

/-- The imaginary part of the model function of the upper core. -/
@[simp]
theorem overFun_im (q : E3) : (overFun q).im = q 2 - hill (q 0) := by simp [overFun]

/-- The real part of the model function of the lower core. -/
@[simp]
theorem underFun_re (q : E3) : (underFun q).re = q 0 := by simp [underFun]

/-- The imaginary part of the model function of the lower core. -/
@[simp]
theorem underFun_im (q : E3) : (underFun q).im = q 2 + hill (q 1) := by simp [underFun]

/-- The real part of the model function of the `0`-smoothing. -/
@[simp]
theorem zeroFun_re (q : E3) : (zeroFun q).re = smoothAbs (q 0 + q 1) - |q 1 - q 0| := by
  simp [zeroFun]

/-- The imaginary part of the model function of the `0`-smoothing. -/
@[simp]
theorem zeroFun_im (q : E3) : (zeroFun q).im = q 2 := by simp [zeroFun]

/-- The real part of the model function of the `∞`-smoothing. -/
@[simp]
theorem inftyFun_re (q : E3) : (inftyFun q).re = smoothAbs (q 1 - q 0) - |q 0 + q 1| := by
  simp [inftyFun]

/-- The imaginary part of the model function of the `∞`-smoothing. -/
@[simp]
theorem inftyFun_im (q : E3) : (inftyFun q).im = q 2 := by simp [inftyFun]

/-- The model function of the upper core is continuous. -/
theorem continuous_overFun : Continuous overFun := by
  have h := contDiff_hill.continuous
  unfold overFun
  fun_prop

/-- The model function of the lower core is continuous. -/
theorem continuous_underFun : Continuous underFun := by
  have h := contDiff_hill.continuous
  unfold underFun
  fun_prop

/-- The model function of the `0`-smoothing is continuous. -/
theorem continuous_zeroFun : Continuous zeroFun := by
  have h := contDiff_smoothAbs.continuous
  unfold zeroFun
  fun_prop

/-- The model function of the `∞`-smoothing is continuous. -/
theorem continuous_inftyFun : Continuous inftyFun := by
  have h := contDiff_smoothAbs.continuous
  unfold inftyFun
  fun_prop

/-- The cores of the standard crossing are the zeros of the two model functions. -/
theorem mem_crossArcs_iff {q : E3} : q ∈ crossArcs ↔ overFun q = 0 ∨ underFun q = 0 := by
  simp only [crossArcs, mem_union, mem_ofPred_eq, Complex.ext_iff, overFun_re, overFun_im,
    underFun_re, underFun_im, Complex.zero_re, Complex.zero_im, neg_eq_zero, sub_eq_zero,
    add_eq_zero_iff_eq_neg]

/-- The cores of the standard `0`-smoothing are the zeros of the model function. -/
theorem mem_zeroArcs_iff {q : E3} : q ∈ zeroArcs ↔ zeroFun q = 0 := by
  simp only [zeroArcs, mem_ofPred_eq, Complex.ext_iff, zeroFun_re, zeroFun_im, Complex.zero_re,
    Complex.zero_im, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2.symm, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1.symm⟩

/-- The cores of the standard `∞`-smoothing are the zeros of the model function. -/
theorem mem_inftyArcs_iff {q : E3} : q ∈ inftyArcs ↔ inftyFun q = 0 := by
  simp only [inftyArcs, mem_ofPred_eq, Complex.ext_iff, inftyFun_re, inftyFun_im,
    Complex.zero_re, Complex.zero_im, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2.symm, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1.symm⟩

/-! ### The model cocycles -/

/-- The model cocycle of the standard crossing: the product of the sign cocycles of the
punctured plane along the two model functions. -/
def crossCocycle (a b : E3) (p : Path a b) : ℤˣ :=
  planeSign _ _ (p.map continuous_overFun) * planeSign _ _ (p.map continuous_underFun)

/-- The model cocycle of the standard `0`-smoothing. -/
def zeroCocycle (a b : E3) (p : Path a b) : ℤˣ := planeSign _ _ (p.map continuous_zeroFun)

/-- The model cocycle of the standard `∞`-smoothing. -/
def inftyCocycle (a b : E3) (p : Path a b) : ℤˣ := planeSign _ _ (p.map continuous_inftyFun)

/-- The model cocycle of the standard crossing is a cocycle on the paths which avoid the
cores. -/
theorem isCocycleOn_crossCocycle : IsCocycleOn crossArcsᶜ crossCocycle := by
  have h1 : IsCocycleOn crossArcsᶜ fun _ _ p => planeSign _ _ (p.map continuous_overFun) :=
    (isCocycleOn_planeSign.comap continuous_overFun).mono fun q hq h0 =>
      hq (mem_crossArcs_iff.2 (Or.inl h0))
  have h2 : IsCocycleOn crossArcsᶜ fun _ _ p => planeSign _ _ (p.map continuous_underFun) :=
    (isCocycleOn_planeSign.comap continuous_underFun).mono fun q hq h0 =>
      hq (mem_crossArcs_iff.2 (Or.inr h0))
  exact h1.mul h2

/-- The model cocycle of the standard `0`-smoothing is a cocycle on the paths which avoid the
cores. -/
theorem isCocycleOn_zeroCocycle : IsCocycleOn zeroArcsᶜ zeroCocycle :=
  (isCocycleOn_planeSign.comap continuous_zeroFun).mono fun _ hq h0 =>
    hq (mem_zeroArcs_iff.2 h0)

/-- The model cocycle of the standard `∞`-smoothing is a cocycle on the paths which avoid the
cores. -/
theorem isCocycleOn_inftyCocycle : IsCocycleOn inftyArcsᶜ inftyCocycle :=
  (isCocycleOn_planeSign.comap continuous_inftyFun).mono fun _ hq h0 =>
    hq (mem_inftyArcs_iff.2 h0)

/-! ### The values of the model cocycles on paths -/

/-- The model cocycle of the standard crossing is trivial on a path which passes neither below
the upper core nor below the lower core. -/
theorem crossCocycle_eq_one {a b : E3} (p : Path a b)
    (hover : ∀ t, ¬(p t 1 = 0 ∧ p t 2 ≤ hill (p t 0)))
    (hunder : ∀ t, ¬(p t 0 = 0 ∧ p t 2 ≤ -hill (p t 1))) : crossCocycle _ _ p = 1 := by
  have h1 : planeSign _ _ (p.map continuous_overFun) = 1 :=
    planeSign_eq_one _ fun t ht => hover t <| by
      change (overFun (p t)).re = 0 ∧ (overFun (p t)).im ≤ 0 at ht
      rw [overFun_re, overFun_im] at ht
      exact ⟨neg_eq_zero.1 ht.1, by linarith [ht.2]⟩
  have h2 : planeSign _ _ (p.map continuous_underFun) = 1 :=
    planeSign_eq_one _ fun t ht => hunder t <| by
      change (underFun (p t)).re = 0 ∧ (underFun (p t)).im ≤ 0 at ht
      rw [underFun_re, underFun_im] at ht
      exact ⟨ht.1, by linarith [ht.2]⟩
  rw [crossCocycle, h1, h2, mul_one]

/-- The model cocycle of the standard crossing takes the value `-1` on a path which passes
neither above the upper core nor below the lower core and whose ends lie on opposite sides of
the vertical plane through the upper core. -/
theorem crossCocycle_eq_neg_one {a b : E3} (p : Path a b)
    (hover : ∀ t, ¬(p t 1 = 0 ∧ hill (p t 0) ≤ p t 2))
    (hunder : ∀ t, ¬(p t 0 = 0 ∧ p t 2 ≤ -hill (p t 1))) (hab : a 1 * b 1 < 0) :
    crossCocycle _ _ p = -1 := by
  have h1 : planeSign _ _ (p.map continuous_overFun) =
      sideSign (overFun a) * sideSign (overFun b) :=
    planeSign_eq_sideSign _ fun t ht => hover t <| by
      change (overFun (p t)).re = 0 ∧ 0 ≤ (overFun (p t)).im at ht
      rw [overFun_re, overFun_im] at ht
      exact ⟨neg_eq_zero.1 ht.1, by linarith [ht.2]⟩
  have h2 : planeSign _ _ (p.map continuous_underFun) = 1 :=
    planeSign_eq_one _ fun t ht => hunder t <| by
      change (underFun (p t)).re = 0 ∧ (underFun (p t)).im ≤ 0 at ht
      rw [underFun_re, underFun_im] at ht
      exact ⟨ht.1, by linarith [ht.2]⟩
  rw [crossCocycle, h1, h2, mul_one]
  refine sideSign_mul_sideSign_of_neg ?_
  rw [overFun_re, overFun_re]
  linarith

/-- The model cocycle of the standard `0`-smoothing is trivial on a path which does not pass
below the cores. -/
theorem zeroCocycle_eq_one {a b : E3} (p : Path a b)
    (h : ∀ t, ¬(|p t 1 - p t 0| = smoothAbs (p t 0 + p t 1) ∧ p t 2 ≤ 0)) :
    zeroCocycle _ _ p = 1 :=
  planeSign_eq_one _ fun t ht => h t <| by
    change (zeroFun (p t)).re = 0 ∧ (zeroFun (p t)).im ≤ 0 at ht
    rw [zeroFun_re, zeroFun_im] at ht
    exact ⟨(sub_eq_zero.1 ht.1).symm, ht.2⟩

/-- The model cocycle of the standard `∞`-smoothing is trivial on a path which does not pass
below the cores. -/
theorem inftyCocycle_eq_one {a b : E3} (p : Path a b)
    (h : ∀ t, ¬(|p t 0 + p t 1| = smoothAbs (p t 1 - p t 0) ∧ p t 2 ≤ 0)) :
    inftyCocycle _ _ p = 1 :=
  planeSign_eq_one _ fun t ht => h t <| by
    change (inftyFun (p t)).re = 0 ∧ (inftyFun (p t)).im ≤ 0 at ht
    rw [inftyFun_re, inftyFun_im] at ht
    exact ⟨(sub_eq_zero.1 ht.1).symm, ht.2⟩

/-- The model cocycle of the standard `0`-smoothing is trivial on a path off the cores, at
nonnegative heights. -/
theorem zeroCocycle_eq_one_of_nonneg {a b : E3} (p : Path a b) (hp : ∀ t, p t ∉ zeroArcs)
    (hz : ∀ t, 0 ≤ p t 2) : zeroCocycle _ _ p = 1 :=
  zeroCocycle_eq_one p fun t ht => hp t ⟨le_antisymm ht.2 (hz t), ht.1⟩

/-- The model cocycle of the standard `∞`-smoothing is trivial on a path off the cores, at
nonnegative heights. -/
theorem inftyCocycle_eq_one_of_nonneg {a b : E3} (p : Path a b) (hp : ∀ t, p t ∉ inftyArcs)
    (hz : ∀ t, 0 ≤ p t 2) : inftyCocycle _ _ p = 1 :=
  inftyCocycle_eq_one p fun t ht => hp t ⟨le_antisymm ht.2 (hz t), ht.1⟩

/-- The model cocycle of the standard crossing is trivial on a path, at nonnegative heights, of
the shell without the axes. -/
theorem crossCocycle_eq_one_of_nonneg {a b : E3} (p : Path a b)
    (hp : ∀ t, p t ∈ crossRegion (5 / 2) (5 / 2) 0) (hz : ∀ t, 0 ≤ p t 2) :
    crossCocycle _ _ p = 1 := by
  have hmem : ∀ t, p t ∉ crossArcs ∧
      (5 / 2 < |p t 0| ∨ 5 / 2 < |p t 1| ∨ 5 / 2 < |p t 2|) := by
    intro t
    have h := hp t
    rw [← cube_diff_crossBox_diff_crossArcs] at h
    exact ⟨h.2, (mem_cube_diff_crossBox_iff.1 h.1).2⟩
  refine crossCocycle_eq_one p (fun t ht => ?_) fun t ht => ?_
  · obtain ⟨hK, hbox⟩ := hmem t
    have hh : hill (p t 0) = 0 := by
      rcases hbox with h0 | h0 | h0
      · exact hill_of_one_le (by linarith)
      · rw [ht.1, abs_zero] at h0
        linarith
      · rw [abs_of_nonneg (hz t)] at h0
        linarith [ht.2, hill_le_one (p t 0)]
    exact hK (Or.inl ⟨ht.1, by linarith [ht.2, hz t]⟩)
  · exact (hmem t).1 (Or.inr ⟨ht.1, by linarith [ht.2, hz t, hill_nonneg (p t 1)]⟩)

/-! ### The values of the model cocycles on the meridians -/

/-- The sign cocycle along a function whose imaginary part is the height along the meridian of a
stub, which does not vanish there and whose real parts at the two points of the meridian in the
plane have opposite signs, takes the value `-1` on the meridian. -/
theorem planeSign_shellMeridian {f : E3 → ℂ} (hf : Continuous f) (d : Fin 4)
    (hne : ∀ t, f (shellMeridian d t) ≠ 0)
    (him : ∀ t, (f (shellMeridian d t)).im = shellMeridian d t 2)
    (hre : (f (stubCircle (11 / 4) (3 / 2) d 0)).re *
      (f (stubCircle (11 / 4) (3 / 2) d (1 / 2))).re < 0) :
    planeSign _ _ ((shellMeridian d).map hf) = -1 :=
  planeSign_map_loop_eq_neg_one hf (shellMeridian d) half hne
    (fun t ht => by
      rw [him]
      exact stubCircle_two_nonneg (by norm_num) _ d t.2.1 ht)
    (fun t ht => by
      rw [him]
      exact stubCircle_two_nonpos (by norm_num) _ d ht t.2.2)
    hre

/-- The meridians of the stubs avoid the cores of the standard crossing. -/
theorem shellMeridian_notMem_crossArcs (d : Fin 4) (t : I) : shellMeridian d t ∉ crossArcs := by
  have h := shellMeridian_mem d t
  rw [← cube_diff_crossBox_diff_crossArcs] at h
  exact h.2

/-- The meridians of the stubs avoid the cores of the standard `0`-smoothing. -/
theorem shellMeridian_notMem_zeroArcs (d : Fin 4) (t : I) : shellMeridian d t ∉ zeroArcs := by
  have h := shellMeridian_mem d t
  rw [← cube_diff_crossBox_diff_zeroArcs] at h
  exact h.2

/-- The meridians of the stubs avoid the cores of the standard `∞`-smoothing. -/
theorem shellMeridian_notMem_inftyArcs (d : Fin 4) (t : I) : shellMeridian d t ∉ inftyArcs := by
  have h := shellMeridian_mem d t
  rw [← cube_diff_crossBox_diff_inftyArcs] at h
  exact h.2

/-- The first coordinate of a point of a circle around a half-axis. -/
theorem stubCircle_apply_zero (m ρ : ℝ) (d : Fin 4) (t : ℝ) :
    stubCircle m ρ d t 0 = m * (axis d).1 - ρ * Real.cos (2 * Real.pi * t) * (axis d).2 :=
  rfl

/-- The second coordinate of a point of a circle around a half-axis. -/
theorem stubCircle_apply_one (m ρ : ℝ) (d : Fin 4) (t : ℝ) :
    stubCircle m ρ d t 1 = m * (axis d).2 + ρ * Real.cos (2 * Real.pi * t) * (axis d).1 :=
  rfl

/-- The height of a point of a circle around a half-axis. -/
theorem stubCircle_apply_two (m ρ : ℝ) (d : Fin 4) (t : ℝ) :
    stubCircle m ρ d t 2 = ρ * Real.sin (2 * Real.pi * t) :=
  rfl

/-- The hill vanishes at the distance `11/4`. -/
theorem hill_eleven_quarters : hill (11 / 4) = 0 :=
  hill_of_one_le (by rw [abs_of_pos] <;> norm_num)

/-- The hill vanishes at the distance `11/4` on the negative side. -/
theorem hill_neg_eleven_quarters : hill (-(11 / 4)) = 0 := by
  rw [hill_neg, hill_eleven_quarters]

/-- **The model of the crossing on the meridians.**  The model cocycle of the standard crossing
takes the value `-1` on the meridians of the four stubs. -/
theorem crossCocycle_shellMeridian (d : Fin 4) : crossCocycle _ _ (shellMeridian d) = -1 := by
  have hK := shellMeridian_notMem_crossArcs d
  have hover : ∀ t, overFun (shellMeridian d t) ≠ 0 := fun t h0 =>
    hK t (mem_crossArcs_iff.2 (Or.inl h0))
  have hunder : ∀ t, underFun (shellMeridian d t) ≠ 0 := fun t h0 =>
    hK t (mem_crossArcs_iff.2 (Or.inr h0))
  have hone : ∀ {f : E3 → ℂ} (hf : Continuous f),
      (∀ t, (f (shellMeridian d t)).re ≠ 0) →
      planeSign _ _ ((shellMeridian d).map hf) = 1 := fun hf h =>
    planeSign_eq_one _ fun t ht => h t ht.1
  unfold crossCocycle
  fin_cases d
  · rw [planeSign_shellMeridian continuous_overFun _ hover, hone continuous_underFun, mul_one]
    · intro t
      simp [stubCircle_apply_zero, axis]
    · intro t
      simp [stubCircle_apply_zero, stubCircle_apply_two, axis, hill_eleven_quarters]
    · rw [stubCircle_zero, stubCircle_half]
      simp [axis]
  · rw [hone continuous_overFun, planeSign_shellMeridian continuous_underFun _ hunder, one_mul]
    · intro t
      simp [stubCircle_apply_one, stubCircle_apply_two, axis, hill_eleven_quarters]
    · rw [stubCircle_zero, stubCircle_half]
      simp [axis]
    · intro t
      simp [stubCircle_apply_one, axis]
  · rw [planeSign_shellMeridian continuous_overFun _ hover, hone continuous_underFun, mul_one]
    · intro t
      simp [stubCircle_apply_zero, axis]
    · intro t
      simp [stubCircle_apply_zero, stubCircle_apply_two, axis, hill_neg_eleven_quarters]
    · rw [stubCircle_zero, stubCircle_half]
      simp [axis]
  · rw [hone continuous_overFun, planeSign_shellMeridian continuous_underFun _ hunder, one_mul]
    · intro t
      simp [stubCircle_apply_one, stubCircle_apply_two, axis, hill_neg_eleven_quarters]
    · rw [stubCircle_zero, stubCircle_half]
      simp [axis]
    · intro t
      simp [stubCircle_apply_one, axis]

/-- The rounded absolute value of a number of absolute value `17/4` exceeds `5/4`. -/
theorem smoothAbs_sub_pos {u v : ℝ} (hu : |u| = 17 / 4) (hv : |v| = 5 / 4) :
    0 < smoothAbs u - |v| := by
  rw [smoothAbs_eq_abs_of_le (by rw [hu]; norm_num), hu, hv]
  norm_num

/-- The rounded absolute value of a number of absolute value `5/4` is less than `17/4`. -/
theorem smoothAbs_sub_neg {u v : ℝ} (hu : |u| = 5 / 4) (hv : |v| = 17 / 4) :
    smoothAbs u - |v| < 0 := by
  have h := smoothAbs_le u
  rw [hu] at h
  rw [hv]
  linarith

/-- The real parts of the model function of the `0`-smoothing at the two points of the meridian
of a stub in the plane have opposite signs. -/
theorem zeroFun_re_mul_neg (d : Fin 4) : (zeroFun (stubCircle (11 / 4) (3 / 2) d 0)).re *
    (zeroFun (stubCircle (11 / 4) (3 / 2) d (1 / 2))).re < 0 := by
  rw [stubCircle_zero, stubCircle_half, zeroFun_re, zeroFun_re]
  fin_cases d
  · simp [axis]
    exact mul_neg_of_pos_of_neg
      (smoothAbs_sub_pos (by rw [abs_eq (by norm_num)]; norm_num)
        (by rw [abs_eq (by norm_num)]; norm_num))
      (smoothAbs_sub_neg (by rw [abs_eq (by norm_num)]; norm_num)
        (by rw [abs_eq (by norm_num)]; norm_num))
  · simp [axis]
    exact mul_neg_of_neg_of_pos
      (smoothAbs_sub_neg (by rw [abs_eq (by norm_num)]; norm_num)
        (by rw [abs_eq (by norm_num)]; norm_num))
      (smoothAbs_sub_pos (by rw [abs_eq (by norm_num)]; norm_num)
        (by rw [abs_eq (by norm_num)]; norm_num))
  · simp [axis]
    exact mul_neg_of_pos_of_neg
      (smoothAbs_sub_pos (by rw [abs_eq (by norm_num)]; norm_num)
        (by rw [abs_eq (by norm_num)]; norm_num))
      (smoothAbs_sub_neg (by rw [abs_eq (by norm_num)]; norm_num)
        (by rw [abs_eq (by norm_num)]; norm_num))
  · simp [axis]
    exact mul_neg_of_neg_of_pos
      (smoothAbs_sub_neg (by rw [abs_eq (by norm_num)]; norm_num)
        (by rw [abs_eq (by norm_num)]; norm_num))
      (smoothAbs_sub_pos (by rw [abs_eq (by norm_num)]; norm_num)
        (by rw [abs_eq (by norm_num)]; norm_num))

/-- The real parts of the model function of the `∞`-smoothing at the two points of the meridian
of a stub in the plane have opposite signs. -/
theorem inftyFun_re_mul_neg (d : Fin 4) : (inftyFun (stubCircle (11 / 4) (3 / 2) d 0)).re *
    (inftyFun (stubCircle (11 / 4) (3 / 2) d (1 / 2))).re < 0 := by
  rw [stubCircle_zero, stubCircle_half, inftyFun_re, inftyFun_re]
  fin_cases d
  · simp [axis]
    exact mul_neg_of_neg_of_pos
      (smoothAbs_sub_neg (by rw [abs_eq (by norm_num)]; norm_num)
        (by rw [abs_eq (by norm_num)]; norm_num))
      (smoothAbs_sub_pos (by rw [abs_eq (by norm_num)]; norm_num)
        (by rw [abs_eq (by norm_num)]; norm_num))
  · simp [axis]
    exact mul_neg_of_pos_of_neg
      (smoothAbs_sub_pos (by rw [abs_eq (by norm_num)]; norm_num)
        (by rw [abs_eq (by norm_num)]; norm_num))
      (smoothAbs_sub_neg (by rw [abs_eq (by norm_num)]; norm_num)
        (by rw [abs_eq (by norm_num)]; norm_num))
  · simp [axis]
    exact mul_neg_of_neg_of_pos
      (smoothAbs_sub_neg (by rw [abs_eq (by norm_num)]; norm_num)
        (by rw [abs_eq (by norm_num)]; norm_num))
      (smoothAbs_sub_pos (by rw [abs_eq (by norm_num)]; norm_num)
        (by rw [abs_eq (by norm_num)]; norm_num))
  · simp [axis]
    exact mul_neg_of_pos_of_neg
      (smoothAbs_sub_pos (by rw [abs_eq (by norm_num)]; norm_num)
        (by rw [abs_eq (by norm_num)]; norm_num))
      (smoothAbs_sub_neg (by rw [abs_eq (by norm_num)]; norm_num)
        (by rw [abs_eq (by norm_num)]; norm_num))

/-- **The model of the `0`-smoothing on the meridians.**  The model cocycle of the standard
`0`-smoothing takes the value `-1` on the meridians of the four stubs. -/
theorem zeroCocycle_shellMeridian (d : Fin 4) : zeroCocycle _ _ (shellMeridian d) = -1 :=
  planeSign_shellMeridian continuous_zeroFun d
    (fun t h0 => shellMeridian_notMem_zeroArcs d t (mem_zeroArcs_iff.2 h0))
    (fun _ => zeroFun_im _) (zeroFun_re_mul_neg d)

/-- **The model of the `∞`-smoothing on the meridians.**  The model cocycle of the standard
`∞`-smoothing takes the value `-1` on the meridians of the four stubs. -/
theorem inftyCocycle_shellMeridian (d : Fin 4) : inftyCocycle _ _ (shellMeridian d) = -1 :=
  planeSign_shellMeridian continuous_inftyFun d
    (fun t h0 => shellMeridian_notMem_inftyArcs d t (mem_inftyArcs_iff.2 h0))
    (fun _ => inftyFun_im _) (inftyFun_re_mul_neg d)

end Skein.CrossShell
