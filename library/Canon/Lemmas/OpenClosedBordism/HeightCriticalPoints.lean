/-
Height functions on the planar models of the generators with one critical point.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Height functions on the half disc, the zipper and the merging strip

On the half disc `‖z‖ ≤ 1`, `-1/2 ≤ im z`, on the annulus which remains of it without the disc of
radius `1/6` and on the hexagon of the merging strip there are functions which have no critical
point and whose restriction to the free arcs has one local extremum away from the corners.

## Main results

* `OpenClosedBordism.Height.halfDiscHeight`, `zipperHeight`, `mergeHeight`: the functions.
* `OpenClosedBordism.Height.existsUnique_halfDisc`, `existsUnique_zipper`, `existsUnique_merge`:
  the one extremum on the free arcs.
* `OpenClosedBordism.Height.halfDisc_deriv_ne_zero`, `zipper_deriv_ne_zero`,
  `merge_deriv_ne_zero`: some directional derivative is non-zero at every point.
-/

open Set Filter Function
open scoped Topology ContDiff

noncomputable section

namespace OpenClosedBordism.Height

/-- A height which is `1` on the chord of the half disc and falls towards the top of the arc. -/
def halfDiscHeight (z : ℂ) : ℝ := 1 - (z.im + 1 / 2) / 3

/-- A height which is `0` on the inner circle of the zipper and `1` on its chord. -/
def zipperHeight (z : ℂ) : ℝ :=
  (z.re * z.re + z.im * z.im - 1 / 36) /
    (z.re * z.re + z.im * z.im - 1 / 36 + (z.im + 1 / 2))

/-- A height which is `0` on the two upper slanted sides of the hexagon and `1` on the bottom. -/
def mergeHeight (z : ℂ) : ℝ :=
  (1 + z.re - z.im) * (4 - z.re - z.im) / ((1 + z.re - z.im) * (4 - z.re - z.im) + z.im)

/-- The region of the half disc. -/
def halfDiscSet : Set ℂ := {z | ‖z‖ ≤ 1 ∧ -1 / 2 ≤ z.im}

/-- The region of the zipper. -/
def zipperSet : Set ℂ := {z | ‖z‖ ≤ 1 ∧ -1 / 2 ≤ z.im ∧ 1 / 6 ≤ ‖z‖}

/-- The region of the merging strip. -/
def mergeSet : Set ℂ :=
  {z | 0 ≤ z.im ∧ z.im ≤ 2 ∧ 1 ≤ z.re + z.im ∧ z.re + z.im ≤ 4 ∧
    z.im - z.re ≤ 1 ∧ z.re - z.im ≤ 2}

/-- The free arc of the half disc and of the zipper. -/
def arc : Set ℂ := {z | ‖z‖ = 1 ∧ -1 / 2 ≤ z.im}

/-- The three free sides of the merging strip. -/
def mergeSides : Set ℂ :=
  {z | (z.im = 2 ∧ 1 ≤ z.re ∧ z.re ≤ 2) ∨ (z.re + z.im = 1 ∧ 0 ≤ z.re ∧ z.re ≤ 1) ∨
    (z.re - z.im = 2 ∧ 0 ≤ z.im ∧ z.im ≤ 1)}

/-- A function with non-zero derivative along a curve inside a set has no local extremum on the
set at the point of the curve. -/
theorem not_isLocalExtrOn_of_hasDerivAt {T : Set ℂ} {F : ℂ → ℝ} {γ : ℝ → ℂ} {t d : ℝ}
    (hγ : ContinuousAt γ t) (hT : ∀ᶠ s in 𝓝 t, γ s ∈ T) (hd : HasDerivAt (F ∘ γ) d t)
    (hd0 : d ≠ 0) : ¬ IsLocalExtrOn F T (γ t) := fun h => by
  have hg : Tendsto γ (𝓝 t) (𝓝[T] (γ t)) := tendsto_nhdsWithin_iff.2 ⟨hγ, hT⟩
  exact hd0 (IsLocalExtr.hasDerivAt_eq_zero (IsExtrFilter.comp_tendsto h hg) hd)

/-- Points of the unit circle: the square of the real part. -/
theorem re_sq_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) : z.re * z.re + z.im * z.im = 1 := by
  have := Complex.sq_norm z
  rw [h, Complex.normSq_apply] at this
  linarith

/-- Off the top and the corners of the arc there is a curve in the arc along which the imaginary
part is the parameter. -/
theorem exists_arc_curve {z : ℂ} (hz : z ∈ arc) (h1 : z.im ≠ 1) (h2 : z.im ≠ -1 / 2) :
    ∃ γ : ℝ → ℂ, γ z.im = z ∧ ContinuousAt γ z.im ∧ (∀ᶠ s in 𝓝 z.im, γ s ∈ arc) ∧
      ∀ s, (γ s).im = s := by
  obtain ⟨hn, hlow⟩ := hz
  have hsq := re_sq_of_norm_eq_one hn
  have hy1 : z.im ≤ 1 := by nlinarith [sq_nonneg z.re]
  have hlt : z.im < 1 := lt_of_le_of_ne hy1 h1
  have hgt : -1 / 2 < z.im := lt_of_le_of_ne hlow (Ne.symm h2)
  have hpos : 0 < 1 - z.im * z.im := by nlinarith
  obtain ⟨σ, hσ, hre⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ z.re = σ * √(1 - z.im * z.im) := by
    have hs : √(1 - z.im * z.im) = |z.re| := by
      rw [← Real.sqrt_mul_self_eq_abs]
      congr 1
      linarith
    rcases le_total 0 z.re with h | h
    · exact ⟨1, one_mul 1, by rw [hs, abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [hs, abs_of_nonpos h]; ring⟩
  refine ⟨fun s => (σ * √(1 - s * s) : ℝ) + (s : ℝ) * Complex.I, ?_, ?_, ?_, fun s => by simp⟩
  · apply Complex.ext <;> simp [hre]
  · fun_prop
  · filter_upwards [Ioo_mem_nhds hgt hlt] with s hs
    have hp : 0 ≤ 1 - s * s := by nlinarith [hs.1, hs.2]
    refine ⟨?_, by simpa using hs.1.le⟩
    rw [← Real.sqrt_one, Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp
    nlinarith [Real.mul_self_sqrt hp]

/-- The heights of the half disc and of the zipper have, on their arc, one local extremum apart
from the corners. -/
theorem existsUnique_arc {F : ℂ → ℝ} {g : ℝ → ℝ} (hF : ∀ z : ℂ, ‖z‖ = 1 → F z = g z.im)
    (hmono : StrictAntiOn g (Icc (-1 / 2) 1)) (hne : g 1 ≠ 0) (hlow : g (-1 / 2) = 1)
    (hd : ∀ y ∈ Ioo (-1 / 2 : ℝ) 1, ∃ d, d ≠ 0 ∧ HasDerivAt g d y) :
    ∃! z, z ∈ arc ∧ F z ≠ 0 ∧ F z ≠ 1 ∧ IsLocalExtrOn F arc z := by
  have hI : ∀ z ∈ arc, z.im ∈ Icc (-1 / 2 : ℝ) 1 := fun z hz =>
    ⟨hz.2, by nlinarith [re_sq_of_norm_eq_one hz.1, sq_nonneg z.re]⟩
  have htop : Complex.I ∈ arc := ⟨Complex.norm_I, by simp; norm_num⟩
  refine ⟨Complex.I, ⟨htop, ?_, ?_, Or.inl ?_⟩, ?_⟩
  · rw [hF _ htop.1]
    simpa using hne
  · rw [hF _ htop.1, Complex.I_im]
    exact fun e => (hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
      (by norm_num : (-1 / 2 : ℝ) < 1)).ne (e.trans hlow.symm)
  · refine eventually_nhdsWithin_of_forall fun z hz => ?_
    rw [hF _ htop.1, hF _ hz.1, Complex.I_im]
    exact hmono.antitoneOn (hI z hz) ⟨by norm_num, le_rfl⟩ (hI z hz).2
  · rintro z ⟨hz, -, h1, hext⟩
    by_cases htop' : z.im = 1
    · have := re_sq_of_norm_eq_one hz.1
      have hre : z.re = 0 := mul_self_eq_zero.1 (by rw [htop'] at this; linarith)
      apply Complex.ext <;> simp [hre, htop']
    by_cases hbot : z.im = -1 / 2
    · exact absurd (by rw [hF z hz.1, hbot, hlow]) h1
    obtain ⟨γ, hγz, hc, hT, him⟩ := exists_arc_curve hz htop' hbot
    obtain ⟨d, hd0, hg⟩ := hd z.im
      ⟨lt_of_le_of_ne hz.2 (Ne.symm hbot), lt_of_le_of_ne (hI z hz).2 htop'⟩
    have hcomp : HasDerivAt (F ∘ γ) d z.im := hg.congr_of_eventuallyEq (by
      filter_upwards [hT] with s hs
      show F (γ s) = g s
      rw [hF _ hs.1, him])
    have := not_isLocalExtrOn_of_hasDerivAt hc hT hcomp hd0
    rw [hγz] at this
    exact absurd hext this

/-- On the free arc of the half disc the height has one extremum, the top. -/
theorem existsUnique_halfDisc :
    ∃! z, z ∈ arc ∧ halfDiscHeight z ≠ 0 ∧ halfDiscHeight z ≠ 1 ∧
      IsLocalExtrOn halfDiscHeight arc z := by
  refine existsUnique_arc (g := fun y => 1 - (y + 1 / 2) / 3) (fun z _ => rfl) ?_ (by norm_num)
    (by norm_num) fun y _ => ⟨-(1 / 3), by norm_num, ?_⟩
  · exact fun a _ b _ hab => by
      show 1 - (b + 1 / 2) / 3 < 1 - (a + 1 / 2) / 3
      linarith
  · exact (((hasDerivAt_id y).add_const (1 / 2)).div_const 3).const_sub 1

/-- On the free arc of the zipper the height has one extremum, the top. -/
theorem existsUnique_zipper :
    ∃! z, z ∈ arc ∧ zipperHeight z ≠ 0 ∧ zipperHeight z ≠ 1 ∧
      IsLocalExtrOn zipperHeight arc z := by
  refine existsUnique_arc (g := fun y => (35 / 36) / (35 / 36 + (y + 1 / 2))) (fun z hz => ?_)
    ?_ (by norm_num) (by norm_num) fun y hy => ?_
  · rw [zipperHeight, re_sq_of_norm_eq_one hz]
    norm_num
  · exact fun a ha b _ hab => div_lt_div_of_pos_left (by norm_num)
      (by linarith [ha.1]) (by linarith)
  · have hne : (35 / 36 + (y + 1 / 2) : ℝ) ≠ 0 := by linarith [hy.1]
    refine ⟨_, ?_, (hasDerivAt_const y (35 / 36 : ℝ)).div
      (((hasDerivAt_id y).add_const (1 / 2)).const_add (35 / 36)) hne⟩
    simpa using hne

/-- Along the left lower side the height is strictly monotone. -/
theorem not_extr_left {z : ℂ} (h : z.re + z.im = 1) (h0 : 0 < z.re) (h1 : z.re < 1) :
    ¬ IsLocalExtrOn mergeHeight mergeSides z := by
  let γ : ℝ → ℂ := fun t => (t : ℝ) + ((1 - t : ℝ) : ℂ) * Complex.I
  have hz : γ z.re = z := by
    apply Complex.ext <;> simp [γ]
    linarith
  have hden : (5 * z.re + 1) ≠ 0 := by linarith
  have hq : HasDerivAt (fun t : ℝ => 6 * t / (5 * t + 1))
      ((6 * (5 * z.re + 1) - 6 * z.re * 5) / (5 * z.re + 1) ^ 2) z.re := by
    have := ((hasDerivAt_id z.re).const_mul 6).div
      (((hasDerivAt_id z.re).const_mul 5).add_const 1) hden
    exact this.congr_deriv (by simp)
  have hd := hq.congr_of_eventuallyEq (f₁ := mergeHeight ∘ γ) (by
    filter_upwards [Ioo_mem_nhds h0 h1] with t ht
    have e : (γ t).re = t ∧ (γ t).im = 1 - t := by simp [γ]
    show mergeHeight (γ t) = _
    rw [mergeHeight, e.1, e.2]
    congr 1 <;> ring)
  rw [← hz]
  refine not_isLocalExtrOn_of_hasDerivAt (by fun_prop) ?_ hd
    (div_ne_zero (by linarith) (pow_ne_zero 2 hden))
  filter_upwards [Ioo_mem_nhds h0 h1] with t ht
  exact Or.inr (Or.inl ⟨by simp [γ], by simpa [γ] using ht.1.le, by simpa [γ] using ht.2.le⟩)

/-- Along the right lower side the height is strictly monotone. -/
theorem not_extr_right {z : ℂ} (h : z.re - z.im = 2) (h0 : 0 < z.im) (h1 : z.im < 1) :
    ¬ IsLocalExtrOn mergeHeight mergeSides z := by
  let γ : ℝ → ℂ := fun t => ((2 + t : ℝ) : ℂ) + (t : ℝ) * Complex.I
  have hz : γ z.im = z := by
    apply Complex.ext <;> simp [γ]
    linarith
  have hden : (6 - 5 * z.im) ≠ 0 := by linarith
  have hq : HasDerivAt (fun t : ℝ => 6 * (1 - t) / (6 - 5 * t))
      ((-6 * (6 - 5 * z.im) - 6 * (1 - z.im) * (-5)) / (6 - 5 * z.im) ^ 2) z.im := by
    have := (((hasDerivAt_id z.im).const_sub 1).const_mul 6).div
      (((hasDerivAt_id z.im).const_mul 5).const_sub 6) hden
    exact this.congr_deriv (by simp)
  have hd := hq.congr_of_eventuallyEq (f₁ := mergeHeight ∘ γ) (by
    filter_upwards [Ioo_mem_nhds h0 h1] with t ht
    have e : (γ t).re = 2 + t ∧ (γ t).im = t := by simp [γ]
    show mergeHeight (γ t) = _
    rw [mergeHeight, e.1, e.2]
    congr 1 <;> ring)
  rw [← hz]
  refine not_isLocalExtrOn_of_hasDerivAt (by fun_prop) ?_ hd
    (div_ne_zero (by linarith) (pow_ne_zero 2 hden))
  filter_upwards [Ioo_mem_nhds h0 h1] with t ht
  exact Or.inr (Or.inr ⟨by simp [γ], by simpa [γ] using ht.1.le, by simpa [γ] using ht.2.le⟩)

/-- Along the top the height is strictly monotone off the middle. -/
theorem not_extr_top {z : ℂ} (h : z.im = 2) (h0 : 1 < z.re) (h1 : z.re < 2)
    (hne : z.re ≠ 3 / 2) : ¬ IsLocalExtrOn mergeHeight mergeSides z := by
  let γ : ℝ → ℂ := fun t => (t : ℝ) + 2 * Complex.I
  have hz : γ z.re = z := by apply Complex.ext <;> simp [γ, h]
  have hpos : 0 < (z.re - 1) * (2 - z.re) := mul_pos (by linarith) (by linarith)
  have hden : (z.re - 1) * (2 - z.re) + 2 ≠ 0 := by linarith
  have hP : HasDerivAt (fun t : ℝ => (t - 1) * (2 - t)) (3 - 2 * z.re) z.re := by
    have := ((hasDerivAt_id z.re).sub_const 1).mul ((hasDerivAt_id z.re).const_sub 2)
    exact this.congr_deriv (by simp; ring)
  have hq := hP.div (hP.add_const 2) hden
  have hd := hq.congr_of_eventuallyEq (f₁ := mergeHeight ∘ γ) (by
    filter_upwards with t
    have e : (γ t).re = t ∧ (γ t).im = 2 := by simp [γ]
    show mergeHeight (γ t) = _
    rw [mergeHeight, e.1, e.2]
    congr 1 <;> ring)
  rw [← hz]
  refine not_isLocalExtrOn_of_hasDerivAt (by fun_prop) ?_ hd
    (div_ne_zero ?_ (pow_ne_zero 2 hden))
  · filter_upwards [Ioo_mem_nhds h0 h1] with t ht
    exact Or.inl ⟨by simp [γ], by simpa [γ] using ht.1.le, by simpa [γ] using ht.2.le⟩
  · intro e
    apply hne
    linarith

/-- On the free sides of the merging strip the height has one extremum apart from the corners,
the middle of the top. -/
theorem existsUnique_merge :
    ∃! z, z ∈ mergeSides ∧ mergeHeight z ≠ 0 ∧ mergeHeight z ≠ 1 ∧
      IsLocalExtrOn mergeHeight mergeSides z := by
  let m : ℂ := 3 / 2 + 2 * Complex.I
  have hm : m.re = 3 / 2 ∧ m.im = 2 := by simp [m]
  refine ⟨m, ⟨Or.inl ⟨hm.2, by rw [hm.1]; norm_num⟩, ?_, ?_, Or.inr ?_⟩, ?_⟩
  · rw [mergeHeight, hm.1, hm.2]
    norm_num
  · rw [mergeHeight, hm.1, hm.2]
    norm_num
  · have hU : {z : ℂ | 3 / 2 < z.im} ∈ 𝓝 m :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by
        show (3 / 2 : ℝ) < m.im
        rw [hm.2]
        norm_num)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with z hz (hy : 3 / 2 <
        z.im)
    rcases hz with ⟨h2, h0, h1⟩ | ⟨h2, h0, -⟩ | ⟨h2, -, h1⟩ <;> try linarith
    rw [mergeHeight, mergeHeight, hm.1, hm.2, h2]
    have hp : 0 ≤ (1 + z.re - 2) * (4 - z.re - 2) := mul_nonneg (by linarith) (by linarith)
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [sq_nonneg (z.re - 3 / 2)]
  · rintro z ⟨hz, hz0, hz1, hext⟩
    have hbot : z.im ≠ 0 := by
      intro e
      apply hz1
      rw [mergeHeight, e, add_zero]
      refine div_self (mul_ne_zero ?_ ?_) <;>
        rcases hz with ⟨h2, h0, h1⟩ | ⟨h2, h0, h1⟩ | ⟨h2, h0, h1⟩ <;> linarith
    have hend : ∀ a b, a = 0 ∨ b = 0 → (1 + z.re - z.im) = a → (4 - z.re - z.im) = b → False := by
      intro a b h ea eb
      apply hz0
      rw [mergeHeight, ea, eb]
      rcases h with rfl | rfl <;> simp
    rcases hz with ⟨h2, h0, h1⟩ | ⟨h2, h0, h1⟩ | ⟨h2, h0, h1⟩
    · by_contra hne
      have hx0 : 1 < z.re := lt_of_le_of_ne h0 fun e => hend _ _
        (Or.inl (by linarith : (1 + z.re - z.im) = 0)) rfl rfl
      have hx1 : z.re < 2 := lt_of_le_of_ne h1 fun e => hend _ _
        (Or.inr (by linarith : (4 - z.re - z.im) = 0)) rfl rfl
      exact not_extr_top h2 hx0 hx1 (fun e => hne (Complex.ext (by rw [hm.1, e]) (by rw [hm.2,
          h2])))
        hext
    · have hx1 : z.re < 1 := lt_of_le_of_ne h1 fun e => hbot (by linarith)
      have hx0 : 0 < z.re := lt_of_le_of_ne h0 fun e => hend _ _
        (Or.inl (by linarith : (1 + z.re - z.im) = 0)) rfl rfl
      exact absurd hext (not_extr_left h2 hx0 hx1)
    · have hy0 : 0 < z.im := lt_of_le_of_ne h0 (Ne.symm hbot)
      have hy1 : z.im < 1 := lt_of_le_of_ne h1 fun e => hend _ _
        (Or.inr (by linarith : (4 - z.re - z.im) = 0)) rfl rfl
      exact absurd hext (not_extr_right h2 hy0 hy1)

/-- The derivative of a quotient `A / (A + B)` along a line is non-zero when its numerator is. -/
theorem hasDerivAt_ratio_ne_zero {A B : ℝ → ℝ} {a b : ℝ} (hA : HasDerivAt A a 0)
    (hB : HasDerivAt B b 0) (hne : A 0 + B 0 ≠ 0) (h : a * B 0 ≠ A 0 * b) :
    ∃ d, d ≠ 0 ∧ HasDerivAt (fun t => A t / (A t + B t)) d 0 :=
  ⟨_, div_ne_zero (fun e => h (by linarith)) (pow_ne_zero 2 hne), hA.div (hA.add hB) hne⟩

/-- The height of the half disc changes along the vertical everywhere. -/
theorem halfDisc_deriv_ne_zero (z : ℂ) :
    ∃ v : ℂ, ∃ d : ℝ, d ≠ 0 ∧ HasLineDerivAt ℝ halfDiscHeight d z v := by
  refine ⟨Complex.I, -(1 / 3), by norm_num, ?_⟩
  have e : (fun t : ℝ => halfDiscHeight (z + t • Complex.I)) =
      fun t => 1 - (z.im + t + 1 / 2) / 3 := by
    funext t
    simp [halfDiscHeight]
  show HasDerivAt _ _ _
  rw [e]
  exact ((((hasDerivAt_id (0 : ℝ)).const_add z.im).add_const (1 / 2)).div_const 3).const_sub 1

/-- On the zipper the two parts of the height are not both zero and are not negative. -/
theorem zipper_parts {z : ℂ} (hz : z ∈ zipperSet) :
    0 ≤ z.re * z.re + z.im * z.im - 1 / 36 ∧ 0 ≤ z.im + 1 / 2 ∧
      0 < z.re * z.re + z.im * z.im - 1 / 36 + (z.im + 1 / 2) := by
  obtain ⟨-, hy, hr⟩ := hz
  have hsq : 1 / 36 ≤ z.re * z.re + z.im * z.im := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  rcases hy.lt_or_eq with h | h
  · linarith
  · nlinarith [sq_nonneg z.re]

/-- The height of the zipper has a non-zero derivative at every point of the annulus. -/
theorem zipper_deriv_ne_zero {z : ℂ} (hz : z ∈ zipperSet) :
    ∃ v : ℂ, ∃ d : ℝ, d ≠ 0 ∧ HasLineDerivAt ℝ zipperHeight d z v := by
  obtain ⟨hA, hB, hden⟩ := zipper_parts hz
  have hid := hasDerivAt_id (0 : ℝ)
  have hline : ∀ v : ℂ, ∀ a b : ℝ,
      HasDerivAt (fun t : ℝ => (z + t • v).re * (z + t • v).re + (z + t • v).im * (z + t • v).im
        - 1 / 36) a 0 →
      HasDerivAt (fun t : ℝ => (z + t • v).im + 1 / 2) b 0 →
      a * (z.im + 1 / 2) ≠ (z.re * z.re + z.im * z.im - 1 / 36) * b →
      ∃ d : ℝ, d ≠ 0 ∧ HasLineDerivAt ℝ zipperHeight d z v := by
    intro v a b ha hb h
    exact hasDerivAt_ratio_ne_zero ha hb (by simpa using hden.ne') (by simpa using h)
  by_cases hx : z.re = 0 ∨ z.im + 1 / 2 = 0
  · refine ⟨Complex.I, hline _ (2 * z.im) 1 ?_ ?_ ?_⟩
    · have := (((hid.const_add z.im).mul (hid.const_add z.im)).const_add
        (z.re * z.re)).sub_const (1 / 36 : ℝ)
      refine this.congr_deriv (by simp; ring) |>.congr_of_eventuallyEq (.of_forall fun t => ?_)
      simp
    · refine ((hid.const_add z.im).add_const (1 / 2)).congr_of_eventuallyEq
        (.of_forall fun t => ?_)
      simp
    · rcases hx with hx | hx
      · obtain ⟨hn, hy, hr⟩ := hz
        have hs : 1 / 36 ≤ z.im * z.im := by
          have : (1 / 6) ^ 2 ≤ ‖z‖ ^ 2 := by gcongr
          rw [Complex.sq_norm, Complex.normSq_apply, hx] at this
          linarith
        intro e
        rw [hx] at e
        rcases lt_or_ge z.im 0 with h0 | h0 <;> nlinarith
      · rw [hx, mul_zero, mul_one]
        have : z.im = -1 / 2 := by linarith
        rw [this]
        nlinarith [sq_nonneg z.re]
  · rw [not_or] at hx
    refine ⟨1, hline _ (2 * z.re) 0 ?_ ?_ ?_⟩
    · have := (((hid.const_add z.re).mul (hid.const_add z.re)).add_const
        (z.im * z.im)).sub_const (1 / 36 : ℝ)
      refine this.congr_deriv (by simp; ring) |>.congr_of_eventuallyEq (.of_forall fun t => ?_)
      simp
    · refine (hasDerivAt_const (0 : ℝ) (z.im + 1 / 2)).congr_of_eventuallyEq
        (.of_forall fun t => ?_)
      simp
    · simpa using mul_ne_zero (mul_ne_zero two_ne_zero hx.1) hx.2

/-- On the merging strip the two parts of the height are not both zero and are not negative. -/
theorem merge_parts {z : ℂ} (hz : z ∈ mergeSet) :
    0 ≤ (1 + z.re - z.im) * (4 - z.re - z.im) ∧
      0 < (1 + z.re - z.im) * (4 - z.re - z.im) + z.im := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hz
  have hP : 0 ≤ (1 + z.re - z.im) * (4 - z.re - z.im) := mul_nonneg (by linarith) (by linarith)
  refine ⟨hP, ?_⟩
  rcases h0.lt_or_eq with h | h
  · linarith
  · have : 0 < (1 + z.re - z.im) * (4 - z.re - z.im) := mul_pos (by linarith) (by linarith)
    linarith

/-- The height of the merging strip has a non-zero derivative at every point of the hexagon. -/
theorem merge_deriv_ne_zero {z : ℂ} (hz : z ∈ mergeSet) :
    ∃ v : ℂ, ∃ d : ℝ, d ≠ 0 ∧ HasLineDerivAt ℝ mergeHeight d z v := by
  obtain ⟨hP, hden⟩ := merge_parts hz
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hz
  have hid := hasDerivAt_id (0 : ℝ)
  have hline : ∀ v : ℂ, ∀ a b : ℝ,
      HasDerivAt (fun t : ℝ => (1 + (z + t • v).re - (z + t • v).im) *
        (4 - (z + t • v).re - (z + t • v).im)) a 0 →
      HasDerivAt (fun t : ℝ => (z + t • v).im) b 0 →
      a * z.im ≠ (1 + z.re - z.im) * (4 - z.re - z.im) * b →
      ∃ d : ℝ, d ≠ 0 ∧ HasLineDerivAt ℝ mergeHeight d z v := by
    intro v a b ha hb h
    exact hasDerivAt_ratio_ne_zero ha hb (by simpa using hden.ne') (by simpa using h)
  by_cases hx : z.re = 3 / 2 ∨ z.im = 0
  · refine ⟨Complex.I, hline _ (-(4 - z.re - z.im) - (1 + z.re - z.im)) 1 ?_ ?_ ?_⟩
    · have := ((hid.const_add z.im).const_sub (1 + z.re)).mul
        ((hid.const_add z.im).const_sub (4 - z.re))
      refine this.congr_deriv (by simp; ring) |>.congr_of_eventuallyEq (.of_forall fun t => ?_)
      simp
    · refine (hid.const_add z.im).congr_of_eventuallyEq (.of_forall fun t => ?_)
      simp
    · rcases hx with hx | hx
      · rw [hx]
        nlinarith [mul_pos (show (0 : ℝ) < 5 / 2 - z.im by linarith)
          (show (0 : ℝ) < 5 / 2 + z.im by linarith)]
      · rw [hx, mul_zero, mul_one]
        exact (mul_pos (by linarith) (by linarith)).ne
  · rw [not_or] at hx
    refine ⟨1, hline _ (3 - 2 * z.re) 0 ?_ ?_ ?_⟩
    · have := (((hid.const_add z.re).const_add 1).sub_const z.im).mul
        (((hid.const_add z.re).const_sub 4).sub_const z.im)
      refine this.congr_deriv (by simp; ring) |>.congr_of_eventuallyEq (.of_forall fun t => ?_)
      simp
    · refine (hasDerivAt_const (0 : ℝ) z.im).congr_of_eventuallyEq (.of_forall fun t => ?_)
      simp
    · rw [mul_zero]
      exact mul_ne_zero (fun e => hx.1 (by linarith)) hx.2

/-- The height of the half disc is smooth. -/
theorem contDiffAt_halfDiscHeight (z : ℂ) : ContDiffAt ℝ ∞ halfDiscHeight z :=
  contDiffAt_const.sub ((Complex.imCLM.contDiff.contDiffAt.add contDiffAt_const).div_const 3)

/-- The height of the zipper is smooth on the annulus. -/
theorem contDiffAt_zipperHeight {z : ℂ} (hz : z ∈ zipperSet) : ContDiffAt ℝ ∞ zipperHeight z := by
  have hre : ContDiffAt ℝ ∞ Complex.re z := Complex.reCLM.contDiff.contDiffAt
  have him : ContDiffAt ℝ ∞ Complex.im z := Complex.imCLM.contDiff.contDiffAt
  have hA := ((hre.mul hre).add (him.mul him)).sub (contDiffAt_const (c := (1 / 36 : ℝ)))
  exact hA.div (hA.add (him.add contDiffAt_const)) (zipper_parts hz).2.2.ne'

/-- The height of the merging strip is smooth on the hexagon. -/
theorem contDiffAt_mergeHeight {z : ℂ} (hz : z ∈ mergeSet) : ContDiffAt ℝ ∞ mergeHeight z := by
  have hre : ContDiffAt ℝ ∞ Complex.re z := Complex.reCLM.contDiff.contDiffAt
  have him : ContDiffAt ℝ ∞ Complex.im z := Complex.imCLM.contDiff.contDiffAt
  have hA := (((contDiffAt_const (c := (1 : ℝ))).add hre).sub him).mul
    (((contDiffAt_const (c := (4 : ℝ))).sub hre).sub him)
  exact hA.div (hA.add him) (merge_parts hz).2.ne'

end OpenClosedBordism.Height

end
