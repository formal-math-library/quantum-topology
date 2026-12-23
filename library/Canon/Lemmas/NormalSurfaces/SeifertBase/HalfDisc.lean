/-
Half discs in the closed half plane.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.UnitInterval

/-!
# Half discs in the closed half plane

Round the integers `k < r` the half circles of radius `3/8` cut the closed half plane into the
half discs inside and one outer region.  Each has a band on both sides, each half disc shrinks
inside itself towards a point over its centre, fixing a neighbourhood of it, and the outer region
deforms inside itself into the image of a self-map of the half plane that rests outside a compact
set, the vertical push onto the half circles of radius `7/16`.

## Main definitions

* `NormalSurfaces.SeifertBase.cone`, `inner`, `outer`, `band`, `shrink`, `lift`.
-/

open Set Topology unitInterval

noncomputable section

namespace NormalSurfaces.SeifertBase

/-- The closed half plane. -/
abbrev HalfPlane : Type := {z : ℂ // 0 ≤ z.im}

variable {r : ℕ}

/-- The distance to the centre number `k`. -/
def radius (k : Fin r) (z : HalfPlane) : ℝ := ‖(z : ℂ) - (k : ℕ)‖

/-- The distance to a centre is continuous. -/
theorem continuous_radius (k : Fin r) : Continuous (radius k) :=
  (continuous_subtype_val.sub continuous_const).norm

/-- Points less than a half away from two centres have one centre. -/
theorem eq_of_radius_lt {k l : Fin r} {z : HalfPlane} (hk : radius k z < 1 / 2)
    (hl : radius l z < 1 / 2) : k = l := by
  by_contra h
  have h1 : (1 : ℝ) ≤ |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)| := by
    have : (1 : ℤ) ≤ |((k : ℕ) : ℤ) - ((l : ℕ) : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.2 fun e => h (Fin.ext (by exact_mod_cast e)))
    exact_mod_cast this
  have h2 := norm_sub_le ((z : ℂ) - (l : ℕ)) ((z : ℂ) - (k : ℕ))
  rw [sub_sub_sub_cancel_left, show ((k : ℕ) : ℂ) - (l : ℕ) = (((k : ℕ) - (l : ℕ) : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at h2
  unfold radius at hk hl
  linarith

/-- The point over the centre number `k`. -/
def cone (k : Fin r) : HalfPlane := ⟨((k : ℕ) : ℂ) + ((1 / 8 : ℝ) : ℂ) * Complex.I, by simp⟩

/-- The point over a centre is an eighth away from it. -/
theorem radius_cone (k : Fin r) : radius k (cone k) = 1 / 8 := by
  simp [radius, cone]

/-- The points over the centres are distinct. -/
theorem injective_cone : Function.Injective (cone (r := r)) := fun k l h =>
  eq_of_radius_lt (z := cone k) (by rw [radius_cone]; norm_num)
    (by rw [h, radius_cone]; norm_num)

/-- The points over the centres are off the edge. -/
theorem im_cone_pos (k : Fin r) : 0 < (cone k : ℂ).im := by simp [cone]

/-- The half disc round a centre. -/
def inner (k : Fin r) : Set HalfPlane := {z | radius k z < 3 / 8}

/-- The region outside all the half discs. -/
def outer (r : ℕ) : Set HalfPlane := {z | ∀ k : Fin r, 3 / 8 < radius k z}

/-- The half discs are open. -/
theorem isOpen_inner (k : Fin r) : IsOpen (inner k) :=
  isOpen_lt (continuous_radius k) continuous_const

/-- The half discs are disjoint. -/
theorem disjoint_inner {k l : Fin r} (h : k ≠ l) : Disjoint (inner k) (inner l) :=
  disjoint_left.2 fun z hk hl => h (eq_of_radius_lt
    (lt_trans (show radius k z < 3 / 8 from hk) (by norm_num))
    (lt_trans (show radius l z < 3 / 8 from hl) (by norm_num)))

/-- The radius in a band. -/
def bandRadius (t : ℝ) : ℝ := 3 / 8 + 1 / 8 * (t / (1 + |t|))

/-- The radius stays between a quarter and a half. -/
theorem bandRadius_mem (t : ℝ) : bandRadius t ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
  have h : 0 < 1 + |t| := by positivity
  have h1 : |t / (1 + |t|)| < 1 := by
    rw [abs_div, abs_of_pos h, div_lt_one h]
    linarith [abs_nonneg t]
  rw [abs_lt] at h1
  constructor <;> unfold bandRadius <;> linarith [h1.1, h1.2]

/-- The parameter of a radius. -/
def bandParam (s : ℝ) : ℝ := (8 * s - 3) / (1 - |8 * s - 3|)

/-- The radius of the parameter of a radius. -/
theorem bandRadius_bandParam {s : ℝ} (hs : s ∈ Ioo (1 / 4 : ℝ) (1 / 2)) :
    bandRadius (bandParam s) = s := by
  have h : 0 < 1 - |8 * s - 3| := by
    rw [sub_pos, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have h1 : (8 * s - 3) / (1 - |8 * s - 3|) / (1 + |(8 * s - 3) / (1 - |8 * s - 3|)|) =
      8 * s - 3 := by
    rw [abs_div, abs_of_pos h]
    field_simp
    ring
  simp only [bandRadius, bandParam, h1]
  ring

/-- The parameter of the radius of a parameter. -/
theorem bandParam_bandRadius (t : ℝ) : bandParam (bandRadius t) = t := by
  have h : (0 : ℝ) < 1 + |t| := by positivity
  have h1 : 8 * bandRadius t - 3 = t / (1 + |t|) := by
    unfold bandRadius
    ring
  rw [bandParam, h1, abs_div, abs_of_pos h]
  field_simp
  ring

/-- The band across the half circle round a centre. -/
def band (k : Fin r) (p : Icc (-1 : ℝ) 1 × ℝ) : HalfPlane :=
  ⟨((k : ℕ) : ℂ) + (bandRadius p.2 : ℂ) * ⟨p.1, √(1 - (p.1 : ℝ) ^ 2)⟩, by
    have := (bandRadius_mem p.2).1
    simp only [Complex.add_im, Complex.natCast_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)⟩

/-- The radius along a band. -/
theorem radius_band (k : Fin r) (p : Icc (-1 : ℝ) 1 × ℝ) :
    radius k (band k p) = bandRadius p.2 := by
  have hu : (p.1 : ℝ) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_le.2 p.1.2)
  have hn : ‖(⟨p.1, √(1 - (p.1 : ℝ) ^ 2)⟩ : ℂ)‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
      Complex.normSq_mk, Real.mul_self_sqrt (by linarith)]
    ring
  have := (bandRadius_mem p.2).1
  simp only [radius, band, add_sub_cancel_left, norm_mul, hn, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  exact abs_of_pos (by linarith)

/-- The bands of all centres. -/
def bands (r : ℕ) (q : (Fin r × Icc (-1 : ℝ) 1) × ℝ) : HalfPlane := band q.1.1 (q.1.2, q.2)

/-- The bands form an open embedding onto the points at a distance in `(1/4, 1/2)` from a
centre. -/
theorem isOpenEmbedding_bands : IsOpenEmbedding (bands r) ∧
    range (bands r) = {z | ∃ k : Fin r, radius k z ∈ Ioo (1 / 4 : ℝ) (1 / 2)} := by
  classical
  have hb : Continuous bandRadius := by
    unfold bandRadius
    exact continuous_const.add (continuous_const.mul (continuous_id.div₀ (by fun_prop)
      fun t => by positivity))
  have hc' : Continuous fun q : Fin r × (Icc (-1 : ℝ) 1 × ℝ) => band q.1 q.2 :=
    continuous_prod_of_discrete_left.2 fun k => by
      show Continuous fun p : Icc (-1 : ℝ) 1 × ℝ => band k p
      refine Continuous.subtype_mk ((continuous_const (y := ((k : ℕ) : ℂ))).add ?_) _
      refine (Complex.continuous_ofReal.comp (hb.comp continuous_snd)).mul ?_
      have h : Continuous fun p : Icc (-1 : ℝ) 1 × ℝ => ((p.1 : ℝ), √(1 - (p.1 : ℝ) ^ 2)) := by
        fun_prop
      exact Complex.equivRealProdCLM.symm.continuous.comp h
  have hc : Continuous (bands r) := hc'.comp
    (Homeomorph.prodAssoc (Fin r) (Icc (-1 : ℝ) 1) ℝ).continuous
  have hmem : ∀ q : (Fin r × Icc (-1 : ℝ) 1) × ℝ,
      radius q.1.1 (bands r q) ∈ Ioo (1 / 4 : ℝ) (1 / 2) := fun q => by
    rw [bands, radius_band]
    exact bandRadius_mem q.2
  let U : Fin r → Set HalfPlane := fun k => radius k ⁻¹' Ioo (1 / 4 : ℝ) (1 / 2)
  let back : Fin r → HalfPlane → (Fin r × Icc (-1 : ℝ) 1) × ℝ := fun k z =>
    ((k, projIcc (-1) 1 (by norm_num) (((z : ℂ).re - (k : ℕ)) / radius k z)),
      bandParam (radius k z))
  have hleft : ∀ q, back q.1.1 (bands r q) = q := fun q => by
    obtain ⟨⟨k, u⟩, t⟩ := q
    have hre : ((band k (u, t) : ℂ).re - (k : ℕ)) / bandRadius t = u := by
      have := (bandRadius_mem t).1
      simp only [band, Complex.add_re, Complex.natCast_re, add_sub_cancel_left, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      field_simp
    simp only [back, bands, radius_band, bandParam_bandRadius, hre, projIcc_val]
  have hright : ∀ k, ∀ z ∈ U k, bands r (back k z) = z := fun k z hz => by
    have hR : 0 < radius k z := lt_trans (by norm_num) hz.1
    have hu : |((z : ℂ).re - (k : ℕ)) / radius k z| ≤ 1 := by
      rw [abs_div, abs_of_pos hR, div_le_one hR]
      simpa [radius] using Complex.abs_re_le_norm ((z : ℂ) - (k : ℕ))
    have hsq : radius k z ^ 2 = ((z : ℂ).re - (k : ℕ)) ^ 2 + (z : ℂ).im ^ 2 := by
      simp [radius, Complex.sq_norm, Complex.normSq_apply]
      ring
    have hroot : √(1 - (((z : ℂ).re - (k : ℕ)) / radius k z) ^ 2) = (z : ℂ).im / radius k z := by
      rw [Real.sqrt_eq_iff_eq_sq (by linarith [(sq_le_one_iff_abs_le_one _).2 hu])
        (div_nonneg z.2 hR.le), div_pow, div_pow, eq_div_iff (by positivity), sub_mul,
        div_mul_cancel₀ _ (by positivity : radius k z ^ 2 ≠ 0)]
      linarith
    refine Subtype.ext (Complex.ext ?_ ?_) <;>
      simp [back, bands, band, bandRadius_bandParam hz, projIcc_of_mem _ (abs_le.1 hu), hroot] <;>
      field_simp
    ring
  have hrange : range (bands r) = {z | ∃ k : Fin r, radius k z ∈ Ioo (1 / 4 : ℝ) (1 / 2)} :=
    Subset.antisymm (range_subset_iff.2 fun q => ⟨_, hmem q⟩)
      fun z ⟨k, hk⟩ => ⟨_, hright k z hk⟩
  have hopen : IsOpen (range (bands r)) := by
    rw [hrange, show {z : HalfPlane | ∃ k : Fin r, radius k z ∈ Ioo (1 / 4 : ℝ) (1 / 2)} =
      ⋃ k, U k by ext; simp [U]]
    exact isOpen_iUnion fun k => isOpen_Ioo.preimage (continuous_radius k)
  refine ⟨⟨⟨⟨?_⟩, fun q q' h => ?_⟩, hopen⟩, hrange⟩
  · refine le_antisymm hc.le_induced ?_
    refine le_of_nhds_le_nhds fun q => ?_
    rw [nhds_induced]
    have hbc : ContinuousAt (back q.1.1) (bands r q) := by
      have hR : radius q.1.1 (bands r q) ≠ 0 := ((by norm_num : (0 : ℝ) < 1 / 4).trans (hmem q).1).ne'
      have h8 : 1 - |8 * radius q.1.1 (bands r q) - 3| ≠ 0 := by
        have : |8 * radius q.1.1 (bands r q) - 3| < 1 := by
          rw [abs_lt]
          constructor <;> linarith [(hmem q).1, (hmem q).2]
        linarith
      have hr := (continuous_radius q.1.1).continuousAt (x := bands r q)
      refine (continuousAt_const.prodMk (continuous_projIcc.continuousAt.comp
        (((Complex.continuous_re.comp continuous_subtype_val).continuousAt.sub
          continuousAt_const).div₀ hr hR))).prodMk ?_
      exact ((continuousAt_const.mul hr).sub continuousAt_const).div₀
        (continuousAt_const.sub (((continuousAt_const.mul hr).sub continuousAt_const).abs)) h8
    intro W hW
    rw [← hleft q] at hW
    refine ⟨U q.1.1 ∩ back q.1.1 ⁻¹' W, Filter.inter_mem
      ((isOpen_Ioo.preimage (continuous_radius q.1.1)).mem_nhds (hmem q))
      (hbc.preimage_mem_nhds hW), fun q' hq' => ?_⟩
    have hk : q'.1.1 = q.1.1 := eq_of_radius_lt (hmem q').2 hq'.1.2
    have := hq'.2
    rwa [mem_preimage, ← hk, hleft] at this
  · have hk : q.1.1 = q'.1.1 := eq_of_radius_lt (hmem q).2 (h ▸ (hmem q').2)
    rw [← hleft q, h, hk, hleft]

/-- The half circles are the middles of the bands. -/
theorem radius_bands_zero (q : Fin r × Icc (-1 : ℝ) 1) :
    radius q.1 (bands r (q, 0)) = 3 / 8 := by
  simp [bands, radius_band, bandRadius]

/-- What is in no half disc and not outside is on a middle of a band. -/
theorem mem_range_middle_or {z : HalfPlane} :
    z ∈ range (fun q : Fin r × Icc (-1 : ℝ) 1 => bands r (q, 0)) ∨ z ∈ outer r ∨
      ∃ k : Fin r, z ∈ inner k := by
  by_cases h : ∀ k : Fin r, 3 / 8 < radius k z
  · exact .inr (.inl h)
  push Not at h
  obtain ⟨k, hk⟩ := h
  rcases hk.lt_or_eq with hk | hk
  · exact .inr (.inr ⟨k, hk⟩)
  obtain ⟨q, hq⟩ : z ∈ range (bands r) := by
    rw [isOpenEmbedding_bands.2]
    exact ⟨k, by rw [hk]; norm_num⟩
  refine .inl ⟨q.1, ?_⟩
  have hk' : q.1.1 = k := eq_of_radius_lt (z := z)
    (by rw [← hq, bands, radius_band]; exact (bandRadius_mem _).2) (by rw [hk]; norm_num)
  have h0 : bandRadius q.2 = bandRadius 0 := by
    rw [← radius_band q.1.1 (q.1.2, q.2), ← radius_band q.1.1 (q.1.2, 0)]
    change radius q.1.1 (bands r q) = radius q.1.1 (bands r (q.1, 0))
    rw [radius_bands_zero, hq, hk', hk]
  show bands r (q.1, 0) = z
  rw [← hq, show (q.1, (0 : ℝ)) = q from Prod.ext rfl (by
    rw [← bandParam_bandRadius q.2, h0, bandParam_bandRadius])]

/-- The shrinking of a half disc towards the point over its centre, fixing the points within
`η` of it. -/
def shrink (k : Fin r) {η : ℝ} (hη : 0 < η) (q : I × HalfPlane) : HalfPlane :=
  ⟨(cone k : ℂ) + ((1 - (q.1 : ℝ) * (1 - η / max η ‖(q.2 : ℂ) - cone k‖) : ℝ) : ℂ) *
      ((q.2 : ℂ) - cone k), by
    set μ := 1 - (q.1 : ℝ) * (1 - η / max η ‖(q.2 : ℂ) - cone k‖)
    have hd : η / max η ‖(q.2 : ℂ) - cone k‖ ≤ 1 :=
      (div_le_one (lt_max_of_lt_left hη)).2 (le_max_left _ _)
    have hd' : 0 ≤ η / max η ‖(q.2 : ℂ) - cone k‖ := div_nonneg hη.le (lt_max_of_lt_left hη).le
    have h1 : μ ≤ 1 := by nlinarith [q.1.2.1]
    have h0 : 0 ≤ μ := by nlinarith [q.1.2.1, q.1.2.2]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.sub_im]
    nlinarith [q.2.2, (cone k).2]⟩

/-- The shrinking is continuous. -/
theorem continuous_shrink (k : Fin r) {η : ℝ} (hη : 0 < η) : Continuous (shrink k hη) := by
  refine Continuous.subtype_mk (continuous_const.add ((Complex.continuous_ofReal.comp
    (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.sub (continuous_const.div₀ (continuous_const.max
        ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm)
          fun q => (lt_max_of_lt_left hη).ne'))))).mul
    ((continuous_subtype_val.comp continuous_snd).sub continuous_const))) _

/-- The shrinking starts at the identity. -/
theorem shrink_zero (k : Fin r) {η : ℝ} (hη : 0 < η) (z : HalfPlane) :
    shrink k hη (0, z) = z := Subtype.ext (by simp [shrink])

/-- The factor of a shrinking is between zero and one, zero excluded. -/
theorem shrink_sub_cone (k : Fin r) {η : ℝ} (hη : 0 < η) (q : I × HalfPlane) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ (shrink k hη q : ℂ) - cone k = μ * ((q.2 : ℂ) - cone k) ∧
      (‖(q.2 : ℂ) - cone k‖ ≤ η → μ = 1) ∧ (q.1 = 1 → μ * ‖(q.2 : ℂ) - cone k‖ ≤ η) := by
  set n := ‖(q.2 : ℂ) - cone k‖
  have hm : 0 < max η n := lt_max_of_lt_left hη
  have hd : η / max η n ≤ 1 := (div_le_one hm).2 (le_max_left _ _)
  have hd' : 0 < η / max η n := div_pos hη hm
  refine ⟨1 - (q.1 : ℝ) * (1 - η / max η n), by nlinarith [q.1.2.1, q.1.2.2],
    by nlinarith [q.1.2.1], by simp [shrink, n], fun h => by simp [max_eq_left h, hη.ne'], ?_⟩
  intro h
  rw [h, Set.Icc.coe_one, one_mul, sub_sub_cancel]
  calc η / max η n * n ≤ η / max η n * max η n :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hd'.le
    _ = η := div_mul_cancel₀ _ hm.ne'

/-- The shrinking keeps the half disc. -/
theorem shrink_mem_inner (k : Fin r) {η : ℝ} (hη : 0 < η) {q : I × HalfPlane}
    (h : q.2 ∈ inner k) : shrink k hη q ∈ inner k := by
  obtain ⟨μ, h0, h1, he, -⟩ := shrink_sub_cone k hη q
  have hc : (shrink k hη q : ℂ) - (k : ℕ) =
      μ * ((q.2 : ℂ) - (k : ℕ)) + ((1 - μ : ℝ) : ℂ) * ((cone k : ℂ) - (k : ℕ)) := by
    push_cast
    linear_combination he
  show ‖(shrink k hη q : ℂ) - (k : ℕ)‖ < 3 / 8
  rw [hc]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0.le,
    Real.norm_of_nonneg (by linarith),
    show ‖(cone k : ℂ) - (k : ℕ)‖ = 1 / 8 from radius_cone k]
  nlinarith [show ‖(q.2 : ℂ) - (k : ℕ)‖ < 3 / 8 from h]

/-- The height of the half circles of radius `7/16` over a point of the line. -/
def height (r : ℕ) (x : ℝ) : ℝ := ∑ k : Fin r, √(max 0 ((7 / 16) ^ 2 - (x - (k : ℕ)) ^ 2))

/-- The vertical push onto and above the half circles of radius `7/16`, by degrees. -/
def lift (r : ℕ) (q : I × HalfPlane) : HalfPlane :=
  ⟨(q.2 : ℂ).re + ((q.2 : ℂ).im + q.1 * max 0 (height r (q.2 : ℂ).re - (q.2 : ℂ).im) : ℝ) *
    Complex.I, by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, zero_add, mul_one, mul_zero, add_zero]
    exact add_nonneg q.2.2 (mul_nonneg q.1.2.1 (le_max_left _ _))⟩

/-- The push is continuous. -/
theorem continuous_lift : Continuous (lift r) := by
  refine Continuous.subtype_mk ?_ _
  unfold height
  fun_prop

/-- The push starts at the identity. -/
theorem lift_zero (z : HalfPlane) : lift r (0, z) = z :=
  Subtype.ext (by simp [lift, Complex.re_add_im])

/-- The push moves no point nearer to a centre. -/
theorem radius_le_radius_lift (k : Fin r) (q : I × HalfPlane) :
    radius k q.2 ≤ radius k (lift r q) := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  set m := (q.1 : ℝ) * max 0 (height r (q.2 : ℂ).re - (q.2 : ℂ).im) with hm
  have hm0 : 0 ≤ m := mul_nonneg q.1.2.1 (le_max_left _ _)
  simp [lift, Complex.sq_norm, Complex.normSq_apply, ← hm]
  nlinarith [q.2.2]

/-- The push keeps the outer region. -/
theorem lift_mem_outer {q : I × HalfPlane} (h : q.2 ∈ outer r) : lift r q ∈ outer r :=
  fun k => (h k).trans_le (radius_le_radius_lift k q)

/-- Near a centre the height is that of its half circle. -/
theorem height_eq {k : Fin r} {x : ℝ} (h : |x - (k : ℕ)| < 1 / 2) :
    height r x = √(max 0 ((7 / 16) ^ 2 - (x - (k : ℕ)) ^ 2)) := by
  refine Finset.sum_eq_single k (fun l _ hl => ?_) fun h => absurd (Finset.mem_univ k) h
  rw [Real.sqrt_eq_zero', max_le_iff]
  refine ⟨le_rfl, sub_nonpos.2 (le_of_not_gt fun hlt => hl ?_)⟩
  have h2 : |x - (l : ℕ)| < 7 / 16 := abs_lt_of_sq_lt_sq hlt (by norm_num)
  refine eq_of_radius_lt (z := ⟨(x : ℂ), by simp⟩) ?_ ?_ <;>
    simp only [radius, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  · linarith
  · exact h

/-- The push ends outside the half discs. -/
theorem lift_one_mem_outer (z : HalfPlane) : lift r (1, z) ∈ outer r := by
  intro k
  set w := lift r (1, z)
  have him : height r (z : ℂ).re ≤ (w : ℂ).im := by
    simp [w, lift]
    linarith [le_max_right 0 (height r (z : ℂ).re - (z : ℂ).im)]
  have hre : (w : ℂ).re = (z : ℂ).re := by simp [w, lift]
  by_contra h
  push Not at h
  have h1 : |(w : ℂ).re - (k : ℕ)| ≤ radius k w := by
    simpa [radius] using Complex.abs_re_le_norm ((w : ℂ) - (k : ℕ))
  rw [hre] at h1
  rw [height_eq (k := k) (by linarith)] at him
  have hsq : radius k w ^ 2 = ((z : ℂ).re - (k : ℕ)) ^ 2 + (w : ℂ).im ^ 2 := by
    simp [radius, Complex.sq_norm, Complex.normSq_apply, hre]
    ring
  have := Real.sq_sqrt (le_max_left 0 ((7 / 16 : ℝ) ^ 2 - ((z : ℂ).re - (k : ℕ)) ^ 2))
  nlinarith [Real.sqrt_nonneg (max 0 ((7 / 16 : ℝ) ^ 2 - ((z : ℂ).re - (k : ℕ)) ^ 2)),
    le_max_right 0 ((7 / 16 : ℝ) ^ 2 - ((z : ℂ).re - (k : ℕ)) ^ 2),
    show 0 ≤ radius k w from norm_nonneg _, w.2]

/-- The push moves only the points of the closed half discs of radius `7/16`. -/
theorem lift_eq_self {q : I × HalfPlane} (h : ∀ k : Fin r, 7 / 16 ≤ radius k q.2) :
    lift r q = q.2 := by
  have hle : height r (q.2 : ℂ).re ≤ (q.2 : ℂ).im := by
    by_cases hk : ∃ k : Fin r, |(q.2 : ℂ).re - (k : ℕ)| < 1 / 2
    · obtain ⟨k, hk⟩ := hk
      rw [height_eq hk, Real.sqrt_le_left q.2.2, max_le_iff]
      refine ⟨sq_nonneg _, ?_⟩
      have := pow_le_pow_left₀ (by norm_num) (h k) 2
      simp [radius, Complex.sq_norm, Complex.normSq_apply] at this
      linarith
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun k _ => ?_)) q.2.2
      rw [Real.sqrt_eq_zero', max_le_iff]
      refine ⟨le_rfl, sub_nonpos.2 ?_⟩
      push Not at hk
      nlinarith [hk k, sq_abs ((q.2 : ℂ).re - (k : ℕ))]
  exact Subtype.ext (by simp [lift, max_eq_left (sub_nonpos.2 hle), Complex.re_add_im])

/-- The closed half discs of radius `7/16` form a compact set. -/
theorem isCompact_closedInner : IsCompact {z : HalfPlane | ∃ k : Fin r, radius k z ≤ 7 / 16} := by
  have hH : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  rw [show {z : HalfPlane | ∃ k : Fin r, radius k z ≤ 7 / 16} = Subtype.val ⁻¹'
    (⋃ k : Fin r, Metric.closedBall ((k : ℕ) : ℂ) (7 / 16)) by
      ext; simp [radius, dist_eq_norm]]
  exact hH.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_iUnion fun k => isCompact_closedBall _ _)

end NormalSurfaces.SeifertBase
