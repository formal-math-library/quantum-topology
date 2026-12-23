/-
Two maps of the triangle onto the parts of the disc cut by a circle touching it from inside.
-/
import Canon.MarkedSurface.TaggedArc.Witnesses.SquareGeometry
import Canon.Surface.IdealTriangulation.Witnesses.FoldedDisc
import Canon.Lemmas.Surface.IdealRealization.Quotient

/-!
# The geometry of the once-punctured digon

The circle with centre `(-1/4, 0)` and radius `3/4` touches the unit circle at `(-1, 0)`. The disc
inside it is a folded triangle, by a copy of the map of `Surface.FoldedDisc`. The part outside it
is a triangle with vertices `(-1, 0)`, `(1, 0)` and `(-1, 0)` again: the point with barycentric
coordinates `x` lies at the angle `π u`, where `u = x₂ - x₀`, on the circle of radius
`1 - g / 4` through `(-1, 0)`, where `g = x₀ x₂ / (x₀ x₂ + x₁)` is `1` on the side between the
two copies of `(-1, 0)` and `0` on the other two sides.
-/

open Set Metric Manifold Module Surface Real
open scoped Manifold Topology

noncomputable section

namespace MarkedSurface.DigonModel

open SquareModel

/-! ### The inner disc -/

/-- The inner map. -/
def inner (x : stdSimplex ℝ (Fin 3)) : Disc :=
  point (3 / 4 * FoldedDisc.foldX x.1 - 1 / 4) (3 / 4 * FoldedDisc.foldY x.1) (by
    nlinarith [FoldedDisc.sq_add_sq_le x.2, sq_nonneg (FoldedDisc.foldY x.1),
      sq_nonneg (FoldedDisc.foldX x.1 + 1)])

/-- The inner map is continuous. -/
theorem continuous_inner : Continuous inner := by
  have hc : Continuous fun x : stdSimplex ℝ (Fin 3) => (FoldedDisc.toDisc x).val :=
    ClosedBall.continuous_val.comp FoldedDisc.continuous_toDisc
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  have h0 := (EuclideanSpace.proj (0 : Fin 2)).continuous.comp hc
  have h1 := (EuclideanSpace.proj (1 : Fin 2)).continuous.comp hc
  fin_cases i
  · exact (continuous_const.mul h0).sub continuous_const
  · exact continuous_const.mul h1

/-- The inner map has values in the inner disc, on its circle exactly on the side `0`. -/
theorem inner_sq (x : stdSimplex ℝ (Fin 3)) :
    ((inner x).val 0 + 1 / 4) ^ 2 + (inner x).val 1 ^ 2 = 9 / 16 * (x.1 0 + x.1 1) ^ 2 := by
  rw [← FoldedDisc.foldX_sq_add_foldY_sq]
  simp [inner]
  ring

/-- Equal inner values are equal values in the folded disc. -/
theorem inner_eq_iff (x y : stdSimplex ℝ (Fin 3)) :
    inner x = inner y ↔ FoldedDisc.toDisc x = FoldedDisc.toDisc y := by
  constructor
  · intro h
    have h0 := congrArg (fun z : Disc => z.val 0) h
    have h1 := congrArg (fun z : Disc => z.val 1) h
    simp [inner] at h0 h1
    exact ext_coords h0 h1
  · intro h
    have h0 : FoldedDisc.foldX x.1 = FoldedDisc.foldX y.1 :=
      congrArg (fun z : Disc => z.val 0) h
    have h1 : FoldedDisc.foldY x.1 = FoldedDisc.foldY y.1 :=
      congrArg (fun z : Disc => z.val 1) h
    exact ext_coords (by simp [inner, h0]) (by simp [inner, h1])

/-- Every point of the inner disc but its centre is a value of the inner map. -/
theorem exists_inner_eq {y : Disc} (h : (y.val 0 + 1 / 4) ^ 2 + y.val 1 ^ 2 ≤ 9 / 16)
    (hne : ¬ (y.val 0 = -1 / 4 ∧ y.val 1 = 0)) : ∃ x, inner x = y := by
  obtain ⟨x, hx, h0, h1⟩ := FoldedDisc.exists_fold_eq (a := 4 / 3 * (y.val 0 + 1 / 4))
    (b := 4 / 3 * y.val 1) (by nlinarith) fun h' => hne ⟨by linarith [h'.1], by linarith [h'.2]⟩
  exact ⟨⟨x, hx⟩, ext_coords (by simp [inner, h0]; ring) (by simp [inner, h1]; ring)⟩

/-! ### The outer triangle -/

/-- The angle, as a multiple of `π`. -/
def turn (x : Fin 3 → ℝ) : ℝ := x 2 - x 0

/-- How near the point is to the inner circle. -/
def near (x : Fin 3 → ℝ) : ℝ := x 0 * x 2 / (x 0 * x 2 + x 1)

/-- The radius of the circle through `(-1, 0)` of the point. -/
def radiusAt (x : Fin 3 → ℝ) : ℝ := 1 - near x / 4

/-- The first coordinate of the outer map. -/
def outX (x : Fin 3 → ℝ) : ℝ := (1 + cos (π * turn x)) * radiusAt x - 1

/-- The second coordinate of the outer map. -/
def outY (x : Fin 3 → ℝ) : ℝ := sin (π * turn x) * radiusAt x

/-- The ratio lies between `0` and `1`. -/
theorem near_mem {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) : near x ∈ Icc (0 : ℝ) 1 := by
  have h := mul_nonneg (hx.1 0) (hx.1 2)
  exact ⟨div_nonneg h (add_nonneg h (hx.1 1)),
    div_le_one_of_le₀ (by linarith [hx.1 1]) (add_nonneg h (hx.1 1))⟩

/-- The radius lies between `3/4` and `1`. -/
theorem radiusAt_mem {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    radiusAt x ∈ Icc (3 / 4 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := near_mem hx
  unfold radiusAt
  constructor <;> linarith

/-- The squared distance of an outer value from a point of the axis. -/
theorem out_sq (x : Fin 3 → ℝ) (a : ℝ) :
    (outX x + a) ^ 2 + outY x ^ 2 = (1 - a) ^ 2 +
      2 * (1 + cos (π * turn x)) * radiusAt x * (radiusAt x - 1 + a) := by
  have h := Real.sin_sq_add_cos_sq (π * turn x)
  unfold outX outY
  linear_combination radiusAt x ^ 2 * h

/-- The outer map. -/
def outer (x : stdSimplex ℝ (Fin 3)) : Disc :=
  point (outX x.1) (outY x.1) (by
    obtain ⟨h0, h1⟩ := radiusAt_mem x.2
    have h := out_sq x.1 0
    have := mul_nonneg (mul_nonneg (by linarith [neg_one_le_cos (π * turn x.1)] :
      (0 : ℝ) ≤ 1 + cos (π * turn x.1)) (by linarith : (0 : ℝ) ≤ radiusAt x.1))
      (by linarith : (0 : ℝ) ≤ 1 - radiusAt x.1)
    simp only [add_zero, sub_zero] at h
    nlinarith)

/-- In the closed triangle the ratio is undefined only at the ends of the inner circle, where
the cosine is `-1`. -/
theorem turn_of_denom_eq_zero {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3))
    (h : x 0 * x 2 + x 1 = 0) : turn x = 1 ∨ turn x = -1 := by
  have hs := FoldedDisc.sum_three hx
  have h0 := hx.1 0
  have h1 := hx.1 1
  have h2 := hx.1 2
  have hp := mul_nonneg h0 h2
  have e1 : x 1 = 0 := by linarith
  unfold turn
  rcases mul_eq_zero.1 (by linarith : x 0 * x 2 = 0) with e | e
  · left; linarith
  · right; linarith

/-- The outer map is continuous. -/
theorem continuous_outer : Continuous outer := by
  have hc : ∀ i : Fin 3, Continuous fun y : stdSimplex ℝ (Fin 3) => y.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hu : Continuous fun y : stdSimplex ℝ (Fin 3) => π * turn y.1 :=
    continuous_const.mul ((hc 2).sub (hc 0))
  have hg : ∀ x : stdSimplex ℝ (Fin 3), x.1 0 * x.1 2 + x.1 1 ≠ 0 →
      ContinuousAt (fun y : stdSimplex ℝ (Fin 3) => radiusAt y.1) x := fun x hx =>
    continuousAt_const.sub ((((hc 0).mul (hc 2)).continuousAt.div
      (((hc 0).mul (hc 2)).add (hc 1)).continuousAt hx).div_const 4)
  have hb : ∀ x : stdSimplex ℝ (Fin 3), |radiusAt x.1| ≤ 1 := fun x => by
    obtain ⟨h0, h1⟩ := radiusAt_mem x.2
    rw [abs_le]; constructor <;> linarith
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · refine (FoldedDisc.continuous_mul_of_bounded (continuous_const.add (continuous_cos.comp hu))
      (fun x hx => hg x fun h => hx ?_) hb).sub continuous_const
    rcases turn_of_denom_eq_zero x.2 h with e | e <;> simp [e]
  · refine FoldedDisc.continuous_mul_of_bounded (continuous_sin.comp hu)
      (fun x hx => hg x fun h => hx ?_) hb
    rcases turn_of_denom_eq_zero x.2 h with e | e <;> simp [e]

/-- On the ideal triangle the angle stays between `-π` and `π`. -/
theorem turn_mem (x : idealTriangle) : turn x.1 ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨a0, a1, a2, as, b0, b1, b2⟩ := idealTriangle_facts x
  unfold turn
  constructor <;> linarith

/-- On the ideal triangle the cosine is not `-1`. -/
theorem one_add_cos_pos {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) : 0 < 1 + cos (π * u) := by
  have h := neg_one_le_cos (π * u)
  refine lt_of_le_of_ne (by linarith) fun h' => ?_
  obtain ⟨k, hk⟩ := cos_eq_neg_one_iff.1 (by linarith : cos (π * u) = -1)
  have h1 : (2 * k + 1 : ℝ) = u := mul_left_cancel₀ pi_ne_zero (by linarith)
  have h2 : ((-1 : ℤ) : ℝ) < 2 * k + 1 ∧ (2 * k + 1 : ℝ) < ((1 : ℤ) : ℝ) := by
    push_cast; rw [h1]; exact hu
  have h3 : -1 < 2 * k + 1 ∧ 2 * k + 1 < 1 := by exact_mod_cast h2
  omega

/-- An angle between `-π` and `π` is determined by its cosine and its sine. -/
theorem eq_of_cos_sin {a b : ℝ} (ha : a ∈ Icc (-π) π) (hb : b ∈ Ioo (-π) π) (hc : cos a = cos b)
    (hs : sin a = sin b) : a = b := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  have hπ := pi_pos
  have h1 : (k : ℝ) < 1 := by nlinarith [ha.2, hb.1]
  have h2 : (-1 : ℝ) < k := by nlinarith [ha.1, hb.2]
  have h3 : k < 1 := by exact_mod_cast h1
  have h4 : -1 < k := by exact_mod_cast h2
  obtain rfl : k = 0 := by omega
  simp at hk
  linarith

/-- The outer map is injective on the ideal triangle. -/
theorem outer_injOn {x y : idealTriangle} (h : outer (toSimplex x) = outer (toSimplex y)) :
    x = y := by
  have h0 : outX x.1 = outX y.1 := congrArg (fun z : Disc => z.val 0) h
  have h1 : outY x.1 = outY y.1 := congrArg (fun z : Disc => z.val 1) h
  have hx := one_add_cos_pos (turn_mem x)
  have hy := one_add_cos_pos (turn_mem y)
  obtain ⟨sx, -⟩ := radiusAt_mem x.2.1
  obtain ⟨sy, -⟩ := radiusAt_mem y.2.1
  have qx := out_sq x.1 1
  have qy := out_sq y.1 1
  rw [h0, h1, qy] at qx
  have e : (1 + cos (π * turn x.1)) * radiusAt x.1 = (1 + cos (π * turn y.1)) * radiusAt y.1 := by
    unfold outX at h0; linarith
  have hs : radiusAt x.1 = radiusAt y.1 := mul_left_cancel₀ (mul_pos hy (by linarith)).ne'
    (by linear_combination (-1 / 2 : ℝ) * qx - radiusAt x.1 * e)
  have hcos : cos (π * turn x.1) = cos (π * turn y.1) := by
    rw [hs] at e
    linarith [mul_right_cancel₀ (by linarith : radiusAt y.1 ≠ 0) e]
  have hsin : sin (π * turn x.1) = sin (π * turn y.1) := by
    unfold outY at h1
    rw [hs] at h1
    exact mul_right_cancel₀ (by linarith) h1
  have hm : ∀ z : idealTriangle, π * turn z.1 ∈ Ioo (-π) π := fun z => by
    obtain ⟨l, r⟩ := turn_mem z
    constructor <;> nlinarith [pi_pos]
  have ht : turn x.1 = turn y.1 :=
    mul_left_cancel₀ pi_ne_zero (eq_of_cos_sin (Ioo_subset_Icc_self (hm x)) (hm y) hcos hsin)
  obtain ⟨a0, a1, a2, as, c0, -, c2⟩ := idealTriangle_facts x
  obtain ⟨b0, b1, b2, bs, d0, -, d2⟩ := idealTriangle_facts y
  have hden : ∀ z : idealTriangle, 0 < z.1 0 * z.1 2 + z.1 1 := fun z => by
    obtain ⟨z0, z1, z2, zs, w0, -, w2⟩ := idealTriangle_facts z
    rcases z1.eq_or_lt with e1 | e1
    · have := mul_pos (by linarith : 0 < z.1 0) (by linarith : 0 < z.1 2)
      linarith
    · have := mul_nonneg z0 z2
      linarith
  have hg : x.1 0 * x.1 2 * y.1 1 = y.1 0 * y.1 2 * x.1 1 := by
    unfold radiusAt near at hs
    have := hden x
    have := hden y
    field_simp at hs
    linarith
  unfold turn at ht
  have hd : x.1 0 = y.1 0 := by
    rcases lt_trichotomy (x.1 0) (y.1 0) with hlt | heq | hlt
    · exfalso
      have p1 : x.1 0 * x.1 2 < y.1 0 * y.1 2 := by nlinarith
      have p2 : y.1 1 < x.1 1 := by linarith
      nlinarith [mul_nonneg a0 a2]
    · exact heq
    · exfalso
      have p1 : y.1 0 * y.1 2 < x.1 0 * x.1 2 := by nlinarith
      have p2 : x.1 1 < y.1 1 := by linarith
      nlinarith [mul_nonneg b0 b2]
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · exact hd
  · change x.1 1 = y.1 1; linarith
  · change x.1 2 = y.1 2; linarith

/-- An inner value that is an outer value lies on the inner circle, at glued points. -/
theorem glued_of_inner_eq_outer (x y : idealTriangle)
    (h : inner (toSimplex x) = outer (toSimplex y)) :
    x.1 2 = 0 ∧ y.1 1 = 0 ∧ y.1 2 = x.1 1 ∧ y.1 0 = x.1 0 := by
  obtain ⟨a0, a1, a2, as, c0, c1, c2⟩ := idealTriangle_facts x
  obtain ⟨b0, b1, b2, bs, d0, d1, d2⟩ := idealTriangle_facts y
  have h0 : 3 / 4 * FoldedDisc.foldX x.1 - 1 / 4 = outX y.1 :=
    congrArg (fun z : Disc => z.val 0) h
  have h1 : 3 / 4 * FoldedDisc.foldY x.1 = outY y.1 := congrArg (fun z : Disc => z.val 1) h
  obtain ⟨hs, -⟩ := radiusAt_mem y.2.1
  have hy := one_add_cos_pos (turn_mem y)
  have q := out_sq y.1 (1 / 4)
  rw [← h0, ← h1] at q
  have qx := FoldedDisc.foldX_sq_add_foldY_sq x.1
  have hle : (x.1 0 + x.1 1) ^ 2 ≤ 1 := by nlinarith
  have hnn := mul_nonneg (mul_nonneg hy.le (by linarith : (0 : ℝ) ≤ radiusAt y.1))
    (by linarith : (0 : ℝ) ≤ radiusAt y.1 - 3 / 4)
  have hz : (1 + cos (π * turn y.1)) * radiusAt y.1 * (radiusAt y.1 - 3 / 4) = 0 := by nlinarith
  have hs' : radiusAt y.1 = 3 / 4 := by
    rcases mul_eq_zero.1 hz with e | e
    · exact absurd e (mul_pos hy (by linarith)).ne'
    · linarith
  have hr : x.1 0 + x.1 1 = 1 := by
    rw [hs'] at q
    nlinarith
  have hy1 : y.1 1 = 0 := by
    have hn : y.1 0 * y.1 2 / (y.1 0 * y.1 2 + y.1 1) = 1 := by
      change near y.1 = 1
      unfold radiusAt at hs'
      linarith
    have hd : y.1 0 * y.1 2 + y.1 1 ≠ 0 := fun e => by rw [e, div_zero] at hn; linarith
    rw [div_eq_one_iff_eq hd] at hn
    linarith
  unfold outX at h0
  unfold outY at h1
  rw [hs'] at h0 h1
  unfold FoldedDisc.foldX at h0
  unfold FoldedDisc.foldY at h1
  rw [hr] at h0 h1
  have hm : π * turn y.1 ∈ Ioo (-π) π := by
    obtain ⟨l, r⟩ := turn_mem y
    constructor <;> nlinarith [pi_pos]
  have hang := eq_of_cos_sin (FoldedDisc.ang_mem x.2.1) hm (by linarith) (by linarith)
  unfold FoldedDisc.ang turn at hang
  rw [hr, div_one] at hang
  have := mul_left_cancel₀ pi_ne_zero hang
  exact ⟨by linarith, hy1, by linarith, by linarith⟩

/-- Glued points of the inner circle have the same values. -/
theorem inner_eq_outer_of_glued (x y : idealTriangle) (e2 : x.1 2 = 0) (e1 : y.1 1 = 0)
    (e3 : y.1 2 = x.1 1) (e4 : y.1 0 = x.1 0) : inner (toSimplex x) = outer (toSimplex y) := by
  obtain ⟨a0, a1, a2, as, c0, c1, c2⟩ := idealTriangle_facts x
  have hr : x.1 0 + x.1 1 = 1 := by linarith
  have hd : 0 < y.1 0 * y.1 2 :=
    mul_pos (by linarith) (by linarith)
  have hs' : radiusAt y.1 = 3 / 4 := by
    unfold radiusAt near
    rw [e1, add_zero, div_self hd.ne']
    norm_num
  have ha : FoldedDisc.ang x.1 = π * turn y.1 := by
    unfold FoldedDisc.ang turn
    rw [hr, div_one, e3, e4]
    congr 1
    linarith
  refine ext_coords ?_ ?_
  · show 3 / 4 * FoldedDisc.foldX x.1 - 1 / 4 = outX y.1
    unfold FoldedDisc.foldX outX
    rw [ha, hs', hr]
    ring
  · show 3 / 4 * FoldedDisc.foldY x.1 = outY y.1
    unfold FoldedDisc.foldY outY
    rw [ha, hs', hr]
    ring

/-- An inner and an outer value agree exactly at glued points of the inner circle. -/
theorem inner_eq_outer_iff (x y : idealTriangle) : inner (toSimplex x) = outer (toSimplex y) ↔
    x.1 2 = 0 ∧ y.1 1 = 0 ∧ y.1 2 = x.1 1 ∧ y.1 0 = x.1 0 :=
  ⟨glued_of_inner_eq_outer x y, fun ⟨e2, e1, e3, e4⟩ => inner_eq_outer_of_glued x y e2 e1 e3 e4⟩

/-- Points outside the inner disc are `(-1, 0)` plus a vector given by radius and angle. -/
theorem exists_polar {y : Disc} (h : 9 / 16 < (y.val 0 + 1 / 4) ^ 2 + y.val 1 ^ 2) :
    ∃ s ∈ Ioc (3 / 4 : ℝ) 1, ∃ u ∈ Ioo (-1 : ℝ) 1,
      y.val 0 = (1 + cos (π * u)) * s - 1 ∧ y.val 1 = sin (π * u) * s := by
  have hle := sq_add_sq_le y
  have hpos : 0 < y.val 0 + 1 := by nlinarith
  set s := ((y.val 0 + 1) ^ 2 + y.val 1 ^ 2) / (2 * (y.val 0 + 1)) with hs
  have hs' : 2 * (y.val 0 + 1) * s = (y.val 0 + 1) ^ 2 + y.val 1 ^ 2 := by
    rw [hs]; field_simp
  have h34 : 3 / 4 < s := by nlinarith
  have h1 : s ≤ 1 := by nlinarith
  let z : ℂ := ⟨(y.val 0 + 1) / s - 1, y.val 1 / s⟩
  have hn : Complex.normSq z = 1 := by
    rw [Complex.normSq_apply]
    simp only [z]
    have : s ≠ 0 := by linarith
    field_simp
    nlinarith
  have hn' : ‖z‖ = 1 := by rw [Complex.norm_def, hn, Real.sqrt_one]
  have hz0 : z ≠ 0 := fun e => by simp [e] at hn'
  have hc := Complex.cos_arg hz0
  have hsn := Complex.sin_arg z
  rw [hn', div_one] at hc hsn
  have hmem := Complex.arg_mem_Ioc z
  have hne : Complex.arg z ≠ π := fun e => by
    have := (Complex.arg_eq_pi_iff.1 e).2
    simp only [z, div_eq_zero_iff] at this
    have e1 : y.val 1 = 0 := this.resolve_right (by linarith)
    have hre := (Complex.arg_eq_pi_iff.1 e).1
    have : (y.val 0 + 1) / s = 2 := by
      rw [hs, e1]
      field_simp
      ring
    simp only [z, this] at hre
    linarith
  refine ⟨s, ⟨h34, h1⟩, Complex.arg z / π, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ pi_pos]; linarith [hmem.1]
  · rw [div_lt_one pi_pos]; exact lt_of_le_of_ne hmem.2 hne
  · rw [mul_div_cancel₀ _ pi_ne_zero, hc]
    simp only [z]
    field_simp
    ring
  · rw [mul_div_cancel₀ _ pi_ne_zero, hsn]
    simp only [z]
    field_simp

/-- Every point outside the inner disc is a value of the outer map. -/
theorem exists_outer_eq {y : Disc} (h : 9 / 16 < (y.val 0 + 1 / 4) ^ 2 + y.val 1 ^ 2) :
    ∃ x, outer x = y := by
  obtain ⟨s, ⟨hs0, hs1⟩, u, ⟨hu0, hu1⟩, e0, e1⟩ := exists_polar h
  set g := 4 * (1 - s) with hg
  let φ : ℝ → ℝ := fun t => (1 - g) * ((1 - t - u) / 2 * ((1 - t + u) / 2)) - g * t
  have habs : |u| < 1 := abs_lt.2 ⟨hu0, hu1⟩
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := intermediate_value_Icc' (f := φ) (a := 0) (b := 1 - |u|)
    (by linarith) (by fun_prop) (show (0 : ℝ) ∈ Icc (φ (1 - |u|)) (φ 0) by
      constructor
      · rcases abs_cases u with ⟨e, -⟩ | ⟨e, -⟩ <;> simp only [φ, e] <;> ring_nf <;> nlinarith
      · simp only [φ]; nlinarith [mul_pos (by linarith : 0 < 1 - u) (by linarith : 0 < 1 + u)])
  have hu := abs_le.1 (le_of_eq (rfl : |u| = |u|))
  have hmem : (![(1 - t - u) / 2, t, (1 - t + u) / 2] : Fin 3 → ℝ) ∈ stdSimplex ℝ (Fin 3) := by
    refine ⟨fun i => ?_, by rw [Fin.sum_univ_three]; simp; ring⟩
    fin_cases i <;> simp <;> linarith
  have hd : 0 < (1 - t - u) / 2 * ((1 - t + u) / 2) + t := by
    rcases ht0.eq_or_lt with e | e
    · subst e
      nlinarith
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (1 - t - u) / 2)
        (by linarith : (0 : ℝ) ≤ (1 - t + u) / 2)]
  have hrad : radiusAt ![(1 - t - u) / 2, t, (1 - t + u) / 2] = s := by
    unfold radiusAt near
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [φ] at ht
    rw [show (1 - t - u) / 2 * ((1 - t + u) / 2) / ((1 - t - u) / 2 * ((1 - t + u) / 2) + t) = g by
      rw [div_eq_iff hd.ne']; linarith, hg]
    ring
  have hturn : turn ![(1 - t - u) / 2, t, (1 - t + u) / 2] = u := by
    simp [turn]; ring
  exact ⟨⟨_, hmem⟩, ext_coords (by simp [outer, outX, hrad, hturn, e0])
    (by simp [outer, outY, hrad, hturn, e1])⟩

end MarkedSurface.DigonModel
