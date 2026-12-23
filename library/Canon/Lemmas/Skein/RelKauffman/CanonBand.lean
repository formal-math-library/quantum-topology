/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.BaseDefs

/-!
# The standard band: smoothness, zones and bounds

Shared lemmas on the standard band `Skein.RelKauffmanCylinder.canonBand` of the base of the
induction and on the functions it is made of.

## Main results

* `slabStep_pos`, `slabLevel_add_le`, `slabLevel_add_lt`: the slabs of different framed points
  are three steps apart, and all lie between the heights `1/2` and `11/16`.
* `radLow_of_le`, `radLow_of_ge`, `straighten_of_le`, `straighten_of_ge`, `straighten_of_mem`,
  `canonHeight_of_le`, `canonHeight_of_ge`, `canonHeight_of_mem`: the values on the zones.
* `half_le_canonHeight`, `canonHeight_lt`, `strictMonoOn_canonHeight`, `hasDerivAt_canonHeight`,
  `canonHeight_lt_canonHeight`: bounds and monotonicity of the height.
* `contDiff_canonBand_comp`, `contDiff_canonBand`, `contDiff_canonBand_family`,
  `contDiff_modelArcs`, `contDiff_modelArcs_family`: smoothness, jointly in a parameter of the
  twist angle.
* `canonBand_of_le`, `canonBand_of_ge`, `canonBand_of_mem`, `canonBand_core`,
  `canonBand_eq_collar_of_le`, `canonBand_eq_collar_of_ge`: the band on its zones.
* `canonBand_start`, `canonBand_finish`, `modelArcs_zero`, `modelArcs_one`: the two ends are the
  standard framed points.
* `canonBand_sq_add_sq_of_le`, `canonBand_sq_add_sq_of_ge`, `canonBand_sq_add_sq_lt`,
  `canonBand_core_sq_add_sq_lt`: the distance from the axis.
* `canonBand_mem_cyl`, `canonBand_mem_interior_cyl`, `canonBand_mem_regionBoundary_iff`,
  `modelArcs_mem_cyl`, `modelArcs_mem_regionBoundary_iff`: the band lies in the cylinder and
  meets its boundary exactly in its two ends.
* `injOn_canonBand_snd`: the cross-sections of the band are embedded.
* `canonBand_entry_eq_collar`, `canonBand_exit_eq_collar`, `vertProj_canonBand_entry`,
  `vertProj_canonBand_exit`: the two ends of the band in the distance from the lateral surface.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3)

/-! ### The slabs -/

/-- The thickness of the slabs is positive. -/
theorem slabStep_pos (n : ℕ) : 0 < slabStep n := by
  unfold slabStep
  positivity

/-- The thickness of the slabs of `n` arcs times `n + 1` is `1/32`. -/
theorem add_one_mul_slabStep (n : ℕ) : ((n : ℝ) + 1) * slabStep n = 1 / 32 := by
  unfold slabStep
  field_simp

/-- The thickness of the slabs is at most `1/32`. -/
theorem slabStep_le (n : ℕ) : slabStep n ≤ 1 / 32 := by
  have h := add_one_mul_slabStep n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [slabStep_pos n]

/-- The bottoms of the slabs of different framed points are at least three steps apart. -/
theorem slabLevel_add_le {g g' : ℕ} (n : ℕ) (h : g < g') :
    slabLevel n g + 3 * slabStep n ≤ slabLevel n g' := by
  have h' : (g : ℝ) + 1 ≤ g' := by exact_mod_cast h
  unfold slabLevel
  nlinarith [slabStep_pos n]

/-- The slabs of different framed points are disjoint. -/
theorem slabLevel_add_slabStep_lt {g g' : ℕ} (n : ℕ) (h : g < g') :
    slabLevel n g + slabStep n < slabLevel n g' := by
  linarith [slabLevel_add_le n h, slabStep_pos n]

/-- The slabs lie above the height `1/2`. -/
theorem half_lt_slabLevel (n g : ℕ) : 1 / 2 < slabLevel n g := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  unfold slabLevel
  nlinarith [slabStep_pos n]

/-- The slabs of the `2n` framed points, with margins of two steps, lie below the height
`11/16`. -/
theorem slabLevel_add_lt {n g : ℕ} (hg : g < 2 * n) : slabLevel n g + 3 * slabStep n < 11 / 16 := by
  have h' : (g : ℝ) + 1 ≤ 2 * n := by exact_mod_cast hg
  have h := add_one_mul_slabStep n
  unfold slabLevel
  nlinarith [slabStep_pos n]

/-! ### The radius near the smaller framed point -/

/-- The radius of the core near the smaller framed point is a smooth function. -/
theorem contDiff_radLow : ContDiff ℝ ∞ radLow := by
  have h : ContDiff ℝ ∞ fun τ : ℝ => Real.smoothTransition (8 * τ - 2) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  unfold radLow
  fun_prop

/-- Up to `τ = 1/4` the radius is `5/8 - τ`. -/
theorem radLow_of_le {τ : ℝ} (h : τ ≤ 1 / 4) : radLow τ = 5 / 8 - τ := by
  rw [radLow, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]

/-- From `τ = 3/8` on the radius is `0`. -/
theorem radLow_of_ge {τ : ℝ} (h : 3 / 8 ≤ τ) : radLow τ = 0 := by
  rw [radLow, Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero]

/-- The radius is nonnegative. -/
theorem radLow_nonneg (τ : ℝ) : 0 ≤ radLow τ := by
  rcases le_total τ (5 / 8) with h | h
  · exact mul_nonneg (by linarith) (sub_nonneg.2 (Real.smoothTransition.le_one _))
  · rw [radLow_of_ge (by linarith)]

/-- The radius is at most `5/8 - τ`, as long as this is nonnegative. -/
theorem radLow_le {τ : ℝ} (h : τ ≤ 5 / 8) : radLow τ ≤ 5 / 8 - τ :=
  mul_le_of_le_one_right (by linarith)
    (by linarith [Real.smoothTransition.nonneg (8 * τ - 2)])

/-- Before `τ = 3/8` the radius is positive. -/
theorem radLow_pos {τ : ℝ} (h : τ < 3 / 8) : 0 < radLow τ :=
  mul_pos (by linarith)
    (sub_pos.2 (Real.smoothTransition.lt_one_of_lt_one (by linarith)))

/-- The two radii of the core of the standard band add up to less than `5/8` strictly between
the two ends of the inner part. -/
theorem radLow_add_radLow_lt {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    radLow τ + radLow (1 - τ) < 5 / 8 := by
  rcases le_total τ (1 / 2) with h | h
  · rw [radLow_of_ge (τ := 1 - τ) (by linarith)]
    linarith [radLow_le (τ := τ) (by linarith)]
  · rw [radLow_of_ge (τ := τ) (by linarith)]
    linarith [radLow_le (τ := 1 - τ) (by linarith)]

/-- The two radii of the core of the standard band add up to at most `9/16` for `τ` in
`[1/16, 15/16]`. -/
theorem radLow_add_radLow_le {τ : ℝ} (h0 : 1 / 16 ≤ τ) (h1 : τ ≤ 15 / 16) :
    radLow τ + radLow (1 - τ) ≤ 9 / 16 := by
  rcases le_total τ (1 / 2) with h | h
  · rw [radLow_of_ge (τ := 1 - τ) (by linarith)]
    linarith [radLow_le (τ := τ) (by linarith)]
  · rw [radLow_of_ge (τ := τ) (by linarith)]
    linarith [radLow_le (τ := 1 - τ) (by linarith)]

/-- One of the two radii of the core of the standard band vanishes. -/
theorem radLow_mul_radLow (τ : ℝ) : radLow τ * radLow (1 - τ) = 0 := by
  rcases le_total τ (1 / 2) with h | h
  · rw [radLow_of_ge (τ := 1 - τ) (by linarith), mul_zero]
  · rw [radLow_of_ge (τ := τ) (by linarith), zero_mul]

/-! ### The straightening function -/

/-- The straightening function is smooth. -/
theorem contDiff_straighten : ContDiff ℝ ∞ straighten := by
  have h1 : ContDiff ℝ ∞ fun τ : ℝ => Real.smoothTransition (16 * τ - 1) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun τ : ℝ => Real.smoothTransition (16 * (1 - τ) - 1) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  unfold straighten
  fun_prop

/-- Up to `τ = 1/16` the cross-sections are arcs of circles. -/
theorem straighten_of_le {τ : ℝ} (h : τ ≤ 1 / 16) : straighten τ = 0 := by
  rw [straighten, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- From `τ = 15/16` on the cross-sections are arcs of circles. -/
theorem straighten_of_ge {τ : ℝ} (h : 15 / 16 ≤ τ) : straighten τ = 0 := by
  rw [straighten, Real.smoothTransition.zero_of_nonpos (x := 16 * (1 - τ) - 1) (by linarith),
    mul_zero]

/-- For `τ` in `[1/8, 7/8]` the cross-sections are straight segments. -/
theorem straighten_of_mem {τ : ℝ} (h0 : 1 / 8 ≤ τ) (h1 : τ ≤ 7 / 8) : straighten τ = 1 := by
  rw [straighten, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The straightening function is nonnegative. -/
theorem straighten_nonneg (τ : ℝ) : 0 ≤ straighten τ :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The straightening function is at most `1`. -/
theorem straighten_le_one (τ : ℝ) : straighten τ ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- The straightening function is symmetric about `τ = 1/2`. -/
theorem straighten_one_sub (τ : ℝ) : straighten (1 - τ) = straighten τ := by
  rw [straighten, straighten, mul_comm]
  congr 2
  ring

/-! ### The height of the standard band -/

/-- The height of the standard band is a smooth function. -/
theorem contDiff_canonHeight (n g : ℕ) : ContDiff ℝ ∞ (canonHeight n g) := by
  have h1 : ContDiff ℝ ∞ fun τ : ℝ => Real.smoothTransition (32 * τ + 2) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun τ : ℝ => Real.smoothTransition (32 * (1 - τ) + 2) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  unfold canonHeight
  fun_prop

/-- Up to `τ = -1/16` the standard band is at the height `1/2`. -/
theorem canonHeight_of_le (n g : ℕ) {τ : ℝ} (h : τ ≤ -(1 / 16)) : canonHeight n g τ = 1 / 2 := by
  rw [canonHeight, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, mul_zero,
    add_zero]

/-- From `τ = 17/16` on the standard band is at the height `1/2`. -/
theorem canonHeight_of_ge (n g : ℕ) {τ : ℝ} (h : 17 / 16 ≤ τ) : canonHeight n g τ = 1 / 2 := by
  rw [canonHeight, Real.smoothTransition.zero_of_nonpos (x := 32 * (1 - τ) + 2) (by linarith),
    mul_zero, mul_zero, add_zero]

/-- For `τ` in `[-1/32, 33/32]` the height of the standard band is affine, of slope
`slabStep n`. -/
theorem canonHeight_of_mem (n g : ℕ) {τ : ℝ} (h1 : -(1 / 32) ≤ τ) (h2 : τ ≤ 33 / 32) :
    canonHeight n g τ = slabLevel n g + slabStep n * τ := by
  rw [canonHeight, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The factor of the height which is cut off is positive where the cut-off does not vanish. -/
theorem slabLevel_sub_add_pos (n g : ℕ) {τ : ℝ} (h : -(1 / 16) ≤ τ) :
    0 < slabLevel n g - 1 / 2 + slabStep n * τ := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  unfold slabLevel
  nlinarith [slabStep_pos n]

/-- The standard band lies at the height `1/2` or above. -/
theorem half_le_canonHeight (n g : ℕ) (τ : ℝ) : 1 / 2 ≤ canonHeight n g τ := by
  rcases le_total τ (-(1 / 16)) with h | h
  · rw [canonHeight_of_le n g h]
  · have := mul_nonneg (slabLevel_sub_add_pos n g h).le
      (mul_nonneg (Real.smoothTransition.nonneg (32 * τ + 2))
        (Real.smoothTransition.nonneg (32 * (1 - τ) + 2)))
    unfold canonHeight
    linarith

/-- The standard bands of the `2n` framed points lie below the height `11/16`. -/
theorem canonHeight_lt_eleven_sixteenths {n g : ℕ} (hg : g < 2 * n) (τ : ℝ) :
    canonHeight n g τ < 11 / 16 := by
  rcases le_total τ (-(1 / 16)) with h | h
  · rw [canonHeight_of_le n g h]
    norm_num
  rcases le_total (17 / 16) τ with h' | h'
  · rw [canonHeight_of_ge n g h']
    norm_num
  · have h0 := slabLevel_sub_add_pos n g h
    have h1 : (slabLevel n g - 1 / 2 + slabStep n * τ) *
        (Real.smoothTransition (32 * τ + 2) * Real.smoothTransition (32 * (1 - τ) + 2)) ≤
        slabLevel n g - 1 / 2 + slabStep n * τ :=
      mul_le_of_le_one_right h0.le (mul_le_one₀ (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _))
    have h2 := slabLevel_add_lt hg
    unfold canonHeight
    nlinarith [slabStep_pos n]

/-- The standard bands of the `2n` framed points lie below the height `7/8`. -/
theorem canonHeight_lt {n g : ℕ} (hg : g < 2 * n) (τ : ℝ) : canonHeight n g τ < 7 / 8 :=
  (canonHeight_lt_eleven_sixteenths hg τ).trans (by norm_num)

/-- The height of the standard band is strictly increasing for `τ` in `[-1/32, 33/32]`. -/
theorem strictMonoOn_canonHeight (n g : ℕ) :
    StrictMonoOn (canonHeight n g) (Icc (-(1 / 32)) (33 / 32)) := by
  intro τ hτ τ' hτ' h
  rw [canonHeight_of_mem n g hτ.1 hτ.2, canonHeight_of_mem n g hτ'.1 hτ'.2]
  nlinarith [slabStep_pos n]

/-- Inside `[-1/32, 33/32]` the derivative of the height of the standard band is
`slabStep n`. -/
theorem hasDerivAt_canonHeight (n g : ℕ) {τ : ℝ} (h0 : -(1 / 32) < τ) (h1 : τ < 33 / 32) :
    HasDerivAt (canonHeight n g) (slabStep n) τ := by
  have h : HasDerivAt (fun x : ℝ => slabLevel n g + slabStep n * x) (slabStep n) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (slabStep n)).const_add (slabLevel n g)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h0 h1] with x hx
  exact canonHeight_of_mem n g hx.1.le hx.2.le

/-- The monotone parts of the standard bands of different framed points have disjoint ranges of
heights, in the order of the framed points. -/
theorem canonHeight_lt_canonHeight {g g' : ℕ} (n : ℕ) (h : g < g') {τ τ' : ℝ}
    (hτ : τ ∈ Icc (-(1 / 32) : ℝ) (33 / 32)) (hτ' : τ' ∈ Icc (-(1 / 32) : ℝ) (33 / 32)) :
    canonHeight n g τ < canonHeight n g' τ' := by
  rw [canonHeight_of_mem n g hτ.1 hτ.2, canonHeight_of_mem n g' hτ'.1 hτ'.2]
  have h1 := slabLevel_add_le n h
  nlinarith [slabStep_pos n, hτ.2, hτ'.1]

/-! ### The coordinate at the ends and the twist angles -/

/-- The coordinate along the standard band near the smaller framed point. -/
theorem endCoord_of_pos {lo : Prop} [Decidable lo] (h : lo) (d : ℝ) :
    endCoord lo d = d - 3 / 8 :=
  if_pos h

/-- The coordinate along the standard band near the larger framed point. -/
theorem endCoord_of_neg {lo : Prop} [Decidable lo] (h : ¬lo) (d : ℝ) :
    endCoord lo d = 11 / 8 - d :=
  if_neg h

/-- The standard twist angle is a smooth function. -/
theorem contDiff_canonTwist (θa θb : ℝ) (k : ℤ) : ContDiff ℝ ∞ (canonTwist θa θb k) :=
  (isTwistAngle_canonTwist θa θb k).1

/-- The standard twist angle vanishes up to `τ = 3/8`. -/
theorem canonTwist_of_le (θa θb : ℝ) (k : ℤ) {τ : ℝ} (h : τ ≤ 3 / 8) :
    canonTwist θa θb k τ = 0 := by
  rw [canonTwist, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- From `τ = 5/8` on the standard twist angle is the angle between the directions of the two
framed points, with `k` full turns. -/
theorem canonTwist_of_ge (θa θb : ℝ) (k : ℤ) {τ : ℝ} (h : 5 / 8 ≤ τ) :
    canonTwist θa θb k τ = θb - θa + Real.pi + 2 * Real.pi * k := by
  rw [canonTwist, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-! ### The standard band -/

variable {θa θb w : ℝ} {n g : ℕ} {γ : ℝ → ℝ}

/-- The height of a point of the standard band. -/
@[simp]
theorem canonBand_apply_two (θa θb w : ℝ) (n g : ℕ) (γ : ℝ → ℝ) (p : ℝ × ℝ) :
    canonBand θa θb w n g γ p 2 = canonHeight n g p.1 := by
  simp [canonBand]

/-- The standard band depends on the twist angle through its value at the coordinate along the
band only. -/
theorem canonBand_congr {γ' : ℝ → ℝ} {τ : ℝ} (h : γ τ = γ' τ) (t : ℝ) :
    canonBand θa θb w n g γ (τ, t) = canonBand θa θb w n g γ' (τ, t) := by
  simp only [canonBand, h]

/-- The standard band is smooth in every smooth parameter of the twist angle, jointly with
smooth coordinates along and across the band. -/
theorem contDiff_canonBand_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (θa θb w : ℝ) (n g : ℕ) {Γ : X → ℝ → ℝ} {τ t : X → ℝ}
    (hΓ : ContDiff ℝ ∞ fun q : X × ℝ => Γ q.1 q.2) (hτ : ContDiff ℝ ∞ τ)
    (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun x => canonBand θa θb w n g (Γ x) (τ x, t x) := by
  have hR : ContDiff ℝ ∞ fun x => radLow (τ x) := contDiff_radLow.comp hτ
  have hR' : ContDiff ℝ ∞ fun x => radLow (1 - τ x) :=
    contDiff_radLow.comp (contDiff_const.sub hτ)
  have hM : ContDiff ℝ ∞ fun x => straighten (τ x) := contDiff_straighten.comp hτ
  have hH : ContDiff ℝ ∞ fun x => canonHeight n g (τ x) := (contDiff_canonHeight n g).comp hτ
  have hG : ContDiff ℝ ∞ fun x => Γ x (τ x) := hΓ.comp (contDiff_id.prodMk hτ)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simp only [canonBand, Fin.zero_eta, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_zero]
    fun_prop
  · simp only [canonBand, Fin.mk_one, Fin.isValue, PiLp.toLp_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    fun_prop
  · simpa using hH

/-- The standard band with a smooth twist angle is a smooth map. -/
theorem contDiff_canonBand (θa θb w : ℝ) (n g : ℕ) (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (canonBand θa θb w n g γ) :=
  contDiff_canonBand_comp (X := ℝ × ℝ) θa θb w n g (Γ := fun _ => γ) (hγ.comp contDiff_snd)
    contDiff_fst contDiff_snd

/-- The standard bands of a smooth family of twist angles form a smooth family. -/
theorem contDiff_canonBand_family (θa θb w : ℝ) (n g : ℕ) {Γ : ℝ → ℝ → ℝ}
    (hΓ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 q.2) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => canonBand θa θb w n g (Γ q.1) q.2 :=
  contDiff_canonBand_comp (X := ℝ × ℝ × ℝ) θa θb w n g (Γ := fun q => Γ q.1)
    (hΓ.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
    (contDiff_fst.comp contDiff_snd) (contDiff_snd.comp contDiff_snd)

/-- Up to `τ = 1/16` the standard band is the radial collar of its first framed point, run
through backwards, at the radius `5/8 - τ` and lifted to the height `canonHeight n g τ`. -/
theorem canonBand_of_le {τ : ℝ} (h : τ ≤ 1 / 16) (t : ℝ) :
    canonBand θa θb w n g γ (τ, t) =
      !₂[(5 / 8 - τ) * Real.cos (θa - w * t), (5 / 8 - τ) * Real.sin (θa - w * t),
        canonHeight n g τ] := by
  simp only [canonBand, radLow_of_le (τ := τ) (by linarith),
    radLow_of_ge (τ := 1 - τ) (by linarith), straighten_of_le h]
  congr 2 <;> ring_nf

/-- From `τ = 15/16` on the standard band is the radial collar of its second framed point, at
the radius `τ - 3/8` and lifted to the height `canonHeight n g τ`. -/
theorem canonBand_of_ge {τ : ℝ} (h : 15 / 16 ≤ τ) (t : ℝ) :
    canonBand θa θb w n g γ (τ, t) =
      !₂[(τ - 3 / 8) * Real.cos (θb + w * t), (τ - 3 / 8) * Real.sin (θb + w * t),
        canonHeight n g τ] := by
  simp only [canonBand, radLow_of_ge (τ := τ) (by linarith),
    radLow_of_le (τ := 1 - τ) (by linarith), straighten_of_ge h]
  congr 2 <;> ring_nf

/-- For `τ` in `[1/8, 7/8]` the cross-section of the standard band is a horizontal straight
segment of half-length `1/32`, centred on the rays of the two framed points or on the axis. -/
theorem canonBand_of_mem {τ : ℝ} (h0 : 1 / 8 ≤ τ) (h1 : τ ≤ 7 / 8) (t : ℝ) :
    canonBand θa θb w n g γ (τ, t) =
      !₂[radLow τ * Real.cos θa + radLow (1 - τ) * Real.cos θb +
          t * (1 / 32) * Real.sin (θa + γ τ),
        radLow τ * Real.sin θa + radLow (1 - τ) * Real.sin θb -
          t * (1 / 32) * Real.cos (θa + γ τ),
        canonHeight n g τ] := by
  simp only [canonBand, straighten_of_mem h0 h1]
  congr 2 <;> ring_nf

/-- The core of the standard band runs along the rays of the two framed points, whatever the
twist angle and the width are. -/
theorem canonBand_core (θa θb w : ℝ) (n g : ℕ) (γ : ℝ → ℝ) (τ : ℝ) :
    canonBand θa θb w n g γ (τ, 0) =
      !₂[radLow τ * Real.cos θa + radLow (1 - τ) * Real.cos θb,
        radLow τ * Real.sin θa + radLow (1 - τ) * Real.sin θb, canonHeight n g τ] := by
  simp only [canonBand, mul_zero, sub_zero, add_zero, zero_mul]
  congr 2 <;> ring_nf

/-- Up to `τ = -1/16` the standard band is the radial collar of its first framed point, run
through backwards. -/
theorem canonBand_eq_collar_of_le {τ : ℝ} (h : τ ≤ -(1 / 16)) (t : ℝ) :
    canonBand θa θb w n g γ (τ, t) = collar θa w (5 / 8 - τ) (-t) := by
  rw [canonBand_of_le (by linarith), canonHeight_of_le n g h, collar]
  congr 2 <;> ring_nf

/-- From `τ = 17/16` on the standard band is the radial collar of its second framed point. -/
theorem canonBand_eq_collar_of_ge {τ : ℝ} (h : 17 / 16 ≤ τ) (t : ℝ) :
    canonBand θa θb w n g γ (τ, t) = collar θb w (τ - 3 / 8) t := by
  rw [canonBand_of_ge (by linarith), canonHeight_of_ge n g h, collar]

/-- The standard band begins at its first framed point, run through backwards. -/
theorem canonBand_start (θa θb w : ℝ) (n g : ℕ) (γ : ℝ → ℝ) (t : ℝ) :
    canonBand θa θb w n g γ (-(3 / 8), t) = collar θa w 1 (-t) := by
  rw [canonBand_eq_collar_of_le (by norm_num)]
  norm_num

/-- The standard band ends at its second framed point. -/
theorem canonBand_finish (θa θb w : ℝ) (n g : ℕ) (γ : ℝ → ℝ) (t : ℝ) :
    canonBand θa θb w n g γ (11 / 8, t) = collar θb w 1 t := by
  rw [canonBand_eq_collar_of_ge (by norm_num)]
  norm_num

/-- Up to `τ = 1/16` the points of the standard band are at the distance `5/8 - τ` from the
axis. -/
theorem canonBand_sq_add_sq_of_le {τ : ℝ} (h : τ ≤ 1 / 16) (t : ℝ) :
    canonBand θa θb w n g γ (τ, t) 0 ^ 2 + canonBand θa θb w n g γ (τ, t) 1 ^ 2 =
      (5 / 8 - τ) ^ 2 := by
  have hcs := Real.cos_sq_add_sin_sq (θa - w * t)
  rw [canonBand_of_le h]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (5 / 8 - τ) ^ 2 * hcs

/-- From `τ = 15/16` on the points of the standard band are at the distance `τ - 3/8` from the
axis. -/
theorem canonBand_sq_add_sq_of_ge {τ : ℝ} (h : 15 / 16 ≤ τ) (t : ℝ) :
    canonBand θa θb w n g γ (τ, t) 0 ^ 2 + canonBand θa θb w n g γ (τ, t) 1 ^ 2 =
      (τ - 3 / 8) ^ 2 := by
  have hcs := Real.cos_sq_add_sin_sq (θb + w * t)
  rw [canonBand_of_ge h]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (τ - 3 / 8) ^ 2 * hcs

/-- The triangle inequality for three vectors of the plane, in coordinates. -/
theorem add_add_sq_add_sq_le {a₁ b₁ a₂ b₂ a₃ b₃ r₁ r₂ r₃ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hr₃ : 0 ≤ r₃) (h₁ : a₁ ^ 2 + b₁ ^ 2 ≤ r₁ ^ 2) (h₂ : a₂ ^ 2 + b₂ ^ 2 ≤ r₂ ^ 2)
    (h₃ : a₃ ^ 2 + b₃ ^ 2 ≤ r₃ ^ 2) :
    (a₁ + a₂ + a₃) ^ 2 + (b₁ + b₂ + b₃) ^ 2 ≤ (r₁ + r₂ + r₃) ^ 2 := by
  have key : ∀ a b r : ℝ, 0 ≤ r → a ^ 2 + b ^ 2 ≤ r ^ 2 → ‖(⟨a, b⟩ : ℂ)‖ ≤ r := by
    intro a b r hr h
    refine le_of_abs_le (abs_le_of_sq_le_sq ?_ hr)
    rw [Complex.sq_norm, Complex.normSq_mk]
    linarith
  have hz : (⟨a₁, b₁⟩ + ⟨a₂, b₂⟩ + ⟨a₃, b₃⟩ : ℂ) = ⟨a₁ + a₂ + a₃, b₁ + b₂ + b₃⟩ := by
    apply Complex.ext <;> simp
  have hsq : (a₁ + a₂ + a₃) ^ 2 + (b₁ + b₂ + b₃) ^ 2 =
      ‖(⟨a₁ + a₂ + a₃, b₁ + b₂ + b₃⟩ : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]
    ring
  rw [hsq, ← hz]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add₃_le).trans
    (add_le_add (add_le_add (key _ _ _ hr₁ h₁) (key _ _ _ hr₂ h₂)) (key _ _ _ hr₃ h₃))) 2

/-- A convex combination of two unit vectors of the plane has length at most `1`. -/
theorem convex_cos_sq_add_sin_sq_le {M : ℝ} (h0 : 0 ≤ M) (h1 : M ≤ 1) (α β : ℝ) :
    ((1 - M) * Real.cos α + M * Real.cos β) ^ 2 +
      ((1 - M) * Real.sin α + M * Real.sin β) ^ 2 ≤ 1 := by
  have hα := Real.cos_sq_add_sin_sq α
  have hβ := Real.cos_sq_add_sin_sq β
  have hc : Real.cos α * Real.cos β + Real.sin α * Real.sin β ≤ 1 := by
    rw [← Real.cos_sub]
    exact Real.cos_le_one _
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1))
    (sub_nonneg.2 hc)]

/-- For `τ` in `[1/16, 15/16]` the points of the standard band are at a distance less than
`21/32` from the axis. -/
theorem canonBand_sq_add_sq_lt {τ : ℝ} (h0 : 1 / 16 ≤ τ) (h1 : τ ≤ 15 / 16) {t : ℝ}
    (ht : |t| ≤ 1) :
    canonBand θa θb w n g γ (τ, t) 0 ^ 2 + canonBand θa θb w n g γ (τ, t) 1 ^ 2 <
      (21 / 32) ^ 2 := by
  have hM0 := straighten_nonneg τ
  have hM1 := straighten_le_one τ
  have hρ := radLow_nonneg τ
  have hρ' := radLow_nonneg (1 - τ)
  have hsum := radLow_add_radLow_le h0 h1
  have hc : 0 ≤ 1 / 32 * straighten τ := by positivity
  have h₁ : (radLow τ * ((1 - straighten τ) * Real.cos (θa - w * t) +
        straighten τ * Real.cos θa)) ^ 2 +
      (radLow τ * ((1 - straighten τ) * Real.sin (θa - w * t) +
        straighten τ * Real.sin θa)) ^ 2 ≤ radLow τ ^ 2 := by
    have := convex_cos_sq_add_sin_sq_le hM0 hM1 (θa - w * t) θa
    nlinarith [mul_nonneg (sq_nonneg (radLow τ)) (sub_nonneg.2 this)]
  have h₂ : (radLow (1 - τ) * ((1 - straighten τ) * Real.cos (θb + w * t) +
        straighten τ * Real.cos θb)) ^ 2 +
      (radLow (1 - τ) * ((1 - straighten τ) * Real.sin (θb + w * t) +
        straighten τ * Real.sin θb)) ^ 2 ≤ radLow (1 - τ) ^ 2 := by
    have := convex_cos_sq_add_sin_sq_le hM0 hM1 (θb + w * t) θb
    nlinarith [mul_nonneg (sq_nonneg (radLow (1 - τ))) (sub_nonneg.2 this)]
  have h₃ : (t * (1 / 32) * straighten τ * Real.sin (θa + γ τ)) ^ 2 +
      (-(t * (1 / 32) * straighten τ * Real.cos (θa + γ τ))) ^ 2 ≤
        (1 / 32 * straighten τ) ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq (θa + γ τ)
    have ht2 : t ^ 2 ≤ 1 := by
      have := sq_le_sq' (neg_le_of_abs_le ht) (le_of_abs_le ht)
      simpa using this
    have : (t * (1 / 32) * straighten τ * Real.sin (θa + γ τ)) ^ 2 +
        (-(t * (1 / 32) * straighten τ * Real.cos (θa + γ τ))) ^ 2 =
          t ^ 2 * (1 / 32 * straighten τ) ^ 2 := by
      linear_combination (t ^ 2 * (1 / 32 * straighten τ) ^ 2) * hcs
    rw [this]
    exact mul_le_of_le_one_left (sq_nonneg _) ht2
  have h := add_add_sq_add_sq_le hρ hρ' hc h₁ h₂ h₃
  have hx : canonBand θa θb w n g γ (τ, t) 0 =
      radLow τ * ((1 - straighten τ) * Real.cos (θa - w * t) + straighten τ * Real.cos θa) +
        radLow (1 - τ) * ((1 - straighten τ) * Real.cos (θb + w * t) +
          straighten τ * Real.cos θb) +
        t * (1 / 32) * straighten τ * Real.sin (θa + γ τ) := by
    simp [canonBand]
  have hy : canonBand θa θb w n g γ (τ, t) 1 =
      radLow τ * ((1 - straighten τ) * Real.sin (θa - w * t) + straighten τ * Real.sin θa) +
        radLow (1 - τ) * ((1 - straighten τ) * Real.sin (θb + w * t) +
          straighten τ * Real.sin θb) +
        -(t * (1 / 32) * straighten τ * Real.cos (θa + γ τ)) := by
    simp [canonBand, sub_eq_add_neg]
  rw [hx, hy]
  have hle : radLow τ + radLow (1 - τ) + 1 / 32 * straighten τ ≤ 19 / 32 := by linarith
  have h0' : 0 ≤ radLow τ + radLow (1 - τ) + 1 / 32 * straighten τ := by positivity
  nlinarith

/-- Up to `τ = 1/4` the core of the standard band runs along the ray of the first framed point,
at the radius `5/8 - τ`. -/
theorem canonBand_core_of_le {τ : ℝ} (h : τ ≤ 1 / 4) :
    canonBand θa θb w n g γ (τ, 0) =
      !₂[(5 / 8 - τ) * Real.cos θa, (5 / 8 - τ) * Real.sin θa, canonHeight n g τ] := by
  rw [canonBand_core, radLow_of_le h, radLow_of_ge (τ := 1 - τ) (by linarith)]
  simp

/-- From `τ = 3/4` on the core of the standard band runs along the ray of the second framed
point, at the radius `τ - 3/8`. -/
theorem canonBand_core_of_ge {τ : ℝ} (h : 3 / 4 ≤ τ) :
    canonBand θa θb w n g γ (τ, 0) =
      !₂[(τ - 3 / 8) * Real.cos θb, (τ - 3 / 8) * Real.sin θb, canonHeight n g τ] := by
  rw [canonBand_core, radLow_of_ge (τ := τ) (by linarith),
    radLow_of_le (τ := 1 - τ) (by linarith)]
  congr 2 <;> ring_nf

/-- For `τ` in `[3/8, 5/8]` the core of the standard band runs along the axis of the
cylinder. -/
theorem canonBand_core_of_mem {τ : ℝ} (h0 : 3 / 8 ≤ τ) (h1 : τ ≤ 5 / 8) :
    canonBand θa θb w n g γ (τ, 0) = !₂[0, 0, canonHeight n g τ] := by
  rw [canonBand_core, radLow_of_ge h0, radLow_of_ge (τ := 1 - τ) (by linarith)]
  simp

/-- The distance from the axis of a point of the core of the standard band is the sum of the two
radii, one of which vanishes. -/
theorem canonBand_core_sq_add_sq (θa θb w : ℝ) (n g : ℕ) (γ : ℝ → ℝ) (τ : ℝ) :
    canonBand θa θb w n g γ (τ, 0) 0 ^ 2 + canonBand θa θb w n g γ (τ, 0) 1 ^ 2 =
      (radLow τ + radLow (1 - τ)) ^ 2 := by
  have ha := Real.cos_sq_add_sin_sq θa
  have hb := Real.cos_sq_add_sin_sq θb
  have h := radLow_mul_radLow τ
  rw [canonBand_core]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination radLow τ ^ 2 * ha + radLow (1 - τ) ^ 2 * hb +
    (2 * (Real.cos θa * Real.cos θb + Real.sin θa * Real.sin θb) - 2) * h

/-- Strictly between `τ = 0` and `τ = 1` the core of the standard band lies over the open disc
of radius `5/8`. -/
theorem canonBand_core_sq_add_sq_lt {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    canonBand θa θb w n g γ (τ, 0) 0 ^ 2 + canonBand θa θb w n g γ (τ, 0) 1 ^ 2 <
      (5 / 8) ^ 2 := by
  rw [canonBand_core_sq_add_sq]
  have h := radLow_add_radLow_lt h0 h1
  nlinarith [radLow_nonneg τ, radLow_nonneg (1 - τ)]

/-- Strictly between its two ends the standard band is at a distance less than `1` from the
axis. -/
theorem canonBand_sq_add_sq_lt_one {τ : ℝ} (h0 : -(3 / 8) < τ) (h1 : τ < 11 / 8) {t : ℝ}
    (ht : |t| ≤ 1) :
    canonBand θa θb w n g γ (τ, t) 0 ^ 2 + canonBand θa θb w n g γ (τ, t) 1 ^ 2 < 1 := by
  rcases le_total τ (1 / 16) with h | h
  · rw [canonBand_sq_add_sq_of_le h]
    nlinarith
  rcases le_total (15 / 16) τ with h' | h'
  · rw [canonBand_sq_add_sq_of_ge h']
    nlinarith
  · exact (canonBand_sq_add_sq_lt h h' ht).trans (by norm_num)

/-- Strictly between its two ends the standard band of one of the `2n` framed points lies in
the interior of the cylinder. -/
theorem canonBand_mem_interior_cyl (hg : g < 2 * n) {τ : ℝ} (h0 : -(3 / 8) < τ)
    (h1 : τ < 11 / 8) {t : ℝ} (ht : |t| ≤ 1) :
    canonBand θa θb w n g γ (τ, t) ∈ interior cyl := by
  refine mem_interior_cyl (canonBand_sq_add_sq_lt_one h0 h1 ht) ?_ ?_
  · rw [canonBand_apply_two]
    linarith [half_le_canonHeight n g τ]
  · rw [canonBand_apply_two]
    linarith [canonHeight_lt hg τ]

/-- The standard band of one of the `2n` framed points lies in the cylinder. -/
theorem canonBand_mem_cyl (hg : g < 2 * n) {τ : ℝ} (h0 : -(3 / 8) ≤ τ) (h1 : τ ≤ 11 / 8)
    {t : ℝ} (ht : |t| ≤ 1) : canonBand θa θb w n g γ (τ, t) ∈ cyl := by
  rcases h0.eq_or_lt with rfl | h0'
  · rw [canonBand_start]
    exact ⟨by rw [collar_sq_add_sq]; norm_num, by rw [collar_apply_two]; norm_num,
      by rw [collar_apply_two]; norm_num⟩
  rcases h1.eq_or_lt with rfl | h1'
  · rw [canonBand_finish]
    exact ⟨by rw [collar_sq_add_sq]; norm_num, by rw [collar_apply_two]; norm_num,
      by rw [collar_apply_two]; norm_num⟩
  · exact interior_subset (canonBand_mem_interior_cyl hg h0' h1' ht)

/-- A point of the standard band of one of the `2n` framed points lies on the boundary of the
cylinder exactly if it is a point of one of the two ends. -/
theorem canonBand_mem_regionBoundary_iff (hg : g < 2 * n) {τ : ℝ} (h0 : -(3 / 8) ≤ τ)
    (h1 : τ ≤ 11 / 8) {t : ℝ} (ht : |t| ≤ 1) :
    canonBand θa θb w n g γ (τ, t) ∈ regionBoundary 𝓘(ℝ, E3) cyl ↔
      τ = -(3 / 8) ∨ τ = 11 / 8 := by
  rw [mem_regionBoundary_cyl_iff (canonBand_mem_cyl hg h0 h1 ht)]
  constructor
  · intro hni
    by_contra hne
    rw [not_or] at hne
    exact hni (canonBand_mem_interior_cyl hg (lt_of_le_of_ne h0 (Ne.symm hne.1))
      (lt_of_le_of_ne h1 hne.2) ht)
  · rintro (rfl | rfl)
    · rw [canonBand_start]
      exact notMem_interior_cyl (by rw [collar_sq_add_sq]; norm_num)
    · rw [canonBand_finish]
      exact notMem_interior_cyl (by rw [collar_sq_add_sq]; norm_num)

/-! ### The cross-sections of the standard band -/

/-- The first coordinate of a point of the standard band. -/
theorem canonBand_apply_zero (θa θb w : ℝ) (n g : ℕ) (γ : ℝ → ℝ) (τ t : ℝ) :
    canonBand θa θb w n g γ (τ, t) 0 =
      radLow τ * ((1 - straighten τ) * Real.cos (θa - w * t) + straighten τ * Real.cos θa) +
        radLow (1 - τ) * ((1 - straighten τ) * Real.cos (θb + w * t) +
          straighten τ * Real.cos θb) +
        t * (1 / 32) * straighten τ * Real.sin (θa + γ τ) := by
  simp [canonBand]

/-- The second coordinate of a point of the standard band. -/
theorem canonBand_apply_one (θa θb w : ℝ) (n g : ℕ) (γ : ℝ → ℝ) (τ t : ℝ) :
    canonBand θa θb w n g γ (τ, t) 1 =
      radLow τ * ((1 - straighten τ) * Real.sin (θa - w * t) + straighten τ * Real.sin θa) +
        radLow (1 - τ) * ((1 - straighten τ) * Real.sin (θb + w * t) +
          straighten τ * Real.sin θb) -
        t * (1 / 32) * straighten τ * Real.cos (θa + γ τ) := by
  simp [canonBand]

/-- A nonnegative combination of `sin (w t)` and `t`, not both coefficients zero, is strictly
increasing for `t` in `[-1, 1]` when `0 < w < π / 2`. -/
theorem strictMonoOn_sin_add {w c₁ c₂ : ℝ} (hw : 0 < w) (hw' : w < Real.pi / 2) (h₁ : 0 ≤ c₁)
    (h₂ : 0 ≤ c₂) (h : 0 < c₁ + c₂) :
    StrictMonoOn (fun t : ℝ => c₁ * Real.sin (w * t) + c₂ * t) (Icc (-1) 1) := by
  intro t ht t' ht' htt
  have hs : Real.sin (w * t) < Real.sin (w * t') := by
    refine Real.strictMonoOn_sin ⟨?_, ?_⟩ ⟨?_, ?_⟩ (mul_lt_mul_of_pos_left htt hw)
    · nlinarith [ht.1]
    · nlinarith [ht.2]
    · nlinarith [ht'.1]
    · nlinarith [ht'.2]
  simp only
  rcases h₁.eq_or_lt with rfl | h₁'
  · have : 0 < c₂ := by linarith
    nlinarith
  · nlinarith [mul_lt_mul_of_pos_left hs h₁']

/-- The coefficients of the tangential component of a cross-section near the first framed point
do not both vanish. -/
theorem radLow_mul_add_straighten_pos {τ : ℝ} (h : τ ≤ 3 / 8) :
    0 < radLow τ * (1 - straighten τ) + straighten τ * (1 / 32) := by
  rcases lt_or_ge τ (1 / 8) with h' | h'
  · have hρ := radLow_pos (τ := τ) (by linarith)
    have hM0 := straighten_nonneg τ
    have hM1 := straighten_le_one τ
    rcases hM0.eq_or_lt with h0 | h0
    · rw [← h0]
      linarith
    · nlinarith [mul_nonneg hρ.le (sub_nonneg.2 hM1)]
  · rw [straighten_of_mem h' (by linarith)]
    norm_num

/-- **The cross-sections of the standard band are embedded.**  For `0 < w < π / 2` and a twist
angle `γ`, the map `t ↦ canonBand θa θb w n g γ (τ, t)` is injective on `[-1, 1]`, for every
`τ`: the component of the cross-section along the direction of the framed point (for
`τ ≤ 3/8` the first one, for `τ ≥ 5/8` the second one), or along the segment (in between), is
strictly monotone. -/
theorem injOn_canonBand_snd (hw : 0 < w) (hw' : w < Real.pi / 2) (hγ : IsTwistAngle θa θb γ)
    (n g : ℕ) (τ : ℝ) : InjOn (fun t => canonBand θa θb w n g γ (τ, t)) (Icc (-1) 1) := by
  intro t ht t' ht' heq
  have h0 : canonBand θa θb w n g γ (τ, t) 0 = canonBand θa θb w n g γ (τ, t') 0 := by
    simp only at heq
    rw [heq]
  have h1 : canonBand θa θb w n g γ (τ, t) 1 = canonBand θa θb w n g γ (τ, t') 1 := by
    simp only at heq
    rw [heq]
  rw [canonBand_apply_zero, canonBand_apply_zero] at h0
  rw [canonBand_apply_one, canonBand_apply_one] at h1
  rcases le_total τ (3 / 8) with hτ | hτ
  · -- near the first framed point
    have hρ' : radLow (1 - τ) = 0 := radLow_of_ge (by linarith)
    have hγ0 : γ τ = 0 := hγ.2.1 τ hτ
    rw [hρ', hγ0, add_zero] at h0 h1
    have hsin : ∀ x : ℝ, Real.sin (θa - w * x) * Real.cos θa -
        Real.cos (θa - w * x) * Real.sin θa = -Real.sin (w * x) := by
      intro x
      rw [← Real.sin_sub, ← Real.sin_neg]
      congr 1
      ring
    have hcs := Real.cos_sq_add_sin_sq θa
    have hmono := strictMonoOn_sin_add hw hw'
      (mul_nonneg (radLow_nonneg τ) (sub_nonneg.2 (straighten_le_one τ)))
      (mul_nonneg (straighten_nonneg τ) (by norm_num : (0 : ℝ) ≤ 1 / 32))
      (radLow_mul_add_straighten_pos hτ)
    refine hmono.injOn ht ht' ?_
    linear_combination Real.sin θa * h0 - Real.cos θa * h1 +
      radLow τ * (1 - straighten τ) * (hsin t - hsin t') +
      (t' - t) * (1 / 32) * straighten τ * hcs
  rcases le_total τ (5 / 8) with hτ' | hτ'
  · -- on the axis
    have hρ : radLow τ = 0 := radLow_of_ge hτ
    have hρ' : radLow (1 - τ) = 0 := radLow_of_ge (by linarith)
    have hM : straighten τ = 1 := straighten_of_mem (by linarith) (by linarith)
    rw [hρ, hρ', hM] at h0 h1
    have hcs := Real.cos_sq_add_sin_sq (θa + γ τ)
    linear_combination 32 * Real.sin (θa + γ τ) * h0 - 32 * Real.cos (θa + γ τ) * h1 +
      (t' - t) * hcs
  · -- near the second framed point
    have hρ : radLow τ = 0 := radLow_of_ge (by linarith)
    obtain ⟨k, hk⟩ := hγ.2.2
    have hγ1 : θa + γ τ = θb + Real.pi + k * (2 * Real.pi) := by
      rw [hk τ hτ']
      ring
    have hs : Real.sin (θa + γ τ) = -Real.sin θb := by
      rw [hγ1, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]
    have hc : Real.cos (θa + γ τ) = -Real.cos θb := by
      rw [hγ1, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
    rw [hρ, hs] at h0
    rw [hρ, hc] at h1
    have hsin : ∀ x : ℝ, Real.sin (θb + w * x) * Real.cos θb -
        Real.cos (θb + w * x) * Real.sin θb = Real.sin (w * x) := by
      intro x
      rw [← Real.sin_sub]
      congr 1
      ring
    have hcs := Real.cos_sq_add_sin_sq θb
    have hpos : 0 < radLow (1 - τ) * (1 - straighten τ) + straighten τ * (1 / 32) := by
      have := radLow_mul_add_straighten_pos (τ := 1 - τ) (by linarith)
      rwa [straighten_one_sub] at this
    have hmono := strictMonoOn_sin_add hw hw'
      (mul_nonneg (radLow_nonneg (1 - τ)) (sub_nonneg.2 (straighten_le_one τ)))
      (mul_nonneg (straighten_nonneg τ) (by norm_num : (0 : ℝ) ≤ 1 / 32)) hpos
    refine hmono.injOn ht ht' ?_
    linear_combination -Real.sin θb * h0 + Real.cos θb * h1 -
      radLow (1 - τ) * (1 - straighten τ) * (hsin t - hsin t') +
      (t' - t) * (1 / 32) * straighten τ * hcs

/-! ### The two ends of the band at a distance from the lateral surface -/

/-- Up to the distance `5/16` from the lateral surface the standard band is, near its first
framed point, the radial collar of that point, run through backwards. -/
theorem canonBand_entry_eq_collar {d : ℝ} (hd : d ≤ 5 / 16) (t : ℝ) :
    canonBand θa θb w n g γ (d - 3 / 8, t) = collar θa w (1 - d) (-t) := by
  rw [canonBand_eq_collar_of_le (by linarith)]
  ring_nf

/-- Up to the distance `5/16` from the lateral surface the standard band is, near its second
framed point, the radial collar of that point. -/
theorem canonBand_exit_eq_collar {d : ℝ} (hd : d ≤ 5 / 16) (t : ℝ) :
    canonBand θa θb w n g γ (11 / 8 - d, t) = collar θb w (1 - d) t := by
  rw [canonBand_eq_collar_of_ge (by linarith)]
  ring_nf

/-- Up to the distance `5/8` from the lateral surface the core of the standard band lies, seen
from above, on the core of the radial collar of its first framed point. -/
theorem vertProj_canonBand_entry {d : ℝ} (hd : d ≤ 5 / 8) :
    Diagram.vertProj (canonBand θa θb w n g γ (d - 3 / 8, 0)) =
      Diagram.vertProj (collar θa w (1 - d) 0) := by
  rw [canonBand_core_of_le (by linarith)]
  simp only [Diagram.vertProj, collar, mul_zero, add_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  congr 2 <;> ring_nf

/-- Up to the distance `5/8` from the lateral surface the core of the standard band lies, seen
from above, on the core of the radial collar of its second framed point. -/
theorem vertProj_canonBand_exit {d : ℝ} (hd : d ≤ 5 / 8) :
    Diagram.vertProj (canonBand θa θb w n g γ (11 / 8 - d, 0)) =
      Diagram.vertProj (collar θb w (1 - d) 0) := by
  rw [canonBand_core_of_ge (by linarith)]
  simp only [Diagram.vertProj, collar, mul_zero, add_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  congr 2 <;> ring_nf

/-! ### The standard rectangles of a matching -/

section ModelArcs

variable {n : ℕ} (θ : Fin (2 * n) → ℝ) (w : ℝ) (m : Matching n)

/-- The standard rectangle of a pair of a matching begins at the smaller point of the pair, run
through backwards. -/
theorem modelArcs_zero (γ : Fin (2 * n) → ℝ → ℝ) (j : Fin n) (t : ℝ) :
    modelArcs θ w m γ j (0, t) = stdPts θ w (pairLo m j) (-t) := by
  have h : (-(3 / 8) + 7 / 4 * (0 : ℝ)) = -(3 / 8) := by norm_num
  simp only [modelArcs, h]
  exact canonBand_start _ _ _ _ _ _ _

/-- The standard rectangle of a pair of a matching ends at the larger point of the pair. -/
theorem modelArcs_one (γ : Fin (2 * n) → ℝ → ℝ) (j : Fin n) (t : ℝ) :
    modelArcs θ w m γ j (1, t) = stdPts θ w (m.1 (pairLo m j)) t := by
  have h : (-(3 / 8) + 7 / 4 * (1 : ℝ)) = 11 / 8 := by norm_num
  simp only [modelArcs, h]
  exact canonBand_finish _ _ _ _ _ _ _

/-- The height of a point of a standard rectangle. -/
theorem modelArcs_apply_two (γ : Fin (2 * n) → ℝ → ℝ) (j : Fin n) (p : ℝ × ℝ) :
    modelArcs θ w m γ j p 2 = canonHeight n (pairLo m j) (-(3 / 8) + 7 / 4 * p.1) := by
  simp [modelArcs]

/-- The standard rectangles with smooth twist angles are smooth maps. -/
theorem contDiff_modelArcs {γ : Fin (2 * n) → ℝ → ℝ} (hγ : ∀ g, ContDiff ℝ ∞ (γ g))
    (j : Fin n) : ContDiff ℝ ∞ (modelArcs θ w m γ j) :=
  contDiff_canonBand_comp (X := ℝ × ℝ) _ _ w n _ (Γ := fun _ => γ (pairLo m j))
    ((hγ _).comp contDiff_snd) (contDiff_const.add (contDiff_const.mul contDiff_fst))
    contDiff_snd

/-- The standard rectangles of a smooth family of twist angles form a smooth family. -/
theorem contDiff_modelArcs_family {Γ : ℝ → Fin (2 * n) → ℝ → ℝ}
    (hΓ : ∀ g, ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 g q.2) (j : Fin n) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => modelArcs θ w m (Γ q.1) j q.2 :=
  contDiff_canonBand_comp (X := ℝ × ℝ × ℝ) _ _ w n _ (Γ := fun q => Γ q.1 (pairLo m j))
    ((hΓ _).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
    (contDiff_const.add (contDiff_const.mul (contDiff_fst.comp contDiff_snd)))
    (contDiff_snd.comp contDiff_snd)

/-- The standard rectangles lie in the cylinder. -/
theorem modelArcs_mem_cyl (γ : Fin (2 * n) → ℝ → ℝ) (j : Fin n) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) : modelArcs θ w m γ j p ∈ cyl :=
  canonBand_mem_cyl (pairLo m j).2 (by linarith [hp.1.1]) (by linarith [hp.1.2])
    (abs_le.2 hp.2)

/-- A standard rectangle meets the boundary of the cylinder exactly in its two ends. -/
theorem modelArcs_mem_regionBoundary_iff (γ : Fin (2 * n) → ℝ → ℝ) (j : Fin n) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    modelArcs θ w m γ j p ∈ regionBoundary 𝓘(ℝ, E3) cyl ↔ p.1 = 0 ∨ p.1 = 1 := by
  have h := canonBand_mem_regionBoundary_iff (θa := θ (pairLo m j))
    (θb := θ (m.1 (pairLo m j))) (w := w) (γ := γ (pairLo m j)) (pairLo m j).2
    (τ := -(3 / 8) + 7 / 4 * p.1) (by linarith [hp.1.1]) (by linarith [hp.1.2]) (t := p.2)
    (abs_le.2 hp.2)
  rw [modelArcs, h]
  constructor
  · rintro (h' | h')
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (h' | h')
    · exact Or.inl (by rw [h']; norm_num)
    · exact Or.inr (by rw [h']; norm_num)

end ModelArcs

end RelKauffmanCylinder

end Skein
