/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsSeamAlgebra

/-!
# Reflections in three disjoint circles

For a dilation and a second Möbius map `h` whose data satisfy the inequalities of a pair of
pants, both are products of two of the inversions in three disjoint circles.  The inversions move
a point of the first circle into the discs, so the group of the two maps moves no point of the
first circle to another one, and none to the axis between the first two circles.

## Main definitions and statements

* `Teichmuller.circleInversion`: the inversions.
* `Teichmuller.exists_invariant_set_of_pingPong`: ping-pong for involutions.
* `Teichmuller.IsHexagon`: the inequalities.
* `Teichmuller.IsHexagon.eq_of_smul`, `IsHexagon.re_smul_ne_zero`: the two consequences.
-/

open UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- The inversion in the circle with centre `q` on the real line and squared radius `r`. -/
def circleInversion (q : ℝ) (r : {r : ℝ // 0 < r}) (z : ℍ) : ℍ :=
  UpperHalfPlane.mk ⟨q + r * (z.re - q) / ((z.re - q) ^ 2 + z.im ^ 2),
    r * z.im / ((z.re - q) ^ 2 + z.im ^ 2)⟩
    (div_pos (mul_pos r.2 z.im_pos) (by nlinarith [z.im_pos, sq_nonneg (z.re - q)]))

/-- The squared distance from the centre is positive. -/
theorem sub_sq_add_im_sq_pos (q : ℝ) (z : ℍ) : 0 < (z.re - q) ^ 2 + z.im ^ 2 := by
  nlinarith [z.im_pos, sq_nonneg (z.re - q)]

/-- The coordinates of an inverted point. -/
theorem circleInversion_coords (q : ℝ) (r : {r : ℝ // 0 < r}) (z : ℍ) :
    (circleInversion q r z).re = q + r * (z.re - q) / ((z.re - q) ^ 2 + z.im ^ 2) ∧
      (circleInversion q r z).im = r * z.im / ((z.re - q) ^ 2 + z.im ^ 2) :=
  ⟨rfl, rfl⟩

/-- An inversion inverts the squared distance from the centre. -/
theorem circleInversion_dist (q : ℝ) (r : {r : ℝ // 0 < r}) (z : ℍ) :
    ((circleInversion q r z).re - q) ^ 2 + (circleInversion q r z).im ^ 2 =
      (r : ℝ) ^ 2 / ((z.re - q) ^ 2 + z.im ^ 2) := by
  rw [(circleInversion_coords q r z).1, (circleInversion_coords q r z).2, add_sub_cancel_left]
  have := (sub_sq_add_im_sq_pos q z).ne'
  field_simp

/-- Inversions are involutions. -/
theorem circleInversion_circleInversion (q : ℝ) (r : {r : ℝ // 0 < r}) (z : ℍ) :
    circleInversion q r (circleInversion q r z) = z := by
  refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
  · show (circleInversion q r (circleInversion q r z)).re = z.re
    rw [(circleInversion_coords _ _ _).1, circleInversion_dist, (circleInversion_coords _ _ z).1,
      add_sub_cancel_left]
    have := (sub_sq_add_im_sq_pos q z).ne'
    have := r.2.ne'
    field_simp
    ring
  · show (circleInversion q r (circleInversion q r z)).im = z.im
    rw [(circleInversion_coords _ _ _).2, circleInversion_dist, (circleInversion_coords _ _ z).2]
    have := (sub_sq_add_im_sq_pos q z).ne'
    have := r.2.ne'
    field_simp

/-- The squared modulus after an inversion about the origin. -/
theorem normSq_inversion_zero (r : {r : ℝ // 0 < r}) (z : ℍ) :
    (circleInversion 0 r z).re ^ 2 + (circleInversion 0 r z).im ^ 2 =
      (r : ℝ) ^ 2 / (z.re ^ 2 + z.im ^ 2) := by
  simpa using circleInversion_dist 0 r z

/-- An inversion fixes its circle. -/
theorem circleInversion_of_dist_eq {q : ℝ} {r : {r : ℝ // 0 < r}} {z : ℍ}
    (h : (z.re - q) ^ 2 + z.im ^ 2 = (r : ℝ)) : circleInversion q r z = z := by
  refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
  · show (circleInversion q r z).re = z.re
    rw [(circleInversion_coords _ _ _).1, h, mul_div_cancel_left₀ _ r.2.ne', add_sub_cancel]
  · show (circleInversion q r z).im = z.im
    rw [(circleInversion_coords _ _ _).2, h, mul_div_cancel_left₀ _ r.2.ne']

/-- The orbit of a point under involutions, recorded with the last involution applied. -/
inductive PingPongImage {X ι : Type*} (J : ι → X → X) (i₀ : ι) (x : X) : ι → X → Prop
  | base {i : ι} (hi : i ≠ i₀) : PingPongImage J i₀ x i (J i x)
  | step {i j : ι} {y : X} (h : PingPongImage J i₀ x j y) (hij : i ≠ j) :
      PingPongImage J i₀ x i (J i y)

/-- **Ping-pong for involutions.** If each involution sends the other sets into its own and all
but one send `x` into their sets, the images of `x` other than `x` lie in the sets. -/
theorem exists_invariant_set_of_pingPong {X ι : Type*} {J : ι → X → X} {D : ι → Set X} {i₀ : ι}
    {x : X} (hinv : ∀ i y, J i (J i y) = y) (hfix : J i₀ x = x)
    (hbase : ∀ i, i ≠ i₀ → J i x ∈ D i)
    (hmaps : ∀ i j, i ≠ j → ∀ y ∈ D j, J i y ∈ D i) :
    ∃ T : Set X, x ∈ T ∧ (∀ i, ∀ y ∈ T, J i y ∈ T) ∧ ∀ y ∈ T, y = x ∨ ∃ i, y ∈ D i := by
  refine ⟨{y | y = x ∨ ∃ i, PingPongImage J i₀ x i y}, Or.inl rfl, ?_, ?_⟩
  · rintro i y (rfl | ⟨j, hy⟩)
    · by_cases hi : i = i₀
      · exact Or.inl (hi ▸ hfix)
      · exact Or.inr ⟨i, .base hi⟩
    · by_cases hij : i = j
      · subst hij
        cases hy with
        | base hi => exact Or.inl (hinv _ x)
        | step h _ => exact Or.inr ⟨_, by rw [hinv]; exact h⟩
      · exact Or.inr ⟨i, .step hy hij⟩
  · rintro y (rfl | ⟨i, hy⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨i, ?_⟩
      induction hy with
      | base hi => exact hbase _ hi
      | step _ hij ih => exact hmaps _ _ hij _ ih

/-- The inequalities between three circles: centres `0`, `0`, `q`, squared radii `r₀ ^ 2`,
`r₁ ^ 2`, `q (q - p)`, for a map `h` and a dilation by `t`. -/
structure IsHexagon (t : ℝ) (h : SL(2, ℝ)) (r₀ r₁ p q : ℝ) : Prop where
  pos : 0 < r₀
  lt : r₀ < r₁
  ratio : r₁ ^ 2 = Real.exp (2 * t) * r₀ ^ 2
  pq : p < q
  p_pos : 0 < p
  le_q : r₀ ≤ q
  q_le : q ≤ r₁
  first : 2 * q * r₀ ≤ r₀ ^ 2 + p * q
  second : 2 * q * r₁ ≤ r₁ ^ 2 + p * q
  ne_zero : h 0 0 ≠ 0 ∧ h 1 0 ≠ 0
  pole : h 1 0 * p = -h 1 1
  zero : h 0 0 * q = -h 0 1
  radius : h 1 0 * r₀ ^ 2 = -h 0 1

namespace IsHexagon

variable {t : ℝ} {h : SL(2, ℝ)} {r₀ r₁ p q : ℝ}

/-- The three discs: inside, outside and over the interval. -/
def discs (r₀ r₁ p q : ℝ) : Fin 3 → Set ℍ :=
  ![{z | z.re ^ 2 + z.im ^ 2 < r₀ ^ 2}, {z | r₁ ^ 2 < z.re ^ 2 + z.im ^ 2},
    {z | z.re ^ 2 + z.im ^ 2 - 2 * q * z.re + p * q < 0}]

variable (H : IsHexagon t h r₀ r₁ p q)
include H

/-- The larger circle is a circle. -/
theorem pos₁ : 0 < r₁ := H.pos.trans H.lt

/-- The third squared radius is positive. -/
theorem radius_pos : 0 < q * (q - p) :=
  mul_pos (H.p_pos.trans H.pq) (sub_pos.2 H.pq)

/-- The three inversions. -/
def refl : Fin 3 → ℍ → ℍ :=
  ![circleInversion 0 ⟨r₀ ^ 2, pow_pos H.pos 2⟩, circleInversion 0 ⟨r₁ ^ 2, pow_pos H.pos₁ 2⟩,
    circleInversion q ⟨q * (q - p), H.radius_pos⟩]

/-- Each inversion is an involution. -/
theorem refl_refl (i : Fin 3) (z : ℍ) : H.refl i (H.refl i z) = z := by
  fin_cases i <;> exact circleInversion_circleInversion _ _ z

/-- Outside the first closed disc is carried into it. -/
theorem refl_zero_mem {z : ℍ} (hz : r₀ ^ 2 < z.re ^ 2 + z.im ^ 2) :
    H.refl 0 z ∈ discs r₀ r₁ p q 0 := by
  show (circleInversion 0 _ z).re ^ 2 + (circleInversion 0 _ z).im ^ 2 < r₀ ^ 2
  rw [normSq_inversion_zero, div_lt_iff₀ ((pow_pos H.pos 2).trans hz)]
  simp only
  nlinarith [pow_pos H.pos 2]

/-- Inside the second circle is carried outside it. -/
theorem refl_one_mem {z : ℍ} (hz : z.re ^ 2 + z.im ^ 2 < r₁ ^ 2) :
    H.refl 1 z ∈ discs r₀ r₁ p q 1 := by
  show r₁ ^ 2 < (circleInversion 0 _ z).re ^ 2 + (circleInversion 0 _ z).im ^ 2
  rw [normSq_inversion_zero,
    lt_div_iff₀ (by nlinarith [z.im_pos, sq_nonneg z.re])]
  simp only
  nlinarith [pow_pos H.pos₁ 2]

/-- Outside the third closed disc is carried into it. -/
theorem refl_two_mem {z : ℍ} (hz : 0 < z.re ^ 2 + z.im ^ 2 - 2 * q * z.re + p * q) :
    H.refl 2 z ∈ discs r₀ r₁ p q 2 := by
  show (circleInversion q _ z).re ^ 2 + (circleInversion q _ z).im ^ 2 -
    2 * q * (circleInversion q _ z).re + p * q < 0
  have e := circleInversion_dist q ⟨q * (q - p), H.radius_pos⟩ z
  have hlt : (q * (q - p)) ^ 2 / ((z.re - q) ^ 2 + z.im ^ 2) < q * (q - p) := by
    rw [div_lt_iff₀ (sub_sq_add_im_sq_pos q z)]
    nlinarith [H.radius_pos]
  simp only at e
  nlinarith

/-- The third disc avoids the first closed disc. -/
theorem lt_of_mem_two {z : ℍ} (hz : z.re ^ 2 + z.im ^ 2 - 2 * q * z.re + p * q ≤ 0) :
    r₀ ^ 2 < z.re ^ 2 + z.im ^ 2 := by
  by_contra hle
  rw [not_lt] at hle
  have hy := mul_pos z.im_pos z.im_pos
  have hx : z.re < r₀ := by nlinarith [H.pos]
  -- the inequality fails at `r₀` and below
  nlinarith [H.first, mul_pos (sub_pos.2 hx) (sub_pos.2 (hx.trans_le H.le_q)),
    mul_nonneg (sub_nonneg.2 hx.le) (sub_nonneg.2 H.le_q)]

/-- The third disc lies inside the second circle. -/
theorem lt_of_mem_two' {z : ℍ} (hz : z.re ^ 2 + z.im ^ 2 - 2 * q * z.re + p * q ≤ 0) :
    z.re ^ 2 + z.im ^ 2 < r₁ ^ 2 := by
  by_contra hle
  rw [not_lt] at hle
  have hq : 0 < q := H.p_pos.trans H.pq
  have hy := mul_pos z.im_pos z.im_pos
  rcases le_or_gt r₁ z.re with hx | hx
  · nlinarith [H.second, mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 H.q_le),
      mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hx)]
  · nlinarith [H.second, mul_pos (sub_pos.2 hx) hq]

/-- Each inversion carries the other discs into its own. -/
theorem refl_mapsTo (i j : Fin 3) (hij : i ≠ j) (y : ℍ) (hy : y ∈ discs r₀ r₁ p q j) :
    H.refl i y ∈ discs r₀ r₁ p q i := by
  have hlt : r₀ ^ 2 < r₁ ^ 2 := pow_lt_pow_left₀ H.lt H.pos.le two_ne_zero
  fin_cases i <;> fin_cases j <;> simp [discs] at hij hy
  · exact H.refl_zero_mem (hlt.trans hy)
  · exact H.refl_zero_mem (H.lt_of_mem_two (by linarith))
  · exact H.refl_one_mem (hy.trans hlt)
  · exact H.refl_one_mem (H.lt_of_mem_two' (by linarith))
  · exact H.refl_two_mem (not_le.1 fun h' => (H.lt_of_mem_two h').not_gt hy)
  · exact H.refl_two_mem (not_le.1 fun h' => (H.lt_of_mem_two' h').not_gt hy)

/-- The dilation is a product of two inversions. -/
theorem dil_smul_eq (z : ℍ) : dil t • z = H.refl 1 (H.refl 0 z) := by
  have e := normSq_inversion_zero ⟨r₀ ^ 2, pow_pos H.pos 2⟩ z
  simp only at e
  have hn : (0 : ℝ) < z.re ^ 2 + z.im ^ 2 := by nlinarith [z.im_pos, sq_nonneg z.re]
  have := H.pos.ne'
  refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
  · show (dil t • z).re =
      (circleInversion 0 ⟨r₁ ^ 2, _⟩ (circleInversion 0 ⟨r₀ ^ 2, _⟩ z)).re
    rw [(circleInversion_coords _ _ _).1, zero_add, sub_zero, e, (circleInversion_coords _ _ z).1,
      dil_smul_re]
    simp only [zero_add, sub_zero, H.ratio]
    field_simp
  · show (dil t • z).im =
      (circleInversion 0 ⟨r₁ ^ 2, _⟩ (circleInversion 0 ⟨r₀ ^ 2, _⟩ z)).im
    rw [(circleInversion_coords _ _ _).2, sub_zero, e, (circleInversion_coords _ _ z).2,
      dil_smul_im]
    simp only [sub_zero, H.ratio]
    field_simp

/-- The map `h` is a product of two inversions. -/
theorem smul_eq (z : ℍ) : h • z = H.refl 0 (H.refl 2 z) := by
  have hD := denom_sq_pos h z
  obtain ⟨ha, hc⟩ := H.ne_zero
  have hd := sl2_det h
  have h11 : h 1 1 = -(h 1 0 * p) := by linarith [H.pole]
  have h01 : h 0 1 = -(h 0 0 * q) := by linarith [H.zero]
  have hr : r₀ ^ 2 = h 0 0 * q / h 1 0 := by
    rw [eq_div_iff hc, mul_comm, H.radius, h01, neg_neg]
  have hdet : h 0 0 * h 1 0 * (q - p) = 1 := by
    linear_combination hd - (h 0 0) * h11 + (h 1 0) * h01
  have hqp : q - p ≠ 0 := (sub_pos.2 H.pq).ne'
  have e : ∀ w : ℍ, (circleInversion q ⟨q * (q - p), H.radius_pos⟩ w).re ^ 2 +
      (circleInversion q ⟨q * (q - p), H.radius_pos⟩ w).im ^ 2 =
        q ^ 2 * ((w.re - p) ^ 2 + w.im ^ 2) / ((w.re - q) ^ 2 + w.im ^ 2) := fun w => by
    rw [(circleInversion_coords _ _ _).1, (circleInversion_coords _ _ _).2]
    have := (sub_sq_add_im_sq_pos q w).ne'
    simp only
    field_simp
    ring
  have hq : q ≠ 0 := (H.p_pos.trans H.pq).ne'
  have := (sub_sq_add_im_sq_pos q z).ne'
  have := (sub_sq_add_im_sq_pos p z).ne'
  rw [h11] at hD
  refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
  · show (h • z).re =
      (circleInversion 0 ⟨r₀ ^ 2, _⟩ (circleInversion q ⟨q * (q - p), _⟩ z)).re
    rw [(circleInversion_coords _ _ _).1, zero_add, sub_zero, e,
      (circleInversion_coords _ _ z).1, re_smul_eq, h11, h01,
      show (h 1 0 * z.re + -(h 1 0 * p)) ^ 2 + (h 1 0 * z.im) ^ 2 =
        h 1 0 ^ 2 * ((z.re - p) ^ 2 + z.im ^ 2) by ring]
    simp only [hr]
    field_simp
    ring
  · show (h • z).im =
      (circleInversion 0 ⟨r₀ ^ 2, _⟩ (circleInversion q ⟨q * (q - p), _⟩ z)).im
    rw [(circleInversion_coords _ _ _).2, sub_zero, e,
      (circleInversion_coords _ _ z).2, sl2_smul_im, h11,
      show (h 1 0 * z.re + -(h 1 0 * p)) ^ 2 + (h 1 0 * z.im) ^ 2 =
        h 1 0 ^ 2 * ((z.re - p) ^ 2 + z.im ^ 2) by ring]
    simp only [hr]
    field_simp
    linear_combination -hdet

/-- A set invariant under the inversions is invariant under the group of the two maps. -/
theorem smul_mem_of_closure {T : Set ℍ} (hT : ∀ i, ∀ y ∈ T, H.refl i y ∈ T) {δ : SL(2, ℝ)}
    (hδ : δ ∈ Subgroup.closure {dil t, h}) {z : ℍ} (hz : z ∈ T) : δ • z ∈ T := by
  suffices key : (∀ y ∈ T, δ • y ∈ T) ∧ ∀ y ∈ T, δ⁻¹ • y ∈ T from key.1 z hz
  clear hz
  induction hδ using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | hg
    · refine ⟨fun y hy => H.dil_smul_eq y ▸ hT 1 _ (hT 0 y hy), fun y hy => ?_⟩
      have e : (dil t)⁻¹ • y = H.refl 0 (H.refl 1 y) := by
        rw [inv_smul_eq_iff, H.dil_smul_eq, H.refl_refl, H.refl_refl]
      exact e ▸ hT 0 _ (hT 1 y hy)
    · rw [Set.mem_singleton_iff.1 hg]
      refine ⟨fun y hy => H.smul_eq y ▸ hT 0 _ (hT 2 y hy), fun y hy => ?_⟩
      have e : h⁻¹ • y = H.refl 2 (H.refl 0 y) := by
        rw [inv_smul_eq_iff, H.smul_eq, H.refl_refl, H.refl_refl]
      exact e ▸ hT 2 _ (hT 0 y hy)
  | one => simp
  | mul g₁ g₂ _ _ h₁ h₂ =>
    exact ⟨fun y hy => by rw [mul_smul]; exact h₁.1 _ (h₂.1 y hy),
      fun y hy => by rw [mul_inv_rev, mul_smul]; exact h₂.2 _ (h₁.2 y hy)⟩
  | inv g _ h₁ => exact ⟨h₁.2, by simpa using h₁.1⟩

/-- The orbit of a point of the first circle. -/
theorem exists_orbit_set {z : ℍ} (hz : z.re ^ 2 + z.im ^ 2 = r₀ ^ 2) :
    ∃ T : Set ℍ, z ∈ T ∧ (∀ i, ∀ y ∈ T, H.refl i y ∈ T) ∧
      ∀ y ∈ T, y = z ∨ ∃ i, y ∈ discs r₀ r₁ p q i := by
  refine exists_invariant_set_of_pingPong (i₀ := 0) H.refl_refl
    (circleInversion_of_dist_eq (by simpa using hz)) (fun i hi => ?_) H.refl_mapsTo
  fin_cases i
  · exact absurd rfl hi
  · exact H.refl_one_mem (hz ▸ pow_lt_pow_left₀ H.lt H.pos.le two_ne_zero)
  · exact H.refl_two_mem (not_le.1 fun h' => (H.lt_of_mem_two h').ne' hz)

/-- **No two points of the first circle are equivalent.** -/
theorem eq_of_smul {δ : SL(2, ℝ)} (hδ : δ ∈ Subgroup.closure {dil t, h}) {z w : ℍ}
    (hz : z.re ^ 2 + z.im ^ 2 = r₀ ^ 2) (hw : w.re ^ 2 + w.im ^ 2 = r₀ ^ 2) (e : δ • z = w) :
    w = z := by
  obtain ⟨T, hzT, hT, hsub⟩ := H.exists_orbit_set hz
  have hwT : w ∈ T := e ▸ H.smul_mem_of_closure hT hδ hzT
  refine (hsub w hwT).resolve_right ?_
  rintro ⟨i, hi⟩
  fin_cases i <;> simp [discs] at hi
  · exact hi.ne hw
  · exact (pow_lt_pow_left₀ H.lt H.pos.le two_ne_zero).not_gt (hw ▸ hi)
  · exact (H.lt_of_mem_two hi.le).ne' hw

/-- The axis meets the third closed disc nowhere, and the reflections act on it. -/
theorem axis_mem {T : Set ℍ} (hT : ∀ i, ∀ y ∈ T, H.refl i y ∈ T) {y : ℍ} (hy : y ∈ T)
    (hre : y.re = 0) : ∃ w ∈ T, w.re = 0 ∧ r₀ ≤ w.im ∧ w.im ≤ r₁ := by
  have ht : 0 < t := by
    have h1 : r₀ ^ 2 < r₁ ^ 2 := pow_lt_pow_left₀ H.lt H.pos.le two_ne_zero
    rw [H.ratio, lt_mul_iff_one_lt_left (pow_pos H.pos 2), Real.one_lt_exp_iff] at h1
    linarith
  obtain ⟨m, hm, -⟩ := existsUnique_zsmul_near_of_pos' (two_mul t ▸ add_pos ht ht :
    0 < 2 * t) (Real.log y.im - Real.log r₀)
  rw [zsmul_eq_mul] at hm
  set w := dil (-(m : ℝ) * t) • y
  have hwT : w ∈ T := by
    refine H.smul_mem_of_closure hT ?_ hy
    rw [show -(m : ℝ) * t = ((-m : ℤ) : ℝ) * t by push_cast; ring, ← dil_zpow]
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert (dil t) {h})) _
  have hwre : w.re = 0 := by rw [dil_smul_re, hre, mul_zero]
  have hwim : Real.log w.im = Real.log y.im - m * (2 * t) := by
    rw [dil_smul_im, Real.log_mul (Real.exp_pos _).ne' y.im_ne_zero, Real.log_exp]
    ring
  have h0 : r₀ ≤ w.im := by
    rw [← Real.log_le_log_iff H.pos w.im_pos, hwim]
    linarith [hm.1]
  have h2 : w.im ≤ Real.exp (2 * t) * r₀ := by
    rw [← Real.log_le_log_iff w.im_pos (mul_pos (Real.exp_pos _) H.pos), hwim,
      Real.log_mul (Real.exp_pos _).ne' H.pos.ne', Real.log_exp]
    linarith [hm.2]
  rcases le_or_gt w.im r₁ with h1 | h1
  · exact ⟨w, hwT, hwre, h0, h1⟩
  · refine ⟨H.refl 1 w, hT 1 w hwT, ?_, ?_, ?_⟩
    · show (circleInversion 0 _ w).re = 0
      rw [(circleInversion_coords _ _ _).1, hwre]
      simp
    all_goals
      show _ ≤ _
      simp only [refl, Matrix.cons_val_one, Matrix.cons_val_zero,
        (circleInversion_coords 0 (⟨r₁ ^ 2, pow_pos H.pos₁ 2⟩) w).2, hwre, sub_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      rw [sq w.im, mul_div_mul_right _ _ w.im_ne_zero]
    · rw [le_div_iff₀ w.im_pos, H.ratio]
      nlinarith [H.pos]
    · rw [div_le_iff₀ w.im_pos, sq]
      nlinarith [H.pos₁]

/-- **No point on the right of the first circle is equivalent to a point of the axis.** -/
theorem re_smul_ne_zero {δ : SL(2, ℝ)} (hδ : δ ∈ Subgroup.closure {dil t, h}) {z : ℍ}
    (hz : z.re ^ 2 + z.im ^ 2 = r₀ ^ 2) (hre : 0 < z.re) : (δ • z).re ≠ 0 := by
  intro h0
  obtain ⟨T, hzT, hT, hsub⟩ := H.exists_orbit_set hz
  obtain ⟨w, hwT, hw, hw0, hw1⟩ := H.axis_mem hT (H.smul_mem_of_closure hT hδ hzT) h0
  rcases hsub w hwT with rfl | ⟨i, hi⟩
  · exact hre.ne' hw
  · fin_cases i <;> simp [discs, hw] at hi
    · nlinarith [H.pos]
    · nlinarith [H.pos₁, w.im_pos]
    · nlinarith [mul_pos H.p_pos (H.p_pos.trans H.pq), sq_nonneg w.im]

end IsHexagon

end Teichmuller
