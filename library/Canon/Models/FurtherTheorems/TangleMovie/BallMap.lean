/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KhovanovRozansky.FlatStrip
import Canon.Tangle.Basic
import Canon.Topology.Knot.KhovanovRozansky.Cobordism
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# From a box into the unit ball

A diffeomorphism of space that takes a box with finitely many points marked on its bottom and its
top face into the unit ball, such that only the marked points come to the sphere, and there to the
great circle.  The vertical direction of the box becomes the second coordinate of the ball, and the
third coordinate of the ball points from the back of the box to its front.

## Main definitions

* `FurtherTheorems.TangleMovieBall.toBall`: the diffeomorphism.

## Main results

* `FurtherTheorems.TangleMovieBall.contDiff_toBall`,
  `FurtherTheorems.TangleMovieBall.contDiff_toBall_symm`: it is a diffeomorphism.
* `FurtherTheorems.TangleMovieBall.toBall_sq_le`: it takes the box into the ball, and only the marked
  points to the sphere.
-/

open Set
open scoped ContDiff

namespace FurtherTheorems.TangleMovieBall

/-- The height of the unit circle over its point with the abscissa `X`, for `|X| ≤ 1 / 2`,
continued to a positive smooth function. -/
noncomputable def arch (X : ℝ) : ℝ := √(1 - X ^ 2 * Real.smoothTransition (2 - 4 * X ^ 2))

theorem radicand_pos (X : ℝ) : 0 < 1 - X ^ 2 * Real.smoothTransition (2 - 4 * X ^ 2) := by
  have h0 := Real.smoothTransition.nonneg (2 - 4 * X ^ 2)
  have h1 := Real.smoothTransition.le_one (2 - 4 * X ^ 2)
  rcases le_or_gt (2 - 4 * X ^ 2) 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos h]
    norm_num
  · nlinarith [sq_nonneg X]

theorem arch_pos (X : ℝ) : 0 < arch X := Real.sqrt_pos.2 (radicand_pos X)

theorem contDiff_arch : ContDiff ℝ ∞ arch :=
  (contDiff_const.sub ((contDiff_id.pow 2).mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))))).sqrt
      fun X => (radicand_pos X).ne'

theorem arch_sq {X : ℝ} (h : X ^ 2 ≤ 1 / 4) : arch X ^ 2 = 1 - X ^ 2 := by
  rw [arch, Real.sq_sqrt (radicand_pos X).le, Real.smoothTransition.one_of_one_le (by linarith),
    mul_one]

/-- A function that vanishes only over the points of `A` on the line `y = 0`. -/
def gap (A : Finset ℝ) (p : ℝ × ℝ) : ℝ := p.2 ^ 2 + ∏ a ∈ A, (p.1 - a) ^ 2

theorem sq_le_gap (A : Finset ℝ) (p : ℝ × ℝ) : p.2 ^ 2 ≤ gap A p :=
  le_add_of_nonneg_right (Finset.prod_nonneg fun _ _ => sq_nonneg _)

theorem gap_nonneg (A : Finset ℝ) (p : ℝ × ℝ) : 0 ≤ gap A p := (sq_nonneg _).trans (sq_le_gap A p)

theorem gap_eq_zero_iff {A : Finset ℝ} {p : ℝ × ℝ} : gap A p = 0 ↔ p.2 = 0 ∧ p.1 ∈ A := by
  rw [gap, add_eq_zero_iff_of_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => sq_nonneg _),
    sq_eq_zero_iff, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, pow_eq_zero_iff]

theorem contDiff_gap (A : Finset ℝ) : ContDiff ℝ ∞ (gap A) :=
  (contDiff_snd.pow 2).add (contDiff_prod fun _ _ => (contDiff_fst.sub contDiff_const).pow 2)

/-- The distance in the ball from the plane in the middle to the image of a face of a box of width
`w`, over the point `p` of the face. -/
noncomputable def face (w : ℝ) (A : Finset ℝ) (p : ℝ × ℝ) : ℝ :=
  arch (p.1 / w - 1 / 2) / (1 + gap A p)

theorem face_pos (w : ℝ) (A : Finset ℝ) (p : ℝ × ℝ) : 0 < face w A p :=
  div_pos (arch_pos _) (add_pos_of_pos_of_nonneg one_pos (gap_nonneg A p))

theorem contDiff_face (w : ℝ) (A : Finset ℝ) : ContDiff ℝ ∞ (face w A) :=
  (contDiff_arch.comp ((contDiff_fst.div_const w).sub contDiff_const)).div
    (contDiff_const.add (contDiff_gap A))
    fun p => (add_pos_of_pos_of_nonneg one_pos (gap_nonneg A p)).ne'

variable (w h : ℝ) (A B : Finset ℝ)

/-- The second coordinate in the ball of a point of the box. -/
noncomputable def level (p : ℝ × ℝ × ℝ) : ℝ :=
  -face w A (p.1, p.2.1) + (face w A (p.1, p.2.1) + face w B (p.1, p.2.1)) * (p.2.2 / h)

variable {w h}

/-- The diffeomorphism that takes the box of width `w` and height `h` into the unit ball.  The
points with the abscissae in `A` on the bottom line and in `B` on the top line come to the sphere.
-/
noncomputable def toBall (hw : 0 < w) (hh : 0 < h) : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ) × ℝ where
  toFun p := ((p.1 / w - 1 / 2, level w h A B p), -(p.2.1 / 4))
  invFun v :=
    let q : ℝ × ℝ := (w * (v.1.1 + 1 / 2), -(4 * v.2))
    (q.1, q.2, h * ((v.1.2 + face w A q) / (face w A q + face w B q)))
  left_inv p := by
    have h1 : w * (p.1 / w - 1 / 2 + 1 / 2) = p.1 := by field_simp; ring
    have h2 : -(4 * -(p.2.1 / 4)) = p.2.1 := by ring
    have h3 := add_pos (face_pos w A (p.1, p.2.1)) (face_pos w B (p.1, p.2.1))
    simp only [h1, h2, level]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only
    field_simp
    ring
  right_inv v := by
    have h3 := add_pos (face_pos w A (w * (v.1.1 + 1 / 2), -(4 * v.2)))
      (face_pos w B (w * (v.1.1 + 1 / 2), -(4 * v.2)))
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp only
      field_simp
      ring
    · simp only [level]
      generalize face w A _ = a at *
      generalize face w B _ = b at *
      have := h3.ne'
      field_simp
      ring
    · simp only
      ring
  continuous_toFun := by
    have := (contDiff_face w A).continuous
    have := (contDiff_face w B).continuous
    unfold level
    fun_prop
  continuous_invFun := by
    have := (contDiff_face w A).continuous
    have := (contDiff_face w B).continuous
    refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop)
      (continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun v => ?_)))
    exact (add_pos (face_pos w A _) (face_pos w B _)).ne'

variable {A B} {hw : 0 < w} {hh : 0 < h}

theorem contDiff_toBall : ContDiff ℝ ∞ (toBall A B hw hh) := by
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, p.2.1) := by fun_prop
  have h1 := (contDiff_face w A).comp hx
  have h2 := (contDiff_face w B).comp hx
  have h3 : ContDiff ℝ ∞ (level w h A B) :=
    h1.neg.add ((h1.add h2).mul (contDiff_snd.snd.div_const h))
  exact (((contDiff_fst.div_const w).sub contDiff_const).prodMk h3).prodMk
    (contDiff_snd.fst.div_const 4).neg

theorem contDiff_toBall_symm : ContDiff ℝ ∞ (toBall A B hw hh).symm := by
  have hx : ContDiff ℝ ∞ fun v : (ℝ × ℝ) × ℝ => (w * (v.1.1 + 1 / 2), -(4 * v.2)) := by fun_prop
  have h1 := (contDiff_face w A).comp hx
  have h2 := (contDiff_face w B).comp hx
  exact hx.fst.prodMk (hx.snd.prodMk (contDiff_const.mul ((contDiff_fst.snd.add h1).div
    (h1.add h2) fun v => (add_pos (face_pos w A _) (face_pos w B _)).ne')))

theorem face_sq_add_eq {p : ℝ × ℝ} (hx : (p.1 / w - 1 / 2) ^ 2 ≤ 1 / 4) (hg : gap A p = 0) :
    (p.1 / w - 1 / 2) ^ 2 + face w A p ^ 2 + (p.2 / 4) ^ 2 = 1 := by
  rw [face, hg, add_zero, div_one, arch_sq hx, (gap_eq_zero_iff.1 hg).1]
  ring

/-- The image of a face of the box comes to the sphere only in the marked points. -/
theorem face_sq_add_lt {p : ℝ × ℝ} (hx : (p.1 / w - 1 / 2) ^ 2 ≤ 1 / 4) (hy : p.2 ^ 2 ≤ 1)
    (hg : gap A p ≠ 0) : (p.1 / w - 1 / 2) ^ 2 + face w A p ^ 2 + (p.2 / 4) ^ 2 < 1 := by
  have hg0 : 0 < gap A p := (gap_nonneg A p).lt_of_ne' hg
  have hs := sq_le_gap A p
  have hs0 := sq_nonneg p.2
  rw [face, div_pow, arch_sq hx]
  generalize (p.1 / w - 1 / 2) ^ 2 = X at *
  generalize gap A p = g at *
  have h1 : 1 / (1 + g) ^ 2 ≤ 1 - p.2 ^ 2 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hs0 (sub_nonneg.2 hy), mul_nonneg hs0 hg0.le]
  have h2 : 1 / (1 + g) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have h3 : (1 - X) / (1 + g) ^ 2 = (1 - X) * (1 / (1 + g) ^ 2) := by ring
  rw [h3]
  generalize 1 / (1 + g) ^ 2 = u at *
  nlinarith

theorem mix_eq_one_iff {t a b c : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : 0 < c) : (1 - t) * a + t * b - t * (1 - t) * c ^ 2 ≤ 1 ∧
      ((1 - t) * a + t * b - t * (1 - t) * c ^ 2 = 1 ↔ t = 0 ∧ a = 1 ∨ t = 1 ∧ b = 1) := by
  have e1 : 0 ≤ (1 - t) * (1 - a) := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha)
  have e2 : 0 ≤ t * (1 - b) := mul_nonneg h0 (sub_nonneg.2 hb)
  have e3 : 0 ≤ t * (1 - t) * c ^ 2 := by have := sub_nonneg.2 h1; positivity
  refine ⟨by linarith, fun h => ?_, ?_⟩
  · have h3 : t * (1 - t) * c ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (by positivity)) with rfl | h4
    · exact Or.inl ⟨rfl, by linarith⟩
    · obtain rfl : t = 1 := by linarith
      exact Or.inr ⟨rfl, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

/-- The closed box is mapped into the unit ball, and only the marked points come to the sphere. -/
theorem toBall_sq_le {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc 0 w ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc 0 h) :
    (toBall A B hw hh p).1.1 ^ 2 + (toBall A B hw hh p).1.2 ^ 2 + (toBall A B hw hh p).2 ^ 2 ≤ 1 ∧
      ((toBall A B hw hh p).1.1 ^ 2 + (toBall A B hw hh p).1.2 ^ 2 +
          (toBall A B hw hh p).2 ^ 2 = 1 ↔
        p.2.1 = 0 ∧ (p.2.2 = 0 ∧ p.1 ∈ A ∨ p.2.2 = h ∧ p.1 ∈ B)) := by
  obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hz0, hz1⟩ := hp
  have hX : (p.1 / w - 1 / 2) ^ 2 ≤ 1 / 4 := by
    have h1 : 0 ≤ p.1 / w := by positivity
    have h2 : p.1 / w ≤ 1 := (div_le_one hw).2 hx1
    nlinarith
  have hy : p.2.1 ^ 2 ≤ 1 := by nlinarith
  have hle : ∀ A : Finset ℝ,
      (p.1 / w - 1 / 2) ^ 2 + face w A (p.1, p.2.1) ^ 2 + (p.2.1 / 4) ^ 2 ≤ 1 ∧
      ((p.1 / w - 1 / 2) ^ 2 + face w A (p.1, p.2.1) ^ 2 + (p.2.1 / 4) ^ 2 = 1 ↔
        p.2.1 = 0 ∧ p.1 ∈ A) := by
    intro A
    by_cases hg : gap A (p.1, p.2.1) = 0
    · have h1 := face_sq_add_eq (p := (p.1, p.2.1)) hX hg
      exact ⟨h1.le, fun _ => gap_eq_zero_iff.1 hg, fun _ => h1⟩
    · have h1 := face_sq_add_lt (p := (p.1, p.2.1)) hX hy hg
      exact ⟨h1.le, fun h2 => absurd h2 h1.ne, fun h2 => absurd (gap_eq_zero_iff.2 h2) hg⟩
  have ht0 : 0 ≤ p.2.2 / h := by positivity
  have ht1 : p.2.2 / h ≤ 1 := (div_le_one hh).2 hz1
  have ht0' : p.2.2 / h = 0 ↔ p.2.2 = 0 := by simp [hh.ne']
  have ht1' : p.2.2 / h = 1 ↔ p.2.2 = h := div_eq_one_iff_eq hh.ne'
  obtain ⟨hA, hA'⟩ := hle A
  obtain ⟨hB, hB'⟩ := hle B
  have hab := add_pos (face_pos w A (p.1, p.2.1)) (face_pos w B (p.1, p.2.1))
  have key : (toBall A B hw hh p).1.1 ^ 2 + (toBall A B hw hh p).1.2 ^ 2 +
      (toBall A B hw hh p).2 ^ 2 =
      (1 - p.2.2 / h) * ((p.1 / w - 1 / 2) ^ 2 + face w A (p.1, p.2.1) ^ 2 + (p.2.1 / 4) ^ 2) +
      p.2.2 / h * ((p.1 / w - 1 / 2) ^ 2 + face w B (p.1, p.2.1) ^ 2 + (p.2.1 / 4) ^ 2) -
      p.2.2 / h * (1 - p.2.2 / h) * (face w A (p.1, p.2.1) + face w B (p.1, p.2.1)) ^ 2 := by
    show (p.1 / w - 1 / 2) ^ 2 + level w h A B p ^ 2 + (-(p.2.1 / 4)) ^ 2 = _
    rw [level]
    ring
  obtain ⟨h1, h2⟩ := mix_eq_one_iff ht0 ht1 hA hB hab
  rw [key, h2, hA', hB', ht0', ht1']
  exact ⟨h1, by tauto⟩

end FurtherTheorems.TangleMovieBall
