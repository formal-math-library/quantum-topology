/-
A diffeomorphism of the plane exchanging two round discs.
-/
import Canon.Lemmas.PlanarDomain.Diffeo.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Exchanging two discs of the plane

The two discs of radius `1 / 8` about `-1 / 4` and `1 / 4` can be exchanged by an
orientation-preserving diffeomorphism of the plane which translates each of them onto the other
and is the identity far from the origin.  It is a composite of four moves of a disc along a
segment (`PlaneDiffeo.exists_isOrientedDiffeo_translate`): the first disc goes up, the second one
goes to the left, the first one goes to the right and comes down.

## Main results

* `PlaneDiffeo.exists_isOrientedDiffeo_swap`: the exchange of the two discs.
-/

open Set
open scoped ContDiff

noncomputable section

namespace PlaneDiffeo

/-- A point whose real part differs by at least `R` from that of `q` is at distance at least
`R` from `q`. -/
theorem le_dist_of_le_abs_re {z q : ℂ} {R : ℝ} (h : R ≤ |z.re - q.re|) : R ≤ dist z q := by
  rw [dist_eq_norm]
  exact h.trans (by simpa using Complex.abs_re_le_norm (z - q))

/-- A point whose imaginary part differs by at least `R` from that of `q` is at distance at
least `R` from `q`. -/
theorem le_dist_of_le_abs_im {z q : ℂ} {R : ℝ} (h : R ≤ |z.im - q.im|) : R ≤ dist z q := by
  rw [dist_eq_norm]
  exact h.trans (by simpa using Complex.abs_im_le_norm (z - q))

/-- A point of norm at least `R + x + y` is at distance at least `R` from every point whose real
and imaginary parts are bounded by `x` and `y`. -/
theorem le_dist_of_norm {z q : ℂ} {R x y : ℝ} (hz : R + x + y ≤ ‖z‖) (hx : |q.re| ≤ x)
    (hy : |q.im| ≤ y) : R ≤ dist z q := by
  rw [dist_eq_norm]
  have h1 := norm_sub_norm_le z q
  have h2 := Complex.norm_le_abs_re_add_abs_im q
  linarith

/-- **Exchanging two discs.**  There is an orientation-preserving diffeomorphism of the plane
which translates the closed disc of radius `1 / 8` about `-1 / 4` onto the one about `1 / 4`,
translates the latter onto the former, and is the identity outside the disc of radius `13 / 16`
about the origin. -/
theorem exists_isOrientedDiffeo_swap :
    ∃ F : ℂ ≃ₜ ℂ, IsOrientedDiffeo F ∧ (∀ z : ℂ, ‖z + 1 / 4‖ ≤ 1 / 8 → F z = z + 1 / 2) ∧
      (∀ z : ℂ, ‖z - 1 / 4‖ ≤ 1 / 8 → F z = z - 1 / 2) ∧ ∀ z : ℂ, 13 / 16 ≤ ‖z‖ → F z = z := by
  obtain ⟨F₁, h₁, h₁t, h₁i⟩ := exists_isOrientedDiffeo_translate (-1 / 4 : ℂ)
    ((3 / 8 : ℂ) * Complex.I) (r := 1 / 8) (R := 3 / 16) (by norm_num) (by norm_num)
  obtain ⟨F₂, h₂, h₂t, h₂i⟩ := exists_isOrientedDiffeo_translate (1 / 4 : ℂ) (-1 / 2 : ℂ)
    (r := 1 / 8) (R := 3 / 16) (by norm_num) (by norm_num)
  obtain ⟨F₃, h₃, h₃t, h₃i⟩ := exists_isOrientedDiffeo_translate
    (-1 / 4 + (3 / 8 : ℂ) * Complex.I) (1 / 2 : ℂ) (r := 1 / 8) (R := 3 / 16) (by norm_num)
    (by norm_num)
  obtain ⟨F₄, h₄, h₄t, h₄i⟩ := exists_isOrientedDiffeo_translate
    (1 / 4 + (3 / 8 : ℂ) * Complex.I) (-((3 / 8 : ℂ) * Complex.I)) (r := 1 / 8) (R := 3 / 16)
    (by norm_num) (by norm_num)
  -- the real and imaginary parts of the points of the four segments
  have q₁ : ∀ t : ℝ, ((-1 / 4 : ℂ) + t • ((3 / 8 : ℂ) * Complex.I)).re = -1 / 4 ∧
      ((-1 / 4 : ℂ) + t • ((3 / 8 : ℂ) * Complex.I)).im = 3 / 8 * t := fun t => by
    constructor <;> first | (simp; done) | (simp; ring)
  have q₂ : ∀ t : ℝ, ((1 / 4 : ℂ) + t • (-1 / 2 : ℂ)).re = 1 / 4 - t / 2 ∧
      ((1 / 4 : ℂ) + t • (-1 / 2 : ℂ)).im = 0 := fun t => by
    constructor <;> first | (simp; done) | (simp; ring)
  have q₃ : ∀ t : ℝ, ((-1 / 4 + (3 / 8 : ℂ) * Complex.I) + t • (1 / 2 : ℂ)).re = -1 / 4 + t / 2 ∧
      ((-1 / 4 + (3 / 8 : ℂ) * Complex.I) + t • (1 / 2 : ℂ)).im = 3 / 8 := fun t => by
    constructor <;> first | (simp; done) | (simp; ring)
  have q₄ : ∀ t : ℝ, ((1 / 4 + (3 / 8 : ℂ) * Complex.I) + t • (-((3 / 8 : ℂ) * Complex.I))).re
      = 1 / 4 ∧ ((1 / 4 + (3 / 8 : ℂ) * Complex.I) + t • (-((3 / 8 : ℂ) * Complex.I))).im
      = 3 / 8 - 3 / 8 * t := fun t => by
    constructor <;> first | (simp; done) | (simp; ring)
  refine ⟨F₁.trans (F₂.trans (F₃.trans F₄)), h₁.trans (h₂.trans (h₃.trans h₄)), ?_, ?_, ?_⟩
  · intro z hz
    have hre := (abs_le.1 ((Complex.abs_re_le_norm (z + 1 / 4)).trans hz))
    have him := (abs_le.1 ((Complex.abs_im_le_norm (z + 1 / 4)).trans hz))
    simp at hre him
    have e1 : F₁ z = z + (3 / 8 : ℂ) * Complex.I := h₁t z (by
      rw [dist_eq_norm, show z - (-1 / 4 : ℂ) = z + 1 / 4 by ring]
      exact hz)
    have e2 : F₂ (z + (3 / 8 : ℂ) * Complex.I) = z + (3 / 8 : ℂ) * Complex.I := by
      refine h₂i _ fun t _ => le_dist_of_le_abs_im ?_
      rw [(q₂ t).2]
      simp
      rw [le_abs]
      left
      linarith
    have e3 : F₃ (z + (3 / 8 : ℂ) * Complex.I) = z + (3 / 8 : ℂ) * Complex.I + 1 / 2 :=
      h₃t _ (by
        rw [dist_eq_norm, show z + (3 / 8 : ℂ) * Complex.I - (-1 / 4 + (3 / 8 : ℂ) * Complex.I) =
          z + 1 / 4 by ring]
        exact hz)
    have e4 : F₄ (z + (3 / 8 : ℂ) * Complex.I + 1 / 2) =
        z + (3 / 8 : ℂ) * Complex.I + 1 / 2 + -((3 / 8 : ℂ) * Complex.I) :=
      h₄t _ (by
        rw [dist_eq_norm, show z + (3 / 8 : ℂ) * Complex.I + 1 / 2 -
          (1 / 4 + (3 / 8 : ℂ) * Complex.I) = z + 1 / 4 by ring]
        exact hz)
    change F₄ (F₃ (F₂ (F₁ z))) = _
    rw [e1, e2, e3, e4]
    ring
  · intro z hz
    have hre := (abs_le.1 ((Complex.abs_re_le_norm (z - 1 / 4)).trans hz))
    have him := (abs_le.1 ((Complex.abs_im_le_norm (z - 1 / 4)).trans hz))
    simp at hre him
    have e1 : F₁ z = z := by
      refine h₁i _ fun t _ => le_dist_of_le_abs_re ?_
      rw [(q₁ t).1, le_abs]
      left
      linarith
    have e2 : F₂ z = z + (-1 / 2 : ℂ) := h₂t z (by rw [dist_eq_norm]; exact hz)
    have e3 : F₃ (z + (-1 / 2 : ℂ)) = z + (-1 / 2 : ℂ) := by
      refine h₃i _ fun t _ => le_dist_of_le_abs_im ?_
      rw [(q₃ t).2]
      simp
      rw [le_abs]
      right
      linarith
    have e4 : F₄ (z + (-1 / 2 : ℂ)) = z + (-1 / 2 : ℂ) := by
      refine h₄i _ fun t _ => le_dist_of_le_abs_re ?_
      rw [(q₄ t).1]
      simp
      rw [le_abs]
      right
      linarith
    change F₄ (F₃ (F₂ (F₁ z))) = _
    rw [e1, e2, e3, e4]
    ring
  · intro z hz
    have e1 : F₁ z = z := by
      refine h₁i _ fun t ht => le_dist_of_norm (x := 1 / 4) (y := 3 / 8) (by linarith) ?_ ?_
      · rw [(q₁ t).1]
        norm_num [abs_of_nonneg]
      · rw [(q₁ t).2, abs_of_nonneg (by linarith [ht.1])]
        linarith [ht.2]
    have e2 : F₂ z = z := by
      refine h₂i _ fun t ht => le_dist_of_norm (x := 1 / 4) (y := 3 / 8) (by linarith) ?_ ?_
      · rw [(q₂ t).1, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      · rw [(q₂ t).2]
        norm_num
    have e3 : F₃ z = z := by
      refine h₃i _ fun t ht => le_dist_of_norm (x := 1 / 4) (y := 3 / 8) (by linarith) ?_ ?_
      · rw [(q₃ t).1, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      · rw [(q₃ t).2]
        norm_num [abs_of_nonneg]
    have e4 : F₄ z = z := by
      refine h₄i _ fun t ht => le_dist_of_norm (x := 1 / 4) (y := 3 / 8) (by linarith) ?_ ?_
      · rw [(q₄ t).1]
        norm_num [abs_of_nonneg]
      · rw [(q₄ t).2, abs_le]
        constructor <;> linarith [ht.1, ht.2]
    change F₄ (F₃ (F₂ (F₁ z))) = _
    rw [e1, e2, e3, e4]

end PlaneDiffeo
