/-
The slide of the model bigon in straightened coordinates.
-/
import Canon.Lemmas.SurfaceDiagram.BigonModel

/-!
# The slide retracts the finger

In the model of a bigon the picture "cut on the left, pass on the right" consists of the left
cap and of a finger, the two strands of the pass joined at the left crossing.  This file shows
that a horizontal slide retracts the finger: it carries the picture onto the two caps of the
cut.

The slide is horizontal in the coordinates `(x, η)` with `η = y / roundedAbs (bigonGap x)`, in
which the pass is the pair of lines `η = 1` and `η = -1`.

## Main definitions

* `Skein.SurfaceDiagram.bigonStraighten`: the change of coordinates `(x, y) ↦ (x, η)`, a
  homeomorphism of the plane that is smooth in both directions.

## Main results

* `Skein.SurfaceDiagram.bigonStraighten_symm_mem_bigonWindow`: the box `-13/2 ≤ x ≤ 22`,
  `|η| ≤ 2`, which supports the slide, lies inside the window of the model.
* `Skein.SurfaceDiagram.slide_caps_iff`: the statement for the two real coordinates.
* `Skein.SurfaceDiagram.slide_mem_bigonCaps_iff`: a map of the plane that preserves `η` and on
  a strip `|η| ≤ r` with `1 ≤ r` moves `x` by an increasing map of the line, the identity for
  `x ≤ -13/2` and the translation by `12` on `[-11/2, -4]`, carries the picture "cut on the
  left, pass on the right" onto the two caps.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace SurfaceDiagram

/-! ### The straightening -/

/-- The straightening of the model is smooth, as a map of the plane. -/
theorem contDiff_bigonStraighten_toFun :
    ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) =>
      (!₂[z 0, z 1 / roundedAbs (bigonGap (z 0))] : EuclideanSpace ℝ (Fin 2)) := by
  have hR : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => roundedAbs (bigonGap (z 0)) :=
    contDiff_roundedAbs.comp (contDiff_bigonGap.comp (contDiff_plane_apply 0))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using contDiff_plane_apply 0
  · have h1 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) =>
        z 1 / roundedAbs (bigonGap (z 0)) :=
      (contDiff_plane_apply 1).div hR fun z => (roundedAbs_pos _).ne'
    simpa using h1

/-- The inverse of the straightening of the model is smooth, as a map of the plane. -/
theorem contDiff_bigonStraighten_invFun :
    ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) =>
      (!₂[w 0, w 1 * roundedAbs (bigonGap (w 0))] : EuclideanSpace ℝ (Fin 2)) := by
  have hR : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => roundedAbs (bigonGap (w 0)) :=
    contDiff_roundedAbs.comp (contDiff_bigonGap.comp (contDiff_plane_apply 0))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa using contDiff_plane_apply 0
  · have h1 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) =>
        w 1 * roundedAbs (bigonGap (w 0)) :=
      (contDiff_plane_apply 1).mul hR
    simpa using h1

/-- The straightening of the model: `(x, y) ↦ (x, y / roundedAbs (bigonGap x))`.  It carries the
pass to the two horizontal lines `η = 1` and `η = -1`. -/
def bigonStraighten : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun z := !₂[z 0, z 1 / roundedAbs (bigonGap (z 0))]
  invFun w := !₂[w 0, w 1 * roundedAbs (bigonGap (w 0))]
  left_inv z := by
    ext i
    fin_cases i
    · simp
    · simp [div_mul_cancel₀ _ (roundedAbs_pos (bigonGap (z 0))).ne']
  right_inv w := by
    ext i
    fin_cases i
    · simp
    · simp [mul_div_cancel_right₀ _ (roundedAbs_pos (bigonGap (w 0))).ne']
  continuous_toFun := contDiff_bigonStraighten_toFun.continuous
  continuous_invFun := contDiff_bigonStraighten_invFun.continuous

/-- The straightening in coordinates. -/
theorem bigonStraighten_apply (z : EuclideanSpace ℝ (Fin 2)) :
    bigonStraighten z = !₂[z 0, z 1 / roundedAbs (bigonGap (z 0))] :=
  rfl

/-- The inverse of the straightening in coordinates. -/
theorem bigonStraighten_symm_apply (w : EuclideanSpace ℝ (Fin 2)) :
    bigonStraighten.symm w = !₂[w 0, w 1 * roundedAbs (bigonGap (w 0))] :=
  rfl

/-- The straightening is smooth. -/
theorem contDiff_bigonStraighten : ContDiff ℝ ∞ bigonStraighten :=
  contDiff_bigonStraighten_toFun

/-- The inverse of the straightening is smooth. -/
theorem contDiff_bigonStraighten_symm : ContDiff ℝ ∞ bigonStraighten.symm :=
  contDiff_bigonStraighten_invFun

/-- The box that supports the slide lies, in the original coordinates, inside the window.
(`roundedAbs (bigonGap x) ≤ sqrt (16² + 1) < 17` for `-13/2 ≤ x ≤ 22`.) -/
theorem bigonStraighten_symm_mem_bigonWindow {w : EuclideanSpace ℝ (Fin 2)}
    (h : -13 / 2 ≤ w 0 ∧ w 0 ≤ 22 ∧ |w 1| ≤ 2) : bigonStraighten.symm w ∈ bigonWindow := by
  obtain ⟨h1, h2, h3⟩ := h
  have hx : |w 0| ≤ 22 := abs_le.2 ⟨by linarith, h2⟩
  have hs0 := softAbs_nonneg (w 0)
  have hs : softAbs (w 0) ≤ 22 := by
    have h4 : softAbs (w 0) ≤ softAbs 22 :=
      softAbs_le_softAbs (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < 22)])
    rwa [softAbs_of_two_le_abs (x := 22) (by rw [abs_of_pos] <;> norm_num),
      abs_of_pos (by norm_num : (0 : ℝ) < 22)] at h4
  have hR := roundedAbs_sq_le (bigonGap (w 0))
  have hR0 := roundedAbs_pos (bigonGap (w 0))
  have hR17 : roundedAbs (bigonGap (w 0)) < 17 := by
    unfold bigonGap at hR ⊢
    nlinarith
  rw [bigonStraighten_symm_apply]
  refine ⟨?_, ?_⟩
  · simpa using lt_of_le_of_lt hx (by norm_num)
  · have h5 : |w 1 * roundedAbs (bigonGap (w 0))| < 34 := by
      rw [abs_mul, abs_of_pos hR0]
      nlinarith [abs_nonneg (w 1)]
    simpa using h5

/-! ### The two pictures in straightened coordinates -/

/-- In straightened coordinates a point lies on the two caps when `6 < |x|` and
`|x| - 6 = roundedAbs (η * roundedAbs (bigonGap x))`. -/
theorem bigonStraighten_symm_mem_bigonCaps_iff (w : EuclideanSpace ℝ (Fin 2)) :
    bigonStraighten.symm w ∈ bigonCaps ↔
      6 < |w 0| ∧ |w 0| - 6 = roundedAbs (w 1 * roundedAbs (bigonGap (w 0))) := by
  rw [bigonStraighten_symm_apply]
  simp [bigonCaps]

/-- In straightened coordinates a point lies on the picture "cut on the left, pass on the right"
when `x < 0` and `|bigonGap x| = roundedAbs (η * roundedAbs (bigonGap x))`, or `0 ≤ x` and
`|η| = 1`. -/
theorem bigonStraighten_symm_mem_bigonMixed_iff (w : EuclideanSpace ℝ (Fin 2)) :
    bigonStraighten.symm w ∈ bigonMixed bigonCut bigonPass ↔
      (w 0 < 0 ∧ |bigonGap (w 0)| = roundedAbs (w 1 * roundedAbs (bigonGap (w 0)))) ∨
        (0 ≤ w 0 ∧ |w 1| = 1) := by
  have hR := roundedAbs_pos (bigonGap (w 0))
  have h1 : |w 1| * |roundedAbs (bigonGap (w 0))| = roundedAbs (bigonGap (w 0)) ↔
      |w 1| = 1 := by
    rw [abs_of_pos hR]
    constructor
    · intro h
      have h2 : (|w 1| - 1) * roundedAbs (bigonGap (w 0)) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · linarith
    · intro h
      rw [h, one_mul]
  rw [bigonStraighten_symm_apply]
  simp [bigonMixed, bigonCut, bigonPass, h1]

/-- Where the gap is at least `2`, a point with the second straightened coordinate `η` is at
the height of the gap exactly when `|η| = 1`. -/
theorem eq_roundedAbs_mul_iff {g η : ℝ} (hg : 2 ≤ g) : g = roundedAbs (η * g) ↔ |η| = 1 := by
  constructor
  · intro h
    have h1 := roundedAbs_sq_le (η * g)
    rw [← h] at h1
    have h2 : 2 ≤ η * g * (η * g) := by nlinarith
    rw [roundedAbs_eq_abs h2, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < g)] at h
    have h3 : (|η| - 1) * g = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · linarith
  · intro h
    have h1 : η * η = 1 := by rw [← abs_mul_abs_self, h, one_mul]
    have h2 : 2 ≤ η * g * (η * g) := by
      rw [show η * g * (η * g) = η * η * (g * g) by ring, h1, one_mul]
      nlinarith
    rw [roundedAbs_eq_abs h2, abs_mul, h, one_mul, abs_of_pos (by linarith)]

/-- In straightened coordinates no point of a cut has `1 < |η|`. -/
theorem abs_ne_roundedAbs_mul {b η : ℝ} (hη : 1 < |η|) :
    |b| ≠ roundedAbs (η * roundedAbs b) := by
  have h1 := abs_le_roundedAbs (η * roundedAbs b)
  have h2 := abs_le_roundedAbs b
  have h3 := roundedAbs_pos b
  rw [abs_mul, abs_of_pos h3] at h1
  have h4 : roundedAbs b < |η| * roundedAbs b := by nlinarith
  exact ne_of_lt (by linarith)

/-- **The slide retracts the finger, in straightened coordinates.**  An increasing map `θ` of
the line that is the identity for `x ≤ -13/2` and the translation by `12` on `[-11/2, -4]`
carries, at every height `η`, the picture "cut on the left, pass on the right" onto the two
caps. -/
theorem slide_caps_iff {θ : ℝ → ℝ} (hθ : StrictMono θ) (hθ₁ : ∀ x, x ≤ -13 / 2 → θ x = x)
    (hθ₂ : ∀ x, -11 / 2 ≤ x → x ≤ -4 → θ x = x + 12) (x η : ℝ) :
    (6 < |θ x| ∧ |θ x| - 6 = roundedAbs (η * roundedAbs (bigonGap (θ x)))) ↔
      (x < 0 ∧ |bigonGap x| = roundedAbs (η * roundedAbs (bigonGap x))) ∨ (0 ≤ x ∧ |η| = 1) := by
  rcases le_or_gt x (-13 / 2) with h1 | h1
  · -- on the left of the box nothing moves, and both pictures are the left cap
    rw [hθ₁ x h1]
    have hb : |bigonGap x| = -x - 6 := by
      rw [bigonGap_of_le (by linarith), abs_of_pos (by linarith)]
    rw [abs_of_neg (by linarith : x < 0), hb]
    constructor
    · rintro ⟨-, h⟩
      exact Or.inl ⟨by linarith, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact ⟨by linarith, h⟩
      · linarith
  rcases lt_or_ge x (-11 / 2) with h2 | h2
  · -- the gap between the left cap and the finger: no point of either picture
    have h3 : -13 / 2 < θ x := by
      have := hθ h1
      rwa [hθ₁ _ le_rfl] at this
    have h4 : θ x < 13 / 2 := by
      have := hθ h2
      rw [hθ₂ _ le_rfl (by norm_num)] at this
      linarith
    refine iff_of_false ?_ ?_
    · rintro ⟨-, h⟩
      have h5 := one_le_roundedAbs (η * roundedAbs (bigonGap (θ x)))
      have h6 : |θ x| < 13 / 2 := abs_lt.2 ⟨by linarith, h4⟩
      linarith
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · have h5 := one_le_roundedAbs (η * roundedAbs (bigonGap x))
        have h6 : |bigonGap x| < 1 / 2 := by
          rw [bigonGap_of_le (by linarith)]
          exact abs_lt.2 ⟨by linarith, by linarith⟩
        linarith
      · linarith
  rcases le_or_gt x (-4) with h3 | h3
  · -- the finger is translated onto the right cap
    rw [hθ₂ x h2 h3, bigonGap_of_le (by linarith : x ≤ -2),
      bigonGap_of_ge (by linarith : (2 : ℝ) ≤ x + 12), abs_of_pos (by linarith : 0 < x + 12),
      abs_of_neg (by linarith : -x - 6 < 0)]
    have h4 : roundedAbs (-x - 6) = roundedAbs (x + 12 - 6) := by
      rw [← roundedAbs_neg]
      congr 1
      ring
    rw [h4]
    constructor
    · rintro ⟨-, h⟩
      exact Or.inl ⟨by linarith, by linarith⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact ⟨by linarith, by linarith⟩
      · linarith
  · -- on the right of the finger both pictures are the two lines `|η| = 1`
    have h4 : 8 < θ x := by
      have := hθ h3
      rw [hθ₂ _ (by norm_num) le_rfl] at this
      linarith
    have h5 : bigonGap (θ x) = θ x - 6 := bigonGap_of_ge (by linarith)
    have h6 : roundedAbs (θ x - 6) = θ x - 6 := by
      rw [roundedAbs_eq_abs (by nlinarith), abs_of_pos (by linarith)]
    have hL : (6 < |θ x| ∧ |θ x| - 6 = roundedAbs (η * roundedAbs (bigonGap (θ x)))) ↔
        |η| = 1 := by
      rw [h5, h6, abs_of_pos (by linarith : 0 < θ x)]
      rw [eq_roundedAbs_mul_iff (by linarith : (2 : ℝ) ≤ θ x - 6)]
      exact and_iff_right (by linarith)
    rw [hL]
    rcases lt_or_ge x 0 with h7 | h7
    · have h8 : bigonGap x ≤ -2 := by
        rcases le_or_gt |x| 2 with h9 | h9
        · linarith [bigonGap_le_of_abs_le h9]
        · have h10 : x ≤ -2 := by
            rcases lt_abs.1 h9 with h11 | h11
            · linarith
            · linarith
          rw [bigonGap_of_le h10]
          linarith
      have h9 : |bigonGap x| = -bigonGap x := abs_of_neg (by linarith)
      have h10 : roundedAbs (bigonGap x) = -bigonGap x := by
        rw [roundedAbs_eq_abs (by nlinarith), h9]
      rw [h9, h10, eq_roundedAbs_mul_iff (by linarith : (2 : ℝ) ≤ -bigonGap x)]
      constructor
      · intro h
        exact Or.inl ⟨h7, h⟩
      · rintro (⟨-, h⟩ | ⟨-, h⟩)
        · exact h
        · exact h
    · constructor
      · intro h
        exact Or.inr ⟨h7, h⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · linarith
        · exact h

/-- **The slide retracts the finger.**  In straightened coordinates `(x, η)`, a map of the plane
which preserves `η` and on a strip `|η| ≤ r` with `1 ≤ r` moves `x` by an increasing map `θ` of
the line that is the identity for `x ≤ -13/2` and the translation by `12` on `[-11/2, -4]`,
carries the picture "cut on the left, pass on the right" (the left cap and a finger with its tip
at `(-5, 0)`) onto the two caps.  Both pictures lie in the strip `|η| ≤ 1`. -/
theorem slide_mem_bigonCaps_iff
    (G : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯
      (ℝ × EuclideanSpace ℝ (Fin 2))) (θ : ℝ → ℝ)
    (hθ : StrictMono θ) (hθ₁ : ∀ x, x ≤ -13 / 2 → θ x = x)
    (hθ₂ : ∀ x, -11 / 2 ≤ x → x ≤ -4 → θ x = x + 12)
    (hG2 : ∀ z, (G (1, z)).2 1 = z 1) {r : ℝ} (hr : 1 ≤ r)
    (hG3 : ∀ z, |z 1| ≤ r → (G (1, z)).2 0 = θ (z 0)) (w : EuclideanSpace ℝ (Fin 2)) :
    bigonStraighten.symm (G (1, w)).2 ∈ bigonCaps ↔
      bigonStraighten.symm w ∈ bigonMixed bigonCut bigonPass := by
  rw [bigonStraighten_symm_mem_bigonCaps_iff, bigonStraighten_symm_mem_bigonMixed_iff, hG2]
  by_cases hη : |w 1| ≤ r
  · rw [hG3 w hη]
    exact slide_caps_iff hθ hθ₁ hθ₂ (w 0) (w 1)
  · have hη' : 1 < |w 1| := by linarith [not_le.1 hη]
    refine iff_of_false ?_ ?_
    · rintro ⟨h6, h⟩
      have hb : bigonGap ((G (1, w)).2 0) = |(G (1, w)).2 0| - 6 :=
        bigonGap_of_two_le_abs (by linarith)
      refine abs_ne_roundedAbs_mul (b := bigonGap ((G (1, w)).2 0)) hη' ?_
      rw [← h, hb, abs_of_pos (by linarith)]
    · rintro (⟨-, h⟩ | ⟨-, h⟩)
      · exact abs_ne_roundedAbs_mul hη' h
      · linarith

end SurfaceDiagram

end Skein
