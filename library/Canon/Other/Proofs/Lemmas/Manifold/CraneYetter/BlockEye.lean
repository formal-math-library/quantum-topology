import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Frames along a curve as seen by the eye

A curve with regular shadow has across it the left of its shadow and the direction to the eye. A
non-zero complex number `g` turns this into a frame whose orientation with the velocity is always
positive, and which is linear in the place across. Such a frame mixes with a positively oriented
frame as soon as one mixed volume is not negative.

## Main definitions

* `Canon.CraneYetter.tripleVolume`, `eyeFrame`, `mixedVolume`;
* `Canon.CraneYetter.axisChart`: the chart of a curve and two fields across it.

## Main results

* `Canon.CraneYetter.tripleVolume_eye`, `tripleVolume_blend_pos`;
* `Canon.CraneYetter.fderiv_axisChart_injective`.
-/

open Set Complex
open scoped ContDiff

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The volume spanned by three vectors, with its sign. -/
def tripleVolume (a b c : E) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- The left of a velocity in the shadow. -/
def shadowLeft (c : E) : E := !₂[-c 1, c 0, 0]

/-- The length of the vector to the eye. -/
def eyeHeight : ℝ := 1 / 40

/-- The vector across a velocity of a complex number: its real part to the left, its imaginary
part to the eye. -/
def eyeFrame (g : ℂ) (c : E) : E := g.re • shadowLeft c + g.im • !₂[0, 0, eyeHeight]

/-- The mixed volume of a frame `a, b` across `c` and the frame of `g`. -/
def mixedVolume (c a b : E) (g : ℂ) : ℝ :=
  tripleVolume c a (eyeFrame (g * I) c) + tripleVolume c (eyeFrame g c) b

/-- The chart of a curve with two fields across it. -/
def axisChart (γ A B : ℝ → E) (p : E) : E := γ (p 0) + p 1 • A (p 0) + p 2 • B (p 0)

/-- The frame of a non-zero number is positively oriented on a regular shadow. -/
theorem tripleVolume_eye (g : ℂ) (c : E) :
    tripleVolume c (eyeFrame g c) (eyeFrame (g * I) c) =
      normSq g * (c 0 ^ 2 + c 1 ^ 2) * eyeHeight := by
  simp [tripleVolume, eyeFrame, shadowLeft, normSq_apply]
  ring

/-- The frame of a number mixes with a positively oriented frame whose mixed volume with it is
not negative. -/
theorem tripleVolume_blend_pos {c a b : E} {g : ℂ} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hab : 0 < tripleVolume c a b) (hm : 0 ≤ mixedVolume c a b g) (hg : g ≠ 0)
    (hc : c 0 ≠ 0 ∨ c 1 ≠ 0) :
    0 < tripleVolume c ((1 - τ) • a + τ • eyeFrame g c)
      ((1 - τ) • b + τ • eyeFrame (g * I) c) := by
  have he : tripleVolume c ((1 - τ) • a + τ • eyeFrame g c)
      ((1 - τ) • b + τ • eyeFrame (g * I) c) = (1 - τ) ^ 2 * tripleVolume c a b +
        τ * (1 - τ) * mixedVolume c a b g +
          τ ^ 2 * (normSq g * (c 0 ^ 2 + c 1 ^ 2) * eyeHeight) := by
    rw [← tripleVolume_eye]
    simp [tripleVolume, mixedVolume]
    ring
  rw [he]
  have hZ : 0 < eyeHeight := by norm_num [eyeHeight]
  have hN : 0 < normSq g * (c 0 ^ 2 + c 1 ^ 2) * eyeHeight := by
    refine mul_pos (mul_pos (normSq_pos.2 hg) ?_) hZ
    rcases hc with h | h <;> positivity
  have hmid : 0 ≤ τ * (1 - τ) * mixedVolume c a b g :=
    mul_nonneg (mul_nonneg hτ.1 (by linarith [hτ.2])) hm
  rcases eq_or_ne τ 1 with rfl | h
  · linarith
  · have : 0 < (1 - τ) ^ 2 * tripleVolume c a b := by
      have : (0 : ℝ) < 1 - τ := sub_pos.2 (lt_of_le_of_ne hτ.2 h)
      positivity
    have : 0 ≤ τ ^ 2 * (normSq g * (c 0 ^ 2 + c 1 ^ 2) * eyeHeight) := by positivity
    linarith

/-- Vectors of non-zero volume are independent. -/
theorem eq_zero_of_tripleVolume_ne_zero {a b c : E} (h : tripleVolume a b c ≠ 0) {x y z : ℝ}
    (e : x • a + y • b + z • c = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hi : ∀ i, x * a i + y * b i + z * c i = 0 := fun i => by
    simpa using congrArg (fun v : E => v i) e
  refine ⟨?_, ?_, ?_⟩ <;>
    refine (mul_eq_zero.1 (?_ : _ * tripleVolume a b c = 0)).resolve_right h
  · simp only [tripleVolume]
    linear_combination (b 1 * c 2 - b 2 * c 1) * hi 0 - (b 0 * c 2 - b 2 * c 0) * hi 1 +
      (b 0 * c 1 - b 1 * c 0) * hi 2
  · simp only [tripleVolume]
    linear_combination -(a 1 * c 2 - a 2 * c 1) * hi 0 + (a 0 * c 2 - a 2 * c 0) * hi 1 -
      (a 0 * c 1 - a 1 * c 0) * hi 2
  · simp only [tripleVolume]
    linear_combination (a 1 * b 2 - a 2 * b 1) * hi 0 - (a 0 * b 2 - a 2 * b 0) * hi 1 +
      (a 0 * b 1 - a 1 * b 0) * hi 2

theorem contDiff_axisChart {γ A B : ℝ → E} (hγ : ContDiff ℝ ∞ γ) (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (axisChart γ A B) := by
  have h : ∀ i, ContDiff ℝ ∞ fun p : E => p i := fun i => by fun_prop
  exact ((hγ.comp (h 0)).add ((h 1).smul (hA.comp (h 0)))).add ((h 2).smul (hB.comp (h 0)))

theorem axisChart_axis (γ A B : ℝ → E) (x : ℝ) : axisChart γ A B !₂[x, 0, 0] = γ x := by
  simp [axisChart]

/-- Where the velocity and the two fields are independent the chart is immersed on the axis. -/
theorem fderiv_axisChart_injective {γ A B : ℝ → E} {x : ℝ} (hγ : DifferentiableAt ℝ γ x)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (h : tripleVolume (deriv γ x) (A x) (B x) ≠ 0) :
    Function.Injective (fderiv ℝ (axisChart γ A B) !₂[x, 0, 0]) := by
  set q : E := !₂[x, 0, 0]
  have hp : ∀ i, HasFDerivAt (fun p : E => p i) (EuclideanSpace.proj (𝕜 := ℝ) i) q := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hq : q 0 = x ∧ q 1 = 0 ∧ q 2 = 0 := by simp [q]
  have d0 : ∀ {f : ℝ → E}, DifferentiableAt ℝ f x → HasFDerivAt (fun p : E => f (p 0))
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (deriv f x)) q := fun {f} hf => by
    have h1 : HasDerivAt f (deriv f x) (q 0) := hq.1 ▸ hf.hasDerivAt
    refine (h1.hasFDerivAt.comp q (hp 0)).congr_fderiv ?_
    ext z; simp
  have hF := ((d0 hγ).add ((hp 1).smul (d0 hA))).add ((hp 2).smul (d0 hB))
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  rw [show fderiv ℝ (axisChart γ A B) q = _ from hF.fderiv] at hz
  simp [hq] at hz
  obtain ⟨h0, h1, h2⟩ := eq_zero_of_tripleVolume_ne_zero h hz
  ext i
  fin_cases i <;> simp [h0, h1, h2]

end Canon.CraneYetter

end
