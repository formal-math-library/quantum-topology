/-
A planar family of embedded curves that retracts a finger: the tilt homotopy.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The tilt homotopy of a planar curve

Let `σ ↦ (ξ σ, η σ)` be a curve in the plane and `Y` a strictly increasing function of the
parameter. The tilt homotopy `RibbonGraphB.tiltCurve ε ξ η Y` moves every point of the curve
along the line of direction `(ε, 1)` through it, from its height `η σ` to the height `Y σ`:

`tiltCurve ε ξ η Y u σ = (ξ σ + ε * u * (Y σ - η σ), (1 - u) * η σ + u * Y σ)`.

It starts at the curve and ends at a curve whose height `Y` is strictly increasing, so a graph
over the second coordinate.

## Main results

* `RibbonGraphB.injOn_tiltCurve`: the curves of the homotopy are injective if the curve never
  goes weakly to the left and weakly down in the tilted coordinates `(ξ - ε * η, η)`, that is, if
  of two parameters `σ < σ'` the second has the larger value of `ξ - ε * η` or the larger height.
* `RibbonGraphB.deriv_tiltCurve_ne_zero`: they have non-zero velocity wherever the curve ascends
  or moves to the right in the tilted coordinates.

A finger, which runs up, then to the right, then down a long way, to the right and up again,
has these properties for every small `ε > 0`; the homotopy retracts it without leaving the
union of the lines of direction `(ε, 1)` through its points.
-/

open Set
open scoped ContDiff

namespace RibbonGraphB

/-- The tilt homotopy of the planar curve `σ ↦ (ξ σ, η σ)` towards the height function `Y`: at
time `u` the point of parameter `σ` has moved along the line of direction `(ε, 1)` to the height
`(1 - u) * η σ + u * Y σ`. -/
def tiltCurve (ε : ℝ) (ξ η Y : ℝ → ℝ) (u σ : ℝ) : ℝ × ℝ :=
  (ξ σ + ε * u * (Y σ - η σ), (1 - u) * η σ + u * Y σ)

variable {ε : ℝ} {ξ η Y : ℝ → ℝ}

/-- The tilt homotopy starts at the curve. -/
@[simp]
theorem tiltCurve_zero (ε : ℝ) (ξ η Y : ℝ → ℝ) (σ : ℝ) :
    tiltCurve ε ξ η Y 0 σ = (ξ σ, η σ) := by
  simp [tiltCurve]

/-- The tilt homotopy ends at a curve with the height function `Y`. -/
@[simp]
theorem tiltCurve_one (ε : ℝ) (ξ η Y : ℝ → ℝ) (σ : ℝ) :
    tiltCurve ε ξ η Y 1 σ = (ξ σ + ε * (Y σ - η σ), Y σ) := by
  simp [tiltCurve]

/-- **The tilt homotopy is through embedded curves.** Suppose that of any two parameters
`σ < σ'` of the set `I` the second has the larger value of `ξ - ε * η` or the larger height `η`,
and that `Y` is strictly increasing on `I`. Then at every time `u` of `[0, 1]` the curve of the
tilt homotopy is injective on `I`. -/
theorem injOn_tiltCurve {I : Set ℝ}
    (h : ∀ σ ∈ I, ∀ σ' ∈ I, σ < σ' → ξ σ - ε * η σ < ξ σ' - ε * η σ' ∨ η σ < η σ')
    (hY : StrictMonoOn Y I) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    InjOn (tiltCurve ε ξ η Y u) I := by
  have key : ∀ σ ∈ I, ∀ σ' ∈ I, σ < σ' → tiltCurve ε ξ η Y u σ ≠ tiltCurve ε ξ η Y u σ' := by
    intro σ hσ σ' hσ' hlt heq
    have h2 : (1 - u) * η σ + u * Y σ = (1 - u) * η σ' + u * Y σ' := congrArg Prod.snd heq
    have h1 : ξ σ + ε * u * (Y σ - η σ) = ξ σ' + ε * u * (Y σ' - η σ') := congrArg Prod.fst heq
    have hX : ξ σ - ε * η σ = ξ σ' - ε * η σ' := by
      have e : ∀ τ, ξ τ + ε * u * (Y τ - η τ) =
          ξ τ - ε * η τ + ε * ((1 - u) * η τ + u * Y τ) := fun τ => by ring
      rw [e σ, e σ', h2] at h1
      linarith
    have hη : η σ < η σ' := (h σ hσ σ' hσ' hlt).resolve_left (by rw [hX]; exact lt_irrefl _)
    have hYlt : Y σ < Y σ' := hY hσ hσ' hlt
    rcases eq_or_lt_of_le hu.2 with h1u | h1u
    · rw [h1u] at h2
      linarith
    · have h3 : (1 - u) * η σ < (1 - u) * η σ' :=
        mul_lt_mul_of_pos_left hη (sub_pos.2 h1u)
      have h4 : u * Y σ ≤ u * Y σ' := mul_le_mul_of_nonneg_left hYlt.le hu.1
      linarith
  intro σ hσ σ' hσ' heq
  rcases lt_trichotomy σ σ' with hlt | rfl | hlt
  · exact absurd heq (key σ hσ σ' hσ' hlt)
  · rfl
  · exact absurd heq.symm (key σ' hσ' σ hσ hlt)

/-- The tilt homotopy of smooth data is jointly smooth in the time and the parameter. -/
theorem contDiff_tiltCurve (ε : ℝ) (hξ : ContDiff ℝ ∞ ξ) (hη : ContDiff ℝ ∞ η)
    (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => tiltCurve ε ξ η Y z.1 z.2 := by
  have hξ' : ContDiff ℝ ∞ fun z : ℝ × ℝ => ξ z.2 := hξ.comp contDiff_snd
  have hη' : ContDiff ℝ ∞ fun z : ℝ × ℝ => η z.2 := hη.comp contDiff_snd
  have hY' : ContDiff ℝ ∞ fun z : ℝ × ℝ => Y z.2 := hY.comp contDiff_snd
  have hu : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.1 := contDiff_fst
  unfold tiltCurve
  exact (hξ'.add ((contDiff_const.mul hu).mul (hY'.sub hη'))).prodMk
    (((contDiff_const.sub hu).mul hη').add (hu.mul hY'))

/-- The velocity of a curve of the tilt homotopy. -/
theorem hasDerivAt_tiltCurve (ε u : ℝ) {σ : ℝ} {ξ' η' Y' : ℝ} (hξ : HasDerivAt ξ ξ' σ)
    (hη : HasDerivAt η η' σ) (hY : HasDerivAt Y Y' σ) :
    HasDerivAt (tiltCurve ε ξ η Y u)
      (ξ' + ε * u * (Y' - η'), (1 - u) * η' + u * Y') σ := by
  unfold tiltCurve
  exact (hξ.add ((hY.sub hη).const_mul (ε * u))).prodMk
    ((hη.const_mul (1 - u)).add (hY.const_mul u))

/-- **The tilt homotopy is through regular curves.** At a parameter at which the curve ascends,
or moves to the right in the tilted coordinates `(ξ - ε * η, η)`, and at which `Y` has positive
derivative, the curves of the tilt homotopy have non-zero velocity at every time of `[0, 1]`. -/
theorem deriv_tiltCurve_ne_zero {σ : ℝ} {ξ' η' Y' : ℝ} (hξ : HasDerivAt ξ ξ' σ)
    (hη : HasDerivAt η η' σ) (hY : HasDerivAt Y Y' σ) (h : 0 < η' ∨ 0 < ξ' - ε * η')
    (hY' : 0 < Y') {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    deriv (tiltCurve ε ξ η Y u) σ ≠ 0 := by
  rw [(hasDerivAt_tiltCurve ε u hξ hη hY).deriv]
  intro h0
  have h2 : (1 - u) * η' + u * Y' = 0 := congrArg Prod.snd h0
  have h1 : ξ' + ε * u * (Y' - η') = 0 := congrArg Prod.fst h0
  rcases h with hpos | hpos
  · rcases eq_or_lt_of_le hu.2 with h1u | h1u
    · rw [h1u] at h2
      linarith
    · have h3 : 0 < (1 - u) * η' := mul_pos (sub_pos.2 h1u) hpos
      have h4 : 0 ≤ u * Y' := mul_nonneg hu.1 hY'.le
      linarith
  · have e : ξ' + ε * u * (Y' - η') = ξ' - ε * η' + ε * ((1 - u) * η' + u * Y') := by ring
    rw [e, h2] at h1
    linarith

end RibbonGraphB
