/-
Bands across a slab of `ℝ³` which turn about their core.
-/
import Canon.Lemmas.Skein.Relative.TransverseExamples
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bands across a slab which turn about their core

The straight band across the slab `|x| ≤ 4` of `ℝ³` may turn about its core, the `x`-axis.  If it
has turned by a multiple of `π` when it reaches the plane `x = 4`, it ends there in the interval in
which the straight band ends.  After an odd number of half turns it runs through this interval in
the other direction.

## Main definitions and results

* `Skein.SlabBand.turnedBand θ`: the band which has turned by the angle `θ x` at the point
  `(x, 0, 0)`.
* `Skein.SlabBand.isRelLinkParam_turnedBand`, `Skein.SlabBand.isTransverseToBoundary_turnedBand`: it
  is the band of a relative framed link.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.SlabBand

/-- The straight band across the slab `|x| ≤ 4` of `ℝ³`, turned about its core: over the point
`(x, 0, 0)` it makes the angle `θ x` with the `y`-axis, towards the `z`-axis. -/
def turnedBand (θ : ℝ → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[8 * p.1 - 4, p.2 / 4 * Real.cos (θ (8 * p.1 - 4)), p.2 / 4 * Real.sin (θ (8 * p.1 - 4))]

variable {θ : ℝ → ℝ}

/-- The first coordinate of the band at `(s, t)` is `8 s - 4`. -/
theorem turnedBand_apply_zero (θ : ℝ → ℝ) (p : ℝ × ℝ) : turnedBand θ p 0 = 8 * p.1 - 4 := by
  simp [turnedBand]

/-- The band is smooth. -/
theorem contDiff_turnedBand (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (turnedBand θ) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => θ (8 * p.1 - 4) :=
    hθ.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · simpa [turnedBand] using (contDiff_const.mul contDiff_fst).sub contDiff_const
  · simpa [turnedBand] using (contDiff_snd.div_const 4).mul (Real.contDiff_cos.comp h)
  · simpa [turnedBand] using (contDiff_snd.div_const 4).mul (Real.contDiff_sin.comp h)

/-- A left inverse of the band: turn its cross-sections back. -/
def turnedBandInv (θ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  ((q 0 + 4) / 8, 4 * (q 1 * Real.cos (θ (q 0)) + q 2 * Real.sin (θ (q 0))))

/-- Turning the cross-sections back gives the parameters of a point of the band. -/
theorem turnedBandInv_turnedBand (θ : ℝ → ℝ) (p : ℝ × ℝ) :
    turnedBandInv θ (turnedBand θ p) = p := by
  obtain ⟨s, t⟩ := p
  have h := Real.cos_sq_add_sin_sq (θ (8 * s - 4))
  simp only [turnedBandInv, turnedBand, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq]
  exact ⟨by ring, by linear_combination t * h⟩

/-- The left inverse of the band is smooth. -/
theorem contDiff_turnedBandInv (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (turnedBandInv θ) := by
  have hi : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact (((hi 0).add contDiff_const).div_const 8).prodMk
    (contDiff_const.mul (((hi 1).mul (Real.contDiff_cos.comp (hθ.comp (hi 0)))).add
      ((hi 2).mul (Real.contDiff_sin.comp (hθ.comp (hi 0))))))

/-- **The band is the rectangle of a relative framed link** of the slab, if it starts in the plane
`x = -4` without having turned and has turned by an angle with sine `0` and cosine `ε` in the plane
`x = 4`: its framed points are those of the straight band, the second one run through with the sign
`ε`. -/
theorem isRelLinkParam_turnedBand (hθ : ContDiff ℝ ∞ θ) (h0 : θ (-4) = 0) {ε : ℝ}
    (hcos : Real.cos (θ 4) = ε) (hsin : Real.sin (θ 4) = 0) :
    IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab ![leftPoint, fun t => rightPoint (ε * t)]
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => turnedBand θ) := by
  have hleft : ∀ t, turnedBand θ (0, t) = leftPoint (-t) := fun t => by
    simp [turnedBand, leftPoint, h0]
  have hright : ∀ t, turnedBand θ (1, t) = rightPoint (ε * t) := fun t => by
    have e : (8 * (1 : ℝ) - 4) = 4 := by norm_num
    simp only [turnedBand, rightPoint, e, hcos, hsin, mul_zero]
    rw [show t / 4 * ε = ε * t / 4 by ring]
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun i => i.elim0,
    fun _ => (contDiff_turnedBand hθ).contMDiff.contMDiffOn,
    fun _ p hp => injective_mfderivWithin_of_leftInverse
      (((contDiff_turnedBand hθ).contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt)
      ((contDiff_turnedBandInv hθ).contMDiff.mdifferentiableAt (by simp))
      (turnedBandInv_turnedBand θ) (uniqueMDiffOn_rect p hp),
    fun j j' p _ p' _ h => ⟨Subsingleton.elim j j',
      Function.LeftInverse.injective (turnedBandInv_turnedBand θ) h⟩,
    fun i => i.elim0, fun _ p hp => ⟨?_, ?_⟩, fun _ => ⟨0, 1, fun t _ => ⟨hleft t, hright t⟩⟩,
    fun i => ⟨0, ?_⟩⟩
  · show |turnedBand θ p 0| ≤ 4
    rw [turnedBand_apply_zero, abs_le]
    exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  · rw [regionBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty, union_empty,
      frontier_slab]
    show |turnedBand θ p 0| = 4 ↔ _
    rw [turnedBand_apply_zero]
    constructor
    · intro h
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 4) |>.1 h with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h) <;> rw [h] <;> norm_num
  · fin_cases i
    · exact Or.inl (by simpa using hleft 0)
    · exact Or.inr (hright 0)

/-- The band is transverse to the boundary of the slab. -/
theorem isTransverseToBoundary_turnedBand (hθ : ContDiff ℝ ∞ θ) :
    IsTransverseToBoundary 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) slab fun _ : Fin 1 => turnedBand θ :=
  isTransverseToBoundary_slab (fun _ => (contDiff_turnedBand hθ).contMDiff.contMDiffOn)
    fun _ => turnedBand_apply_zero θ

end Skein.SlabBand
