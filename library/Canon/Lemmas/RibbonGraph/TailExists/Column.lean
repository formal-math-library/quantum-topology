/-
A column of a surface in space: heights, horizontal positions and horizontal tangent vectors along
it, for the existence of tails of the coupons of a ribbon diagram.
-/
import Canon.Lemmas.RibbonGraph.TailExists.Band
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# A column of a surface in space

Points of space are triples `(x, y, t)` with the height `t` last. For a map `κ` of the plane into
space and a column `x₀` of the plane, this file studies the curve `t ↦ κ (x₀, t)`:

* `RibbonGraphB.TailExists.colHeight`, `colPos`: its height and its horizontal position;
* `RibbonGraphB.TailExists.horRuling`: the horizontal tangent vector of the surface at the points
  of the column, `∂₂h • ∂₁κ - ∂₁h • ∂₂κ` for the height `h` of `κ`.

The horizontal tangent vector does not vanish where `κ` is an immersion and the height grows along
the column, and a continuous linear map of the plane into space that sends the first basis vector
to a horizontal non-zero vector and the second to a vector that is not horizontal is injective.
-/

open Set
open scoped ContDiff

noncomputable section

namespace RibbonGraphB.TailExists

variable (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (x₀ : ℝ)

/-- The height of the surface `κ` along the column `x₀`. -/
def colHeight (t : ℝ) : ℝ :=
  (κ (x₀, t)).2.2

/-- The horizontal position of the surface `κ` along the column `x₀`. -/
def colPos (t : ℝ) : ℝ × ℝ :=
  ((κ (x₀, t)).1, (κ (x₀, t)).2.1)

/-- The horizontal tangent vector of the surface `κ` at the point `(x₀, t)` of the column `x₀`:
the vector `∂₂h • ∂₁κ - ∂₁h • ∂₂κ`, where `h` is the height of `κ`. -/
def horRuling (t : ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ κ (x₀, t) ((fderiv ℝ κ (x₀, t) (0, 1)).2.2, -(fderiv ℝ κ (x₀, t) (1, 0)).2.2)

variable {κ x₀}

theorem contDiff_col (hκ : ContDiff ℝ ∞ κ) : ContDiff ℝ ∞ fun t : ℝ => κ (x₀, t) :=
  hκ.comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_colHeight (hκ : ContDiff ℝ ∞ κ) : ContDiff ℝ ∞ (colHeight κ x₀) :=
  contDiff_snd.comp (contDiff_snd.comp (contDiff_col hκ))

theorem contDiff_colPos (hκ : ContDiff ℝ ∞ κ) : ContDiff ℝ ∞ (colPos κ x₀) :=
  (contDiff_fst.comp (contDiff_col hκ)).prodMk
    (contDiff_fst.comp (contDiff_snd.comp (contDiff_col hκ)))

/-- The velocity of the column. -/
theorem hasDerivAt_col {t : ℝ} (hκ : DifferentiableAt ℝ κ (x₀, t)) :
    HasDerivAt (fun s : ℝ => κ (x₀, s)) (fderiv ℝ κ (x₀, t) (0, 1)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (x₀, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x₀).prodMk (hasDerivAt_id t)
  exact hκ.hasFDerivAt.comp_hasDerivAt t h1

/-- The growth of the height along the column. -/
theorem hasDerivAt_colHeight {t : ℝ} (hκ : DifferentiableAt ℝ κ (x₀, t)) :
    HasDerivAt (colHeight κ x₀) (fderiv ℝ κ (x₀, t) (0, 1)).2.2 t := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (κ (x₀, t)) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  exact h1.comp_hasDerivAt t (hasDerivAt_col hκ)

theorem deriv_colHeight {t : ℝ} (hκ : DifferentiableAt ℝ κ (x₀, t)) :
    deriv (colHeight κ x₀) t = (fderiv ℝ κ (x₀, t) (0, 1)).2.2 :=
  (hasDerivAt_colHeight hκ).deriv

/-- A continuous linear map of the plane is determined by its values at the two basis vectors. -/
theorem clm_apply_eq (L : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) (a b : ℝ) :
    L (a, b) = a • L (1, 0) + b • L (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

/-- The horizontal tangent vector in terms of the two partial derivatives. -/
theorem horRuling_eq (t : ℝ) :
    horRuling κ x₀ t = (fderiv ℝ κ (x₀, t) (0, 1)).2.2 • fderiv ℝ κ (x₀, t) (1, 0) -
      (fderiv ℝ κ (x₀, t) (1, 0)).2.2 • fderiv ℝ κ (x₀, t) (0, 1) := by
  rw [horRuling, clm_apply_eq, neg_smul, sub_eq_add_neg]

/-- The horizontal tangent vector is horizontal. -/
theorem horRuling_height (t : ℝ) : (horRuling κ x₀ t).2.2 = 0 := by
  rw [horRuling_eq]
  simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
  ring

/-- The horizontal tangent vector does not vanish at a point of the column where `κ` is an
immersion and the height is not stationary along the column. -/
theorem horRuling_ne_zero {t : ℝ} (hinj : Function.Injective (fderiv ℝ κ (x₀, t)))
    (hup : (fderiv ℝ κ (x₀, t) (0, 1)).2.2 ≠ 0) : horRuling κ x₀ t ≠ 0 := by
  intro h
  have h0 := (injective_iff_map_eq_zero (fderiv ℝ κ (x₀, t))).1 hinj _ h
  exact hup (congrArg Prod.fst h0)

theorem contDiff_horRuling (hκ : ContDiff ℝ ∞ κ) : ContDiff ℝ ∞ (horRuling κ x₀) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => fderiv ℝ κ (x₀, t) :=
    (hκ.fderiv_right (m := ∞) (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have h2 : ∀ v : ℝ × ℝ, ContDiff ℝ ∞ fun t : ℝ => (fderiv ℝ κ (x₀, t) v).2.2 := fun v =>
    contDiff_snd.comp (contDiff_snd.comp (h1.clm_apply contDiff_const))
  exact h1.clm_apply ((h2 (0, 1)).prodMk (h2 (1, 0)).neg)

/-- A continuous linear map of the plane into space that sends the first basis vector to a
non-zero horizontal vector and the second one to a vector that is not horizontal is injective. -/
theorem injective_of_horizontal (L : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) (h1 : (L (1, 0)).2.2 = 0)
    (h1' : L (1, 0) ≠ 0) (h2 : (L (0, 1)).2.2 ≠ 0) : Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ hab
  rw [clm_apply_eq] at hab
  have hb : b = 0 := by
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hab
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, h1, mul_zero, zero_add,
      Prod.snd_zero] at this
    exact (mul_eq_zero.1 this).resolve_right h2
  have ha : a = 0 := by
    rw [hb, zero_smul, add_zero] at hab
    exact (smul_eq_zero.1 hab).resolve_right h1'
  rw [ha, hb]
  rfl

end RibbonGraphB.TailExists

end
