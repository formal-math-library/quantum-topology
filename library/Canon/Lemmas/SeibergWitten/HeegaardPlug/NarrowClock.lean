/-
Integrals over the pages of a narrow strip that are weighted by functions of time.
-/
import Canon.Geometry.Manifold.SymmetricProduct.Coordinates
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The clocks of the narrow pages

Maps of a narrow strip to a symmetric product are measured by sums of functions over the points,
weighted by the two coordinates of the strip.  A similarity of the plane carries these integrals to
those over the whole strip.

## Main result

* `SeibergWitten.HeegaardPlug.integral_narrow_clock`: the change of variables.
-/

open Complex MeasureTheory Set SymmetricProductSpace

namespace SeibergWitten.HeegaardPlug

/-- **The clocks of the narrow pages** are those of the pages over the whole strip. -/
theorem integral_narrow_clock {S : Type*} [TopologicalSpace S] {g : ℕ} {l c ε : ℝ} (hl : 0 < l)
    {α β : ℝ → ℝ} (h : ∀ x, α x ≠ 0 → l * x + c ∈ Ioo ε (1 - ε)) (k : S → ℝ)
    (U : ℂ → SymmetricProductSpace S g) :
    ∫ ζ in {ζ : ℂ | ζ.re ∈ Ioo ε (1 - ε)}, β (ζ.im / l) * ((points (U ζ)).map fun s =>
      -l⁻¹ ^ 2 * α ((ζ.re - c) / l) * k s).sum =
        -∫ ζ : ℂ, α ζ.re * β ζ.im * ((points (U (l * ζ + c))).map k).sum := by
  let H (ζ : ℂ) : ℝ := α ζ.re * β ζ.im * ((points (U (l * ζ + c))).map k).sum
  have h1 (ζ : ℂ) : β (ζ.im / l) * ((points (U ζ)).map fun s =>
      -l⁻¹ ^ 2 * α ((ζ.re - c) / l) * k s).sum = -l⁻¹ ^ 2 * H (l⁻¹ • (ζ - c)) := by
    have h2 : (l : ℂ) * (l⁻¹ • (ζ - c)) + c = ζ := by
      rw [← real_smul, smul_inv_smul₀ hl.ne', sub_add_cancel]
    simp only [H, h2, Multiset.sum_map_mul_left, smul_re, smul_im, sub_re, sub_im, ofReal_re,
      ofReal_im, sub_zero, smul_eq_mul, ← div_eq_inv_mul]
    ring
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ => ?_]
  · simp only [h1, integral_const_mul]
    rw [integral_sub_right_eq_self fun ζ => H (l⁻¹ • ζ), Measure.integral_comp_inv_smul,
      finrank_real_complex, abs_sq, smul_eq_mul]
    field_simp
    rfl
  · have h2 : α ((ζ.re - c) / l) = 0 := by_contra fun h2 => hζ (by
      simpa [mul_div_cancel₀ _ hl.ne'] using h _ h2)
    simp [h2]

end SeibergWitten.HeegaardPlug
