/-
Push-pull quantization of a correspondence of measure spaces, with kernel `e^{iS}`.
-/
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Push-pull quantization with kernel

A bordism `X : Y₀ → Y₁` gives a correspondence `F_{Y₀} ←s− F_X −t→ F_{Y₁}` of spaces of fields:
the two legs restrict a field on `X` to the incoming and to the outgoing boundary.  Given the
classical action `S : F_X → ℂ` and measures on the three spaces, the quantization of `X` is the
linear map `t_* ∘ e^{iS} ∘ s^* : L²(F_{Y₀}) → L²(F_{Y₁})`: a function is pulled back along `s`,
multiplied by `e^{iS}` and integrated along `t`.

## Main definitions

* `MeasureTheory.IsPushPullWithKernel`: a linear map `Z : L²(Y₀, μ₀) → L²(Y₁, μ₁)` is the
  push-pull quantization with kernel `e^{iS}` of a correspondence `Y₀ ←s− Φ −t→ Y₁`.
-/

namespace MeasureTheory

variable {Φ Y₀ Y₁ : Type*} [MeasurableSpace Φ] [MeasurableSpace Y₀] [MeasurableSpace Y₁]

/-- The linear map `Z : L²(Y₀, μ₀) → L²(Y₁, μ₁)` is the *push-pull quantization*
`t_* ∘ e^{iS} ∘ s^*` of the correspondence `Y₀ ←s− Φ −t→ Y₁` with action `S : Φ → ℂ`, for the
measures `μ` on `Φ`, `μ₀` on `Y₀` and `μ₁` on `Y₁`: for all square-integrable functions `f` on
`Y₀` and `g` on `Y₁`,

`⟨ḡ, Z f⟩ = ∫ g(t φ) · f(s φ) · e^{iS(φ)} dμ(φ)`,

where the integrand on the right is integrable and the inner product is that of `L²(Y₁, μ₁)`,
conjugate-linear in its first argument, so that the left side is `∫ g · Z f dμ₁`.

For a bordism `X : Y₀ → Y₁` of a field theory, `Φ` is the space of fields on `X`, the spaces
`Y₀` and `Y₁` are the spaces of fields on the incoming and on the outgoing boundary, `s` and `t`
restrict a field to them, and `S` is the classical action.  Here the three spaces are any
measurable spaces, with any two maps and any function `S`.  The identity is asked of functions
and not of their classes in `L²`, so it holds for some `Z` only if its right side does not depend
on the functions chosen in the two classes.  It leaves at most one `Z`.  When both boundaries
are empty, so that `Y₀` and `Y₁` are a point of mass `1`, there is a `Z` exactly when `e^{iS}` is
integrable, and it is multiplication by the path integral `∫ e^{iS} dμ`.

See more: freed-remarks-chern-simons p.9
See more: freed-remarks-chern-simons p.8
See more: freed-remarks-chern-simons p.9
Convention: the integral is a Lebesgue integral, asked to exist: the integrand is integrable. -/
def IsPushPullWithKernel (μ : Measure Φ) (μ₀ : Measure Y₀) (μ₁ : Measure Y₁) (s : Φ → Y₀)
    (t : Φ → Y₁) (S : Φ → ℂ) (Z : Lp ℂ 2 μ₀ →ₗ[ℂ] Lp ℂ 2 μ₁) : Prop :=
  ∀ (f : Y₀ → ℂ) (g : Y₁ → ℂ) (hf : MemLp f 2 μ₀) (hg : MemLp g 2 μ₁),
    Integrable (fun φ => g (t φ) * f (s φ) * Complex.exp (Complex.I * S φ)) μ ∧
      inner ℂ (hg.star.toLp (star g)) (Z (hf.toLp f)) =
        ∫ φ, g (t φ) * f (s φ) * Complex.exp (Complex.I * S φ) ∂μ

end MeasureTheory
