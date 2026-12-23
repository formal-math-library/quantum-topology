import Canon.NumberTheory.Automorphic.FunctionField.LFunction
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

noncomputable section

open scoped Topology

namespace PowerSeries

variable {ι : Type*}

/-- The base change L-function `L(π_{F'}, t) = L(π, t) · L(π ⊗ η_{F'/F}, t)` as a formal power
series in `t = q^{-s}`: the Euler product
`∏_{x ∈ |X|} ∏_{α ∈ {α_x, α_x⁻¹}} ∏_{ε ∈ {1, η_x}} (1 - α ε t^{deg x})⁻¹`, for an
everywhere-unramified `π` on `PGL₂(𝔸_F)` with unitary Satake parameters `diag(α_x, α_x⁻¹)` and the
unramified quadratic character `η` with `η_x = η(ϖ_x) = ±1`.
See more: Yun–Zhang, Shtukas and the Taylor expansion of L-functions, Ann. of Math. 186 (2017).
Catalogue: nt-def-base-change-l-function. -/
def baseChangeLFunction (deg : ι → ℕ) (α : ι → ℂˣ) (η : ι → ℤˣ) : PowerSeries ℂ :=
  satakeLFunction deg (fun x => {(α x : ℂ), (((α x)⁻¹ : ℂˣ) : ℂ)}) fun x => {1, ((η x : ℤ) : ℂ)}

end PowerSeries

namespace ComplementaryLemmas

variable {ι : Type*}

/-- The adjoint L-function `L(π, Ad, t)` as a formal power series in `t = q^{-s}`: the Euler product
`∏_{x ∈ |X|} ((1 - α_x² t^{deg x}) (1 - t^{deg x}) (1 - α_x⁻² t^{deg x}))⁻¹`, for an
everywhere-unramified `π` on `PGL₂(𝔸_F)` with Satake parameters `diag(α_x, α_x⁻¹)`.
See more: Z. Yun, W. Zhang, Shtukas and the Taylor expansion of L-functions, Ann. of Math. 186
(2017), §1.
Catalogue: nt-def-base-change-l-function. -/
def adjointLFunction (deg : ι → ℕ) (α : ι → ℂˣ) : PowerSeries ℂ :=
  PowerSeries.satakeLFunction deg
    (fun x => {(α x : ℂ) ^ 2, 1, (((α x)⁻¹ : ℂˣ) : ℂ) ^ 2}) fun _ => {1}

/-- The adjoint L-value `L(π, Ad, 1)`, for `q = #k`: the limit of `L(π, Ad, s) = ∑ₙ aₙ q^{-ns}`, with
`aₙ` the coefficients of `adjointLFunction`, as the real number `s > 1` tends to `1`. For cuspidal
`π` the series converges for `s > 1` and its sum is a rational function of `q^{-s}` without pole at
`s = 1`.
See more: Z. Yun, W. Zhang, Shtukas and the Taylor expansion of L-functions, Ann. of Math. 186
(2017), §1.
Catalogue: nt-def-base-change-l-function. -/
def adjointLValue (q : ℕ) (deg : ι → ℕ) (α : ι → ℂˣ) : ℂ :=
  Filter.limUnder (𝓝[>] (1 : ℝ)) fun s : ℝ =>
    ∑' n : ℕ, PowerSeries.coeff n (adjointLFunction deg α) * ((q : ℂ) ^ (-(s : ℂ))) ^ n

end ComplementaryLemmas

namespace FunctionField

variable {ι : Type*}

/-- The base change L-function `L(π_{F'}, s) = L(π, s) · L(π ⊗ η_{F'/F}, s)` as a function of
`s ∈ ℂ`: the series `∑ₙ aₙ q^{-ns}`, with `aₙ` the coefficients of
`PowerSeries.baseChangeLFunction`, for `q = #k`. Outside absolute convergence the value is
Mathlib's junk `0`. For cuspidal `π` the series is a polynomial in `q^{-s}`.
See more: Yun–Zhang, Shtukas and the Taylor expansion of L-functions, Ann. of Math. 186 (2017).
Catalogue: nt-def-base-change-l-function. -/
def baseChangeLFunction (q : ℕ) (deg : ι → ℕ) (α : ι → ℂˣ) (η : ι → ℤˣ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, PowerSeries.coeff n (PowerSeries.baseChangeLFunction deg α η) * ((q : ℂ) ^ (-s)) ^ n

/-- The normalised base change L-function
`𝓛(π_{F'}, s) = q^{4(g-1)(s-1/2)} L(π_{F'}, s) / L(π, Ad, 1)`
(`= ε(π_{F'}, s)^{-1/2} L(π_{F'}, s) / L(π, Ad, 1)`) for a curve `X` of genus `g` over `𝔽_q`. It is
invariant under `s ↦ 1 - s`, with centre `s = 1/2`.
See more: Z. Yun, W. Zhang, Shtukas and the Taylor expansion of L-functions, Ann. of Math. 186
(2017), §1.
Catalogue: nt-def-base-change-l-function. -/
def normalizedBaseChangeLFunction (q g : ℕ) (deg : ι → ℕ) (α : ι → ℂˣ) (η : ι → ℤˣ)
    (s : ℂ) : ℂ :=
  (q : ℂ) ^ (4 * ((g : ℂ) - 1) * (s - 1 / 2)) * baseChangeLFunction q deg α η s /
    ComplementaryLemmas.adjointLValue q deg α

/-- The `r`-th derivative `𝓛^{(r)}(π_{F'}, 1/2)` of the normalised base change L-function at the
centre `s = 1/2` (for `r = 0`, the central value `𝓛(π_{F'}, 1/2)`).
See more: Yun–Zhang, Shtukas and the Taylor expansion of L-functions, Ann. of Math. 186 (2017).
Catalogue: nt-def-base-change-l-function. -/
def baseChangeLFunctionCentralDeriv (q g : ℕ) (deg : ι → ℕ) (α : ι → ℂˣ) (η : ι → ℤˣ)
    (r : ℕ) : ℂ :=
  iteratedDeriv r (normalizedBaseChangeLFunction q g deg α η) (1 / 2)

end FunctionField
