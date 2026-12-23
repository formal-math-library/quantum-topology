import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Real

/-- **Vinogradov's mean value** `J_{s,k}(X)`: the integral over the unit cube `[0,1)^k` of
`|∑_{1 ≤ n ≤ X} e(α₁ n + ⋯ + α_k n^k)|^{2s}`, where `e(x) = exp(2πix)` and `α j` is the
coefficient of `n ^ (j + 1)`. It equals the number of integer solutions with all entries in
`[1, X]` of the Vinogradov system `∑ᵢ xᵢ^j = ∑ᵢ yᵢ^j` (`1 ≤ j ≤ k`, `s` unknowns on each side);
that equality is not claimed here.

Defined for all `s k : ℕ` and `X : ℝ`: `J_{0,k}(X) = 1`, `J_{s,0}(X) = ⌊X⌋₊ ^ (2s)`, and the sum
is empty for `X < 1`, each as the counting description gives.

Original citation: Vaughan, The Hardy–Littlewood Method.
See more: Bourgain–Demeter–Guth, Proof of the main conjecture in Vinogradov's mean value theorem for
degrees higher than three, arXiv:1512.01565, Section 1 (definition of `J_{s,k}(P)`).
Catalogue: nt-def-vinogradov-mean-value. -/
noncomputable def vinogradovMeanValue (s k : ℕ) (X : ℝ) : ℝ :=
  ∫ α in Set.univ.pi (fun _ : Fin k => Set.Ico (0 : ℝ) 1),
    ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        Complex.exp (2 * π * Complex.I *
          ((∑ j : Fin k, α j * (n : ℝ) ^ ((j : ℕ) + 1) : ℝ) : ℂ))‖ ^ (2 * s)
