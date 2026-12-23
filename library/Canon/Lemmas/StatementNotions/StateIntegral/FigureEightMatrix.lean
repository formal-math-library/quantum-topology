/-
The factorisation of the state integral of the figure-eight knot.
-/
import Canon.Lemmas.StatementNotions.StateIntegral.FigureEightForm
import Canon.StatementNotions.DescendantMatrix

/-!
# The factorisation of the state integral of the figure-eight knot

Dimofte and Garoufalidis's gluing matrices of the figure-eight knot have the state integral that
Garoufalidis, Gu and Mariño write in one variable, and it factorises through their matrix.

## Main results

* `StatementNotions.StateIntegral.stateIntegral_figureEight`: the values of the state integral.
* `StatementNotions.StateIntegral.hasFactorization_figureEight`: its factorisation.
-/

open MeasureTheory AndersenKashaev FigureEightDescendant
open scoped Real

noncomputable section

namespace StatementNotions.StateIntegral

variable {b : ℂ} {W : Fin 2 → ℂ → ℤ → ℂ} {D : NeumannZagierDatum (Fin 2)}

/-- The integrand of the datum in the two variables. -/
theorem stateIntegrand_eq (hA : D.A = !![2, 2; 1, 1]) (hB : D.B = !![1, 1; 1, 0])
    (hν : D.ν = ![2, 1]) (b : ℂ) (m n : ℤ) (z : Fin 2 → ℂ) :
    D.stateIntegrand b (m • ![-1, 0]) (n • ![-1, 0]) z =
      Complex.exp (-(π * Complex.I * (centre b ^ 2 * (D.f 0 + D.f 1)))) *
        pairIntegrand b (m * b + n * b⁻¹) (z 0) (z 1) :=
  integrand_figureEight hA hB hν b m n z

/-- **The state integral of the figure-eight knot** and its descendants are bilinear in the series
of Garoufalidis, Gu and Mariño. -/
theorem stateIntegral_figureEight (hA : D.A = !![2, 2; 1, 1]) (hB : D.B = !![1, 1; 1, 0])
    (hν : D.ν = ![2, 1]) (hW : IsFigureEightMatrix W) (hb : 0 < b.re) (him : b.im ≠ 0) (m n : ℤ)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i)
    (h : Integrable fun t : Fin 2 → ℝ => D.stateIntegrand b (m • ![-1, 0]) (n • ![-1, 0])
      fun i => t i + η i * Complex.I) :
    D.stateIntegral b (m • ![-1, 0]) (n • ![-1, 0]) η =
      -(Complex.I / 2) * Complex.exp (π * Complex.I * (2 * (D.f 0 + D.f 1) - 3) / 4) *
        Complex.exp (π * Complex.I * ((D.f 0 + D.f 1 - 1) / 4) * (b ^ 2 + b⁻¹ ^ 2)) *
          (b⁻¹ ^ 2 * W 1 (Complex.exp (2 * π * Complex.I * b ^ 2)) m *
              W 0 (Complex.exp (2 * π * Complex.I * b⁻¹ ^ 2)) n +
            b⁻¹ ^ 4 * W 0 (Complex.exp (2 * π * Complex.I * b ^ 2)) m *
              W 1 (Complex.exp (2 * π * Complex.I * b⁻¹ ^ 2)) n) :=
  integral_figureEight hB hW hb him m n hη (stateIntegrand_eq hA hB hν b m n) h

/-- **The factorisation** of the state integral of the figure-eight knot. -/
theorem hasFactorization_figureEight (hA : D.A = !![2, 2; 1, 1]) (hB : D.B = !![1, 1; 1, 0])
    (hν : D.ν = ![2, 1]) (hW : IsFigureEightMatrix W) : D.HasFactorization ![-1, 0] W :=
  ⟨by simp [hB, Matrix.det_fin_two], exists_hasSum_figureEight hW,
    exists_form_figureEight hB hW one_ne_zero (fun _ _ _ _ _ _ _ _ => (one_mul _).symm)
      (stateIntegrand_eq hA hB hν)⟩

end StatementNotions.StateIntegral

end
