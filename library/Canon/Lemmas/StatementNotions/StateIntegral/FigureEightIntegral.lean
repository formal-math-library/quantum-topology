/-
The state integral of the figure-eight knot in terms of its series.
-/
import Canon.KnotResurgence.NeumannZagier
import Canon.Lemmas.KnotResurgence.FigureEightQuads
import Canon.Lemmas.StatementNotions.StateIntegral.FigureEightBlocks
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The state integral of the figure-eight knot

The integral over a plane that Dimofte and Garoufalidis attach to their gluing matrices of the
figure-eight knot, with monomials in the first shape and in its dual, converges absolutely where the
heights are small, and is bilinear in the series of Garoufalidis, Gu and Mariño.

The integrand is written out here, so that these results hold for any function with these values.

## Main results

* `StatementNotions.StateIntegral.integrable_figureEight`: absolute convergence.
* `StatementNotions.StateIntegral.integral_figureEight`: the value of the integral.
-/

open MeasureTheory AndersenKashaev
open scoped Real

noncomputable section

namespace StatementNotions.StateIntegral

variable {b : ℂ} {W : Fin 2 → ℂ → ℤ → ℂ} {D : NeumannZagierDatum (Fin 2)}

/-- Dimofte and Garoufalidis's gluing matrices of the figure-eight knot have a datum for every
flattening `(s, 0)`. -/
theorem exists_datum_figureEight (s : ℤ) : ∃ D : NeumannZagierDatum (Fin 2),
    D.A = !![2, 2; 1, 1] ∧ D.B = !![1, 1; 1, 0] ∧ D.ν = ![2, 1] ∧ D.f = ![s, 0] := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = w - 1 := ⟨⟨1 / 2, √3 / 2⟩, by
    apply Complex.ext <;> simp [sq]
    · nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    · ring⟩
  have h0 : w ≠ 0 := by rintro rfl; norm_num at hw
  have h1 : 1 - 1 / w = w := by
    field_simp
    linear_combination -hw
  have h3 : w ^ 3 = -1 := by linear_combination (w + 1) * hw
  refine ⟨{
    A := !![2, 2; 1, 1]
    B := !![1, 1; 1, 0]
    ν := ![2, 1]
    z := fun _ => w
    f := ![s, 0]
    f'' := ![1 - s, 1 - s]
    attached := TuraevViro.GluedTetrahedra.FigureEightQuads.attached_dg
    z_ne := fun _ => ⟨h0, fun h => by rw [h] at hw; norm_num at hw⟩
    equation := fun i => ?_
    flattening := ?_ }, rfl, rfl, rfl, rfl⟩
  · fin_cases i <;> simp only [Fin.prod_univ_two, h1] <;> simp [zpow_ofNat]
    · linear_combination (w ^ 3 - 1) * h3
    · linear_combination h3
  · funext i
    fin_cases i <;> simp
    ring

/-- The matrix `B⁻¹` of Dimofte and Garoufalidis's datum. -/
theorem inv_B (hB : D.B = !![1, 1; 1, 0]) :
    (D.B.map (Int.cast : ℤ → ℂ))⁻¹ = !![0, 1; 1, -1] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [hB]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The integrand of the datum in the two variables. -/
theorem integrand_figureEight (hA : D.A = !![2, 2; 1, 1]) (hB : D.B = !![1, 1; 1, 0])
    (hν : D.ν = ![2, 1]) (b : ℂ) (m n : ℤ) (z : Fin 2 → ℂ) :
    (let c : ℂ := Complex.I * (b + b⁻¹) / 2
      let w : Fin 2 → ℂ := (D.B.map (Int.cast : ℤ → ℂ))⁻¹.mulVec fun i => (D.ν i : ℂ)
      (∏ i, Complex.faddeevPhiC b (c - z i)) * Complex.exp (-π * Complex.I *
        (c ^ 2 * ∑ i, D.f i * w i - 2 * c * z ⬝ᵥ w + z ⬝ᵥ D.quadraticMatrix.mulVec z)) *
          Complex.exp (2 * π * ∑ i, (b * (m • ![-1, 0] : Fin 2 → ℤ) i +
            b⁻¹ * (n • ![-1, 0] : Fin 2 → ℤ) i) * z i)) =
      Complex.exp (-(π * Complex.I * (centre b ^ 2 * (D.f 0 + D.f 1)))) *
        pairIntegrand b (m * b + n * b⁻¹) (z 0) (z 1) := by
  have hQ : D.quadraticMatrix = !![1, 1; 1, 1] := by
    rw [NeumannZagierDatum.quadraticMatrix, inv_B hB, hA]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hw : (D.B.map (Int.cast : ℤ → ℂ))⁻¹.mulVec (fun i => (D.ν i : ℂ)) = ![1, 1] := by
    rw [inv_B hB, hν]
    funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hw, hQ]
  change (∏ i, Complex.faddeevPhiC b (centre b - z i)) *
    Complex.exp (-π * Complex.I * (centre b ^ 2 * _ - 2 * centre b * _ + _)) * _ = _
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, dotProduct, Matrix.mulVec, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul,
    pairIntegrand]
  have hexp : ∀ A B C E F : ℂ, A + B = C + E + F → Complex.exp A * Complex.exp B =
      Complex.exp C * Complex.exp E * Complex.exp F := fun A B C E F h => by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, h]
  rw [mul_assoc, hexp _ _ (-(π * Complex.I * (centre b ^ 2 * (D.f 0 + D.f 1))))
    (-(2 * π * (m * b + n * b⁻¹) * z 0))
    (-(π * Complex.I * ((z 0 + z 1) ^ 2 - 2 * centre b * (z 0 + z 1)))) (by push_cast; ring)]
  ring

variable {F : (Fin 2 → ℂ) → ℂ} {k l : ℂ}

/-- The integral over the plane as one over pairs. -/
theorem integral_eq_of_pairIntegrand (hF : ∀ z, F z = k * pairIntegrand b l (z 0) (z 1))
    (hk : k ≠ 0) (η : Fin 2 → ℝ) :
    ((Integrable fun t : Fin 2 → ℝ => F fun i => t i + η i * Complex.I) ↔
        Integrable fun p : ℝ × ℝ =>
          pairIntegrand b l (p.1 + η 0 * Complex.I) (p.2 + η 1 * Complex.I)) ∧
      ∫ t : Fin 2 → ℝ, F (fun i => t i + η i * Complex.I) =
        k * ∫ p : ℝ × ℝ, pairIntegrand b l (p.1 + η 0 * Complex.I) (p.2 + η 1 * Complex.I) := by
  have hmp := volume_preserving_finTwoArrow ℝ
  have hme := (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding
  simp only [hF]
  set g : ℝ × ℝ → ℂ := fun p => pairIntegrand b l (p.1 + η 0 * Complex.I)
    (p.2 + η 1 * Complex.I) with hg
  have h1 := hmp.integrable_comp_emb hme (g := g)
  have h2 := hmp.integral_comp hme g
  refine ⟨?_, ?_⟩
  · rw [← h1]
    exact integrable_const_mul_iff hk.isUnit _
  · rw [integral_const_mul, ← h2]
    rfl

/-- **Absolute convergence.** -/
theorem integrable_figureEight (hF : ∀ z, F z = k * pairIntegrand b l (z 0) (z 1)) (hb : 0 < b.re)
    {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i) (hl : l.re < η 1) (h : η 0 + η 1 < (b + b⁻¹).re / 2)
    (hl' : η 0 + η 1 - l.re < (b + b⁻¹).re / 2) :
    Integrable fun t : Fin 2 → ℝ => F fun i => t i + η i * Complex.I := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [hF]
  rw [Complex.add_re] at h hl'
  exact (integral_eq_of_pairIntegrand hF hk η).1.2
    (integrable_pairIntegrand hb (hη 0) hl h hl' (hη 1))

/-- **The state integral of the figure-eight knot** and its descendants are bilinear in the series
of Garoufalidis, Gu and Mariño. -/
theorem integral_figureEight (hB : D.B = !![1, 1; 1, 0]) (hW : IsFigureEightMatrix W)
    (hb : 0 < b.re) (him : b.im ≠ 0) (m n : ℤ) {η : Fin 2 → ℝ} (hη : ∀ i, 0 < η i)
    (hF : ∀ z, F z = Complex.exp (-(π * Complex.I * (centre b ^ 2 * (D.f 0 + D.f 1)))) *
      pairIntegrand b (m * b + n * b⁻¹) (z 0) (z 1))
    (h : Integrable fun t : Fin 2 → ℝ => F fun i => t i + η i * Complex.I) :
    (b ^ 3 * (√|(D.B.det : ℝ)| : ℂ))⁻¹ * ∫ t : Fin 2 → ℝ, F (fun i => t i + η i * Complex.I) =
      -(Complex.I / 2) * Complex.exp (π * Complex.I * (2 * (D.f 0 + D.f 1) - 3) / 4) *
        Complex.exp (π * Complex.I * ((D.f 0 + D.f 1 - 1) / 4) * (b ^ 2 + b⁻¹ ^ 2)) *
          (b⁻¹ ^ 2 * W 1 (Complex.exp (2 * π * Complex.I * b ^ 2)) m *
              W 0 (Complex.exp (2 * π * Complex.I * b⁻¹ ^ 2)) n +
            b⁻¹ ^ 4 * W 0 (Complex.exp (2 * π * Complex.I * b ^ 2)) m *
              W 1 (Complex.exp (2 * π * Complex.I * b⁻¹ ^ 2)) n) := by
  obtain ⟨h1, h2⟩ := integral_eq_of_pairIntegrand hF (Complex.exp_ne_zero _) η
  have hdet : (b ^ 3 * (√|(D.B.det : ℝ)| : ℂ))⁻¹ = b⁻¹ ^ 3 := by
    rw [hB]; simp [Matrix.det_fin_two]
  have hbb : b * b⁻¹ = 1 := mul_inv_cancel₀ (ne_zero_of_re_pos hb)
  have hc2 : centre b ^ 2 = -(b ^ 2 + b⁻¹ ^ 2 + 2) / 4 := by
    rw [centre]
    linear_combination ((b + b⁻¹) ^ 2 / 4) * Complex.I_sq - hbb / 2
  rw [hdet, h2, integral_pairIntegrand_eq hW hb him m n (hη 0) (hη 1) (h1.1 h)]
  have hexp : Complex.exp (-(π * Complex.I * (centre b ^ 2 * (D.f 0 + D.f 1)))) *
      Complex.exp (-(3 * π * Complex.I / 4)) *
        Complex.exp (-(π * Complex.I * (b ^ 2 + b⁻¹ ^ 2) / 4)) =
      Complex.exp (π * Complex.I * (2 * (D.f 0 + D.f 1) - 3) / 4) *
        Complex.exp (π * Complex.I * ((D.f 0 + D.f 1 - 1) / 4) * (b ^ 2 + b⁻¹ ^ 2)) := by
    simp only [← Complex.exp_add]
    congr 1
    linear_combination (-(π * Complex.I * (D.f 0 + D.f 1))) * hc2
  set U := W 1 (Complex.exp (2 * π * Complex.I * b ^ 2)) m *
    W 0 (Complex.exp (2 * π * Complex.I * b⁻¹ ^ 2)) n
  set V := W 0 (Complex.exp (2 * π * Complex.I * b ^ 2)) m *
    W 1 (Complex.exp (2 * π * Complex.I * b⁻¹ ^ 2)) n
  linear_combination (-(Complex.I / 2) * b⁻¹ ^ 3 * (b * U + b⁻¹ * V)) * hexp -
    (Complex.I / 2) * Complex.exp (π * Complex.I * (2 * (D.f 0 + D.f 1) - 3) / 4) *
        Complex.exp (π * Complex.I * ((D.f 0 + D.f 1 - 1) / 4) * (b ^ 2 + b⁻¹ ^ 2)) *
          b⁻¹ ^ 2 * U * hbb

end StatementNotions.StateIntegral

end
