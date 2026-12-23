/-
The weight of a negative tetrahedron for a parameter with real `ℏ`.
-/
import Canon.Lemmas.AndersenKashaev.ComplexDilogarithm
import Canon.Lemmas.AndersenKashaev.ParameterBounds
import Canon.QuantumTeichmuller.PartitionFunction

/-!
# The weight of a negative tetrahedron

If `b + b⁻¹ = ℏ ^ (-1/2)` is positive, so `b` is positive or of modulus one, conjugation inverts
Faddeev's quantum dilogarithm and conjugates its argument.  The weight of a negative tetrahedron,
defined as the complex conjugate of the positive one, is then the analytic expression with `Φ_b`
in the numerator, also for `b` that are not real.

* `AndersenKashaev.conj_faddeevPhiC`: the unitarity of `Φ_b`.
* `QuantumTeichmuller.tetrahedralFactor_neg_one_eq`: the weight of a negative tetrahedron.
-/

open Complex
open scoped Real ComplexConjugate

noncomputable section

namespace AndersenKashaev

/-- On the strip conjugation inverts the quantum dilogarithm and conjugates the argument. -/
theorem conj_faddeevPhiC {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) {z : ℂ}
    (hz : |z.im| < Q / 2) : conj (faddeevPhiC b z) = (faddeevPhiC b (conj z))⁻¹ := by
  obtain ⟨hre, hw, hr⟩ := parameter_cases hQ hb
  have hre' : 0 < (conj b).re := by simpa using hre
  have hw' : width (conj b) = Q := by simpa [width, ← map_inv₀, Complex.conj_re] using hw
  have hr' : (conj b).im = 0 ∨ normSq (conj b) = 1 :=
    hr.imp (fun h => by simp [h]) fun h => by rwa [normSq_conj]
  have hsame : faddeevPhiC (conj b) (conj z) = faddeevPhiC b (conj z) := by
    rcases hr with him | hn
    · rw [conj_eq_iff_im.2 him]
    · rw [show conj b = b⁻¹ by rw [Complex.inv_def, hn]; simp]
      exact faddeevPhiC_inv hre (.inr hn) (by rw [hw]; simpa using hz)
  obtain ⟨h0, hc⟩ := isHeight_default hre
  obtain ⟨h0', hc'⟩ := isHeight_default hre'
  rw [← hsame, faddeevPhiC_eq_exp_logPhi hre hr hc h0 (by rwa [hw]),
    faddeevPhiC_eq_exp_logPhi hre' hr' hc' h0' (by rw [hw']; simpa using hz), ← exp_neg,
    ← faddeevPhiLog_eq_logPhi, ← faddeevPhiLog_eq_logPhi, ← exp_conj, conj_faddeevPhiLog]

end AndersenKashaev

namespace QuantumTeichmuller

/-- For `b + b⁻¹ = Q > 0` the factor of a negative tetrahedron is
`exp (-2πi u (x₀ - α₃ Q / (2i)) - πi φ / (4ℏ)) Φ_b(u - (1 - α₁) Q / (2i))` with `u = x₃ - x₂`. -/
theorem tetrahedralFactor_neg_one_eq {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    {α₁ : ℝ} (h₀ : 0 < α₁) (h₂ : α₁ < 2) (α₃ : ℝ) (x : Fin 4 → ℝ) :
    tetrahedralFactor b (-1) α₁ α₃ x =
      let ħ : ℂ := ((Q : ℂ) ^ 2)⁻¹
      let φ : ℂ := α₁ * α₃ + (α₁ - α₃) / 3 - (2 * ħ + 1) / 6
      exp (-(2 * π * I * (x 3 - x 2) * (x 0 - α₃ * Q / (2 * I))) - π * I * φ / (4 * ħ)) *
        faddeevPhiC b (x 3 - x 2 - (1 - α₁) * Q / (2 * I)) := by
  simp only [tetrahedralFactor, show ((-1 : ℤˣ) = 1) = False by simp, if_false, hb, map_div₀]
  set z : ℂ := x 3 - x 2 + (1 - α₁) * Q / (2 * I)
  have hzim : z.im = -((1 - α₁) * Q / 2) := by
    simp [z, Complex.div_im, Complex.normSq, Complex.mul_re]
    ring
  have hz : |z.im| < Q / 2 := by
    rw [hzim, abs_lt]
    constructor <;> nlinarith
  have hcz : conj z = x 3 - x 2 - (1 - α₁) * Q / (2 * I) := by
    simp [z, map_ofNat]
    ring
  rw [AndersenKashaev.conj_faddeevPhiC hQ hb hz, hcz, div_inv_eq_mul, ← exp_conj]
  congr 1
  simp [map_ofNat]
  ring_nf

end QuantumTeichmuller

end
