import Canon.NumberTheory.ModularForms.LatticeTheta.Sanity

open Complex Polynomial
open scoped Real UpperHalfPlane TensorProduct Polynomial.Bivariate Matrix
noncomputable section
namespace LatticeThetaSanity

/-- For every form `B`, `φ_μ(z, τ)` is the printed quotient
`[Σ_{ℓ ∈ L} q^{⟨ℓ,ℓ⟩/2} u^{⟨μ,ℓ⟩}] / σ(q, u)^{⟨μ,μ⟩}` (`u = e^{2πiz}`) read with the transposed
form `B.flip` in the exponent of `u`, i.e. `u^{⟨ℓ,μ⟩}`. The source's lattices have a symmetric
form, and there the two readings agree (`thetaSigmaQuotient_eq_printed`); for a form that is not
symmetric the Lean pairs `ℓ` first (`thetaSigmaQuotient_asymForm`). No hypothesis is bound.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.4, unnumbered (p. 298). -/
theorem thetaSigmaQuotient_eq_flip {L : Type*} [AddCommGroup L] [Module ℤ L]
    (B : LinearMap.BilinForm ℤ L) (μ : L) (z τ : ℂ) :
    B.thetaSigmaQuotient μ z τ =
      (∑' ℓ : L, Complex.exp (π * I * (B ℓ ℓ : ℂ) * τ) *
        Complex.exp (2 * π * I * z) ^ (B.flip μ ℓ)) / weierstrassSigma z τ ^ B μ μ := by
  simp only [LinearMap.BilinForm.thetaSigmaQuotient, LinearMap.BilinForm.thetaFunction,
    LinearMap.BilinForm.baseChange_tmul]
  congr 1
  refine tsum_congr fun ℓ => ?_
  have hf : B.flip μ ℓ = B ℓ μ := LinearMap.BilinForm.flip_apply B μ ℓ
  rw [Complex.exp_add, ← Complex.exp_int_mul, zsmul_eq_mul, hf]
  congr 2
  ring

/-- Under the source's standing hypothesis (a positive definite, even unimodular
lattice, whose form is symmetric): `φ_μ(z, τ)` is the printed
`[Σ_{ℓ ∈ L} q^{⟨ℓ,ℓ⟩/2} u^{⟨μ,ℓ⟩}] / σ(q, u)^{⟨μ,μ⟩}`, with `μ` in the first slot of `⟨μ,ℓ⟩`,
`u = e^{2πiz}` and `q^{⟨ℓ,ℓ⟩/2} = e^{πi⟨ℓ,ℓ⟩τ}`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.4, unnumbered (p. 298). -/
theorem thetaSigmaQuotient_eq_printed {L : Type*} [AddCommGroup L] [Module ℤ L]
    (B : LinearMap.BilinForm ℤ L) (hB : B.IsPosDefEvenUnimodular) (μ : L) (z τ : ℂ) :
    B.thetaSigmaQuotient μ z τ =
      (∑' ℓ : L, Complex.exp (π * I * (B ℓ ℓ : ℂ) * τ) *
        Complex.exp (2 * π * I * z) ^ (B μ ℓ)) / weierstrassSigma z τ ^ B μ μ := by
  rw [thetaSigmaQuotient_eq_flip]
  congr 1
  refine tsum_congr fun ℓ => ?_
  have hs : B ℓ μ = B μ ℓ := hB.isSymm.eq ℓ μ
  rw [show B.flip μ ℓ = B ℓ μ from LinearMap.BilinForm.flip_apply B μ ℓ, hs]

/-- At the closed term `E₈`, `φ_μ(z, τ)` is the printed
`[Σ_{ℓ ∈ L} q^{⟨ℓ,ℓ⟩/2} u^{⟨μ,ℓ⟩}] / σ(q, u)^{⟨μ,μ⟩}` with `μ` in the first slot of `⟨μ,ℓ⟩`.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.4, unnumbered (p. 298). -/
theorem thetaSigmaQuotient_e8Form_eq_printed (μ : Fin 8 → ℤ) (z τ : ℂ) :
    e8Form.thetaSigmaQuotient μ z τ =
      (∑' ℓ : Fin 8 → ℤ, Complex.exp (π * I * (e8Form ℓ ℓ : ℂ) * τ) *
        Complex.exp (2 * π * I * z) ^ (e8Form μ ℓ)) / weierstrassSigma z τ ^ e8Form μ μ :=
  thetaSigmaQuotient_eq_printed e8Form e8_isPosDefEvenUnimodular μ z τ

/-- A form on `ℤ²` that is not symmetric: Gram matrix `[[2, 1], [0, 2]]`. -/
def asymForm : LinearMap.BilinForm ℤ (Fin 2 → ℤ) := Matrix.toLinearMap₂' ℤ !![2, 1; 0, 2]

/-- Outside the source's setting (a form that is not symmetric), at `μ = e₁` (`eᵢ = Pi.single i 1`):
the numerator of
`φ_μ` carries `u^{⟨ℓ,μ⟩}`, and at `ℓ = e₀` that is `u^1`, where the printed `u^{⟨μ,ℓ⟩}` is
`u^0`; the source's lattices are symmetric, so this is a probe off its regime, not a departure
on it.
See more: Hopkins, Algebraic topology and modular forms (ICM 2002), §5.4, unnumbered (p. 298). -/
theorem thetaSigmaQuotient_asymForm (z τ : ℂ) :
    asymForm.thetaSigmaQuotient (Pi.single 1 1) z τ =
      (∑' ℓ : Fin 2 → ℤ, Complex.exp (π * I * (asymForm ℓ ℓ : ℂ) * τ) *
        Complex.exp (2 * π * I * z) ^ (asymForm ℓ (Pi.single 1 1))) /
        weierstrassSigma z τ ^ (2 : ℤ) ∧
    asymForm (Pi.single 0 1) (Pi.single 1 1) = 1 ∧
    asymForm (Pi.single 1 1) (Pi.single 0 1) = 0 := by
  have h2 : asymForm (Pi.single 1 1) (Pi.single 1 1) = 2 := by
    simp [asymForm, Matrix.toLinearMap₂'_apply']
  refine ⟨?_, by simp [asymForm, Matrix.toLinearMap₂'_apply'],
    by simp [asymForm, Matrix.toLinearMap₂'_apply']⟩
  rw [thetaSigmaQuotient_eq_flip, h2]
  rfl

end LatticeThetaSanity
end
