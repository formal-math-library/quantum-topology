import Canon.NumberTheory.ModularForms.Nebentypus
import Canon.NumberTheory.ModularForms.PAdicEisenstein
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.NumberTheory.LSeries.Basic

open scoped MatrixGroups ModularForm Kronecker

open UpperHalfPlane CongruenceSubgroup Matrix Polynomial

noncomputable section

namespace ModularForm

/-- The semisimple matrix `diag(λ, μ) ∈ GL₂(ℂ)` with `λ, μ = (a ± √(a² - 4D))/2` the roots of
`X² - aX + D`, so `λ + μ = a` and `λμ = D ≠ 0`; its conjugacy class does not depend on the branch
of the square root.
See more: Deligne–Serre, *Formes modulaires de poids 1*, §5.2 (proof of 5.1), unnumbered, p. 518.
Catalogue: nt-con-satake-parameter-of-a-hecke-eigenform-at-p. -/
def satakeDiagonal (a D : ℂ) (hD : D ≠ 0) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero
    (diagonal ![(a + (a ^ 2 - 4 * D) ^ (2⁻¹ : ℂ)) / 2, (a - (a ^ 2 - 4 * D) ^ (2⁻¹ : ℂ)) / 2]) (by
      have h := Complex.cpow_ofNat_inv_pow (a ^ 2 - 4 * D) 2
      rw [det_diagonal, Fin.prod_univ_two, cons_val_zero, cons_val_one, cons_val_zero]
      have hprod : (a + (a ^ 2 - 4 * D) ^ (2⁻¹ : ℂ)) / 2 * ((a - (a ^ 2 - 4 * D) ^ (2⁻¹ : ℂ)) / 2)
          = D := by linear_combination (-1 / 4 : ℂ) * h
      rw [hprod]
      exact hD)

variable {N : ℕ} {k : ℤ}

/-- The representative `φₚ = diag(λₚ, μₚ)` of the Satake parameter of `f = Σ aₙ qⁿ ∈ M_k(Γ₁(N))`
with character `ε` at a prime `p ∤ N`: `tr φₚ = aₚ` and `det φₚ = ε(p) p^{k-1}`.
See more: Deligne–Serre, *Formes modulaires de poids 1*, §5.2 (proof of 5.1), unnumbered, p. 518.
Catalogue: nt-con-satake-parameter-of-a-hecke-eigenform-at-p. -/
def satakeMatrix (f : ModularForm (Gamma1 N) k) (ε : DirichletCharacter ℂ N) (p : ℕ)
    (hp : p.Prime) (hpN : p.Coprime N) : GL (Fin 2) ℂ :=
  satakeDiagonal ((qExpansion 1 f).coeff p) (ε p * (p : ℂ) ^ (k - 1))
    (mul_ne_zero (MulChar.apply_ne_zero_iff.2 (by
      rw [← ZMod.coe_unitOfCoprime p hpN]
      exact Units.isUnit _)) (zpow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)))

/-- The Satake parameter (local parameter) of `f` at a prime `p ∤ N`: the semisimple conjugacy
class in `GL₂(ℂ)` with trace `aₚ` and determinant `ε(p) p^{k-1}`.
See more: Deligne–Serre, *Formes modulaires de poids 1*, §5.2 (proof of 5.1), unnumbered, p. 518.
Catalogue: nt-con-satake-parameter-of-a-hecke-eigenform-at-p. -/
def satakeParameter (f : ModularForm (Gamma1 N) k) (ε : DirichletCharacter ℂ N) (p : ℕ)
    (hp : p.Prime) (hpN : p.Coprime N) : ConjClasses (GL (Fin 2) ℂ) :=
  ConjClasses.mk (satakeMatrix f ε p hp hpN)

/-- The Hecke polynomial `Hₚ(X) = 1 - τ(p) X + p¹¹ X²` of the Ramanujan form `Δ`, the Euler
factor at `p` of `Σ τ(n) n^{-s}` in the variable `X = p^{-s}`. Defined for every `p`; it is the
Euler factor for `p` prime.
See more: Deligne, Formes modulaires et représentations ℓ-adiques (Sém. Bourbaki 355), N° 1, prose,
p. 139.
Catalogue: nt-not-hecke-polynomial-euler-factor-of-the-ramanujan-form. -/
def ramanujanHeckePolynomial (p : ℕ) : ℂ[X] :=
  1 - C (ramanujanTau p) * X + C ((p : ℂ) ^ 11) * X ^ 2

/-- The Dirichlet series of Ramanujan's function `τ`, as Mathlib's `LSeries` (value `0` off its
half-plane of convergence `re s > 13/2`); there it is the `L`-function of the discriminant
form `Δ`.
Original citation: Milne, Modular Functions and Modular Forms, p. 67.
See more: Cohen, An Introduction to Modular Forms, arXiv:1809.10907, §5.1.
Catalogue: nt-con-l-function-of-the-discriminant-form. -/
def ramanujanTauLSeries (s : ℂ) : ℂ :=
  LSeries ramanujanTau s

/-- The Rankin–Selberg local factor `det(1 - (φ ⊗ ψ) T)` of `φ, ψ ∈ GL₂(ℂ)`, a polynomial of
degree `4` in `T`; for `φ = diag(λ, μ)` and `ψ = φ̄ = diag(λ̄, μ̄)` it is
`(1 - λλ̄T)(1 - λμ̄T)(1 - μλ̄T)(1 - μμ̄T)`.
See more: Deligne–Serre, *Formes modulaires de poids 1*, §5.2 (proof of 5.1), unnumbered, p. 518.
Catalogue: nt-con-rankin-selberg-l-function-convolution-l-function-of-a-cusp-f. -/
def rankinSelbergLocalFactor (φ ψ : GL (Fin 2) ℂ) (T : ℂ) : ℂ :=
  det (1 - T • ((φ : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (ψ : Matrix (Fin 2) (Fin 2) ℂ)))

/-- The Rankin–Selberg `L`-function of `f` with its conjugate,
`L(s) = ∏_{p ∤ N} det(1 - φₚ ⊗ φ̄ₚ p^{-s})^{-1}`, `φₚ` the Satake parameter of `f` (character
`ε`) and `φ̄ₚ` its complex conjugate.
See more: Deligne–Serre, *Formes modulaires de poids 1*, §5.2 (proof of 5.1), unnumbered, p. 518.
Catalogue: nt-con-rankin-selberg-l-function-convolution-l-function-of-a-cusp-f. -/
def rankinSelbergL (f : ModularForm (Gamma1 N) k) (ε : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∏' p : {p : ℕ // p.Prime ∧ p.Coprime N},
    (rankinSelbergLocalFactor (satakeMatrix f ε p.1 p.2.1 p.2.2)
      (GeneralLinearGroup.map (starRingEnd ℂ) (satakeMatrix f ε p.1 p.2.1 p.2.2))
      ((p.1 : ℂ) ^ (-s)))⁻¹

/-- The set `Xₙ` of Hecke matrices of index `n`: the integer matrices `(a b; 0 d)` with `a ≥ 1`,
`ad = n` and `0 ≤ b < d` (Hermite normal forms of the index-`n` sublattices of `ℤ²`). `X₀ = ∅`.
See more: Stein, *Modular Forms: A Computational Approach*, §2.4, p. 22, unnumbered.
Catalogue: nt-def-the-set-x-n-of-hecke-matrices-of-index-n. -/
def heckeMatricesOfIndex (n : ℕ) : Set (Matrix (Fin 2) (Fin 2) ℤ) :=
  {M | M 1 0 = 0 ∧ 1 ≤ M 0 0 ∧ M 0 0 * M 1 1 = n ∧ 0 ≤ M 0 1 ∧ M 0 1 < M 1 1}

/-- For `Γ ≤ SL₂(ℤ)` and `Δ ⊆ GL₂⁺(ℚ)` with `ΓΔ = ΔΓ = Δ`, a finite system of representatives of
`Γ \ Δ`: every `δ ∈ Δ` is `γ r` (`γ ∈ Γ`) for exactly one representative `r`. Its existence is
the finiteness of `Γ \ Δ`.
See more: Stein, *Modular Forms: A Computational Approach*, Remark 8.20, p. 139.
Catalogue: nt-def-hecke-operator-10. -/
structure HeckeCosetReps (Γ : Subgroup SL(2, ℤ)) (Δ : Set (GL (Fin 2) ℚ)) where
  /-- The representatives. -/
  reps : Finset (GL (Fin 2) ℚ)
  subset : ↑reps ⊆ Δ
  det_pos : ∀ δ ∈ Δ, 0 < (δ : Matrix (Fin 2) (Fin 2) ℚ).det
  mapGL_mul_mem : ∀ γ ∈ Γ, ∀ δ ∈ Δ, SpecialLinearGroup.mapGL ℚ γ * δ ∈ Δ
  mul_mapGL_mem : ∀ γ ∈ Γ, ∀ δ ∈ Δ, δ * SpecialLinearGroup.mapGL ℚ γ ∈ Δ
  existsUnique : ∀ δ ∈ Δ, ∃! r, r ∈ reps ∧ ∃ γ ∈ Γ, δ = SpecialLinearGroup.mapGL ℚ γ * r

/-- The Hecke operator `T_Δ f = Σ_{δ ∈ Γ \ Δ} f ∣[k] δ`, summed over the representatives `R`; on
`M_k(Γ)` it does not depend on `R` and preserves `M_k(Γ)`.
See more: Stein, *Modular Forms: A Computational Approach*, Remark 8.20, p. 139.
Catalogue: nt-def-hecke-operator-10. -/
def heckeCosetOperator {Γ : Subgroup SL(2, ℤ)} {Δ : Set (GL (Fin 2) ℚ)} (R : HeckeCosetReps Γ Δ)
    (k : ℤ) (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ r ∈ R.reps, f ∣[k] GeneralLinearGroup.map (Rat.castHom ℝ) r

end ModularForm
