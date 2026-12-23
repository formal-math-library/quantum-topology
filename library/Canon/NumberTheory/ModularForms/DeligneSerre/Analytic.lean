import Canon.NumberTheory.ModularForms.Nebentypus
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.LocalRing.ResidueField.Defs

open scoped MatrixGroups NumberField

open UpperHalfPlane CongruenceSubgroup IsDedekindDomain

noncomputable section

namespace PowerSeries

variable {N : ℕ}

/-- The Hecke operator `T_p` with character `ε` and weight `k` on `q`-expansions:
`T_p (Σ aₙ qⁿ) = Σ_n (a_{np} + ε(p) p^{k-1} a_{n/p}) qⁿ`, where `a_{n/p} = 0` if `p ∤ n`. For
`p ∣ N`, `ε(p) = 0` and `T_p` is `U_p` (`heckeU`). On the `q`-expansion of a form of type `(k, ε)`
on `Γ₀(N)` it gives the `q`-expansion of a form of the same type.
See more: Deligne–Serre, *Formes modulaires de poids 1*, §1.6, (1.6.1)-(1.6.2).
Catalogue: nt-def-hecke-operator-2. -/
def heckeT (ε : DirichletCharacter ℂ N) (k : ℤ) (p : Nat.Primes) :
    PowerSeries ℂ →ₗ[ℂ] PowerSeries ℂ where
  toFun F := mk fun n ↦ F.coeff (n * p) +
    ε (p : ZMod N) * (p : ℂ) ^ (k - 1) * if (p : ℕ) ∣ n then F.coeff (n / p) else 0
  map_add' F G := by
    ext n
    simp only [coeff_mk, map_add]
    split_ifs <;> ring
  map_smul' c F := by
    ext n
    simp only [coeff_mk, map_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The operator `U_p` on `q`-expansions: `U_p (Σ aₙ qⁿ) = Σ_n a_{np} qⁿ`. The source applies it
to forms of type `(k, ε)` on `Γ₀(N)` with `p ∣ N`.
See more: Deligne–Serre, *Formes modulaires de poids 1*, §1.6, (1.6.1)-(1.6.2).
Catalogue: nt-def-hecke-operator-2. -/
def heckeU {R : Type*} [CommSemiring R] (p : Nat.Primes) : PowerSeries R →ₗ[R] PowerSeries R where
  toFun F := mk fun n ↦ F.coeff (n * p)
  map_add' F G := by
    ext n
    simp only [coeff_mk, map_add]
  map_smul' c F := by
    ext n
    simp only [coeff_mk, map_smul, smul_eq_mul, RingHom.id_apply]

variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ) (v : HeightOneSpectrum (𝓞 K))

/-- A `q`-expansion `Σ aₙ qⁿ ∈ ℂ[[q]]` is `λ`-integral, for a number field `K ⊂ ℂ` (embedded by
`σ`) and a finite place `λ = v` of `K`, if every coefficient `aₙ` lies in the valuation ring
`O_λ`: `aₙ = σ(x)` with `x ∈ K`, `v(x) ≤ 1`. A form `f` of type `(k, ε)` on `Γ₀(N)` is
`λ`-integral when `qExpansion 1 f` is.
See more: Deligne–Serre, *Formes modulaires de poids 1*, §6.6.
Catalogue: nt-def-p-integral-integral-modular-form. -/
def IsIntegralAt (F : PowerSeries ℂ) : Prop :=
  ∀ n, ∃ x ∈ (v.valuation K).valuationSubring, σ x = F.coeff n

/-- `F ≡ 0 (mod λ)` for a `q`-expansion `F = Σ aₙ qⁿ`: every coefficient `aₙ` lies in the maximal
ideal `m_λ` of `O_λ`, i.e. `aₙ = σ(x)` with `x ∈ K`, `v(x) < 1`. For forms, `f ≡ 0 (mod λ)` when
`qExpansion 1 f ≡ 0`, and `f ≡ g (mod λ)` when `f - g ≡ 0 (mod λ)`.
See more: Deligne–Serre, *Formes modulaires de poids 1*, §6.6.
Catalogue: nt-def-p-integral-integral-modular-form. -/
def IsZeroModAt (F : PowerSeries ℂ) : Prop :=
  ∀ n, ∃ x : K, v.valuation K x < 1 ∧ σ x = F.coeff n

end PowerSeries

namespace ModularForm

variable {N : ℕ} {k : ℤ} {K : Type*} [Field K] [NumberField K]

/-- A form `f` of type `(k, ε)` on `Γ₀(N)` (an element of `M_k(N, ε)`) which is `λ`-integral is an
eigenvector of `T_p` modulo `λ` with eigenvalue `a ∈ k_λ` if `f ∣ T_p - ã f ≡ 0 (mod λ)` for a
lift `ã ∈ O_λ` of `a`, computed on `q`-expansions. As in the source, `f ≡ 0 (mod λ)` is an
eigenvector for every `a`; for `p ∣ N` the operator is `U_p`.
See more: Deligne–Serre, *Formes modulaires de poids 1*, §6.6, (6.6.1).
Catalogue: nt-def-mod-eigenform-hecke-eigenform-modulo-a-prime. -/
def IsEigenformModAt (σ : K →+* ℂ) (v : HeightOneSpectrum (𝓞 K)) (ε : DirichletCharacter ℂ N)
    (p : Nat.Primes) (f : ModularForm (Gamma1 N) k)
    (a : IsLocalRing.ResidueField (v.valuation K).valuationSubring) : Prop :=
  f ∈ withCharacter N k ε ∧ (qExpansion 1 f).IsIntegralAt σ v ∧
    ∃ b : (v.valuation K).valuationSubring, IsLocalRing.residue _ b = a ∧
      (PowerSeries.heckeT ε k p (qExpansion 1 f) - σ b • qExpansion 1 f).IsZeroModAt σ v

end ModularForm
