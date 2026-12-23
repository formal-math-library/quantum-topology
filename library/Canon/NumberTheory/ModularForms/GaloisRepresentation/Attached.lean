import Canon.NumberTheory.GaloisRepresentation.Unramified
import Canon.NumberTheory.ModularForms.Newform

open CongruenceSubgroup UpperHalfPlane Polynomial

noncomputable section

namespace GaloisRepresentation

variable {K : Type*} [Field K] [TopologicalSpace K]

/-- `ρ : Gal(ℚ̄/ℚ) → GL₂(K)` is attached to the form `f` of level `Γ₁(N)` via `ι : ℚ̄ → K` (and
the complex embedding `j : ℚ̄ → ℂ`), at the prime `p`: `ρ` is unramified at every prime `ℓ ∤ Np`,
and for every such `ℓ` the trace of an arithmetic Frobenius at `ℓ` is `ι(x)` where `x ∈ ℚ̄` is the
algebraic number with `j(x) = a_ℓ(f)`, the `ℓ`-th `q`-expansion coefficient of `f`. The trace is
read off `P_{ℓ,ρ}(T) = 1 - tr ρ(Frob_ℓ) T + det ρ(Frob_ℓ) T²`. No condition is imposed on `f`;
the sources apply it to normalised eigenforms. Since `ι` is injective, `K` must contain a copy of
`ℚ̄`: a finite extension of `ℚ_p` (the sources' `K_{f,λ}`) is not an instance, and a
representation over one is handled through its base change to `ℚ̄_p` (`PadicAlgCl p`), with
nothing lost, since continuous representations into `GL₂(ℚ̄_p)` factor through a finite extension.
See more: P. Deligne, Formes modulaires et représentations ℓ-adiques, Sém. Bourbaki 355 (1969),
Thm. 6.1; see also Theorem 9.6.5 of a further source.
Catalogue: nt-def-twist-of-classical-eigenform-representation. -/
def IsAttachedTo (ρ : GaloisRepresentation K 2) {N : ℕ+} {k : ℤ}
    (f : ModularForm (Gamma1 N) k) (p : ℕ) [Fact p.Prime] (j : AlgebraicClosure ℚ →+* ℂ)
    (ι : AlgebraicClosure ℚ →+* K) : Prop :=
  ρ.IsUnramifiedOutside ((N : ℕ) * p) ∧ ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ (N : ℕ) * p →
    ∃ x : AlgebraicClosure ℚ, j x = (qExpansion 1 f).coeff ℓ ∧
      -(ρ.frobeniusCharpoly ℓ).coeff 1 = ι x

/-- `ρ` is a twist of `ρ'`: `ρ ≅ ρ' ⊗ χ` for a continuous character `χ : Gal(ℚ̄/ℚ) → Kˣ`, i.e.
there are such a `χ` and a change of basis `g ∈ GL_n(K)` with `ρ(σ) = g (χ(σ) ρ'(σ)) g⁻¹` for
every `σ`. In degree `n = 1` any two representations are twists of each other.
See more: P. Deligne, Formes modulaires et représentations ℓ-adiques, Sém. Bourbaki 355 (1969),
Thm. 6.1; see also Theorem 9.6.5 of a further source (reference incomplete).
Catalogue: nt-def-twist-of-classical-eigenform-representation. -/
def IsTwistOf {n : ℕ} (ρ ρ' : GaloisRepresentation K n) : Prop :=
  ∃ (χ : ContinuousMonoidHom Gal(AlgebraicClosure ℚ/ℚ) Kˣ) (g : GL (Fin n) K),
    ∀ σ, (ρ σ : Matrix (Fin n) (Fin n) K) =
      (g : Matrix (Fin n) (Fin n) K) * ((χ σ : K) • (ρ' σ : Matrix (Fin n) (Fin n) K)) *
        ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)

/-- `ρ : Gal(ℚ̄/ℚ) → GL₂(K)` is a twist of a classical eigenform representation (via `ι`, at the
prime `p`): there are a newform `f` of some level `Γ₁(N)` and weight `k ≥ 2`, and a
representation `ρ'` attached to `f` via `ι` (unramified outside `Np`, `tr ρ'(Frob_ℓ) = ι(a_ℓ(f))`
for `ℓ ∤ Np`), such that `ρ ≅ ρ' ⊗ χ` for a continuous character `χ : Gal(ℚ̄/ℚ) → Kˣ`.
See more: P. Deligne, Formes modulaires et représentations ℓ-adiques, Sém. Bourbaki 355 (1969),
Thm. 6.1; see also §9.6, Theorem 9.6.5 of a further reference.
Catalogue: nt-def-twist-of-classical-eigenform-representation. -/
def IsTwistOfClassicalEigenform (ρ : GaloisRepresentation K 2) (p : ℕ) [Fact p.Prime]
    (j : AlgebraicClosure ℚ →+* ℂ) (ι : AlgebraicClosure ℚ →+* K) : Prop :=
  ∃ (N : ℕ+) (k : ℤ) (f : ModularForm (Gamma1 N) k) (ρ' : GaloisRepresentation K 2),
    2 ≤ k ∧ ModularForm.IsNewform f ∧ ρ'.IsAttachedTo f p j ι ∧ ρ.IsTwistOf ρ'

end GaloisRepresentation

end
