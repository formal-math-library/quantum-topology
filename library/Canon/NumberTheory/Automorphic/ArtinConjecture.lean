import Canon.AlgebraicGeometry.Group.Reductive.LeviProjection
import Canon.NumberTheory.GaloisRepresentation.Conductor
import Canon.NumberTheory.LSeries.Artin
import Canon.NumberTheory.LSeries.Hecke
import Canon.NumberTheory.Automorphic.TraceFormula.BaseChange
import Canon.RingTheory.Perfectoid.Field
import Mathlib.NumberTheory.Padics.Complex

noncomputable section

open NumberField IsDedekindDomain

namespace PadicComplex

variable (p : ℕ) [Fact p.Prime]

/-- The cyclotomic perfectoid field `ℚ_p^cycl`: the completion of `ℚ_p(μ_{p^∞})`, realised as the
closure in `ℂ_p` of the subfield generated over `ℚ_p` by all `p`-power roots of unity.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, §III.1, unnumbered.
Catalogue: nt-def-p-adic-cyclotomic-perfectoid-field. -/
def cyclotomicCompletion : Subfield ℂ_[p] :=
  Subfield.topologicalClosure
    (IntermediateField.adjoin ℚ_[p] {x : ℂ_[p] | ∃ n : ℕ, x ^ p ^ n = 1}).toSubfield

end PadicComplex

namespace AlgebraicClosure

/-- The complex conjugation `c_ι ∈ Gal(ℚ̄/ℚ)` attached to an embedding `ι : ℚ̄ → ℂ`: the element
with `ι (c_ι x) = conj (ι x)`, the restriction of `z ↦ z̄` to `ι(ℚ̄)`.
See more: darmon-diamond-taylor-flt, Introduction, unnumbered.
Catalogue: nt-def-odd-representation. -/
def complexConjugation (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) : Gal(AlgebraicClosure ℚ/ℚ) :=
  letI := ι.toRingHom.toAlgebra
  haveI : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, inferInstance⟩
  AlgEquiv.restrictNormal (Complex.conjAe.restrictScalars ℚ) (AlgebraicClosure ℚ)

end AlgebraicClosure

namespace GaloisRepresentation

variable {k : Type*} [Field k] [TopologicalSpace k] {n : ℕ}

/-- `ρ : G_ℚ → GL_n(k)` is odd: the determinant of complex conjugation is `-1`,
`det ρ(c_ι) = -1` for every embedding `ι : ℚ̄ → ℂ`.
See more: darmon-diamond-taylor-flt, Introduction, unnumbered.
Catalogue: nt-def-odd-representation. -/
def IsOdd (ρ : GaloisRepresentation k n) : Prop :=
  ∀ ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ,
    (ρ (AlgebraicClosure.complexConjugation ι) : Matrix (Fin n) (Fin n) k).det = -1

/-- `ρ : G_ℚ → GL_n(k)` is even: `det ρ(c_ι) = 1` for every embedding `ι : ℚ̄ → ℂ`.
See more: darmon-diamond-taylor-flt, Introduction, unnumbered.
Catalogue: nt-def-odd-representation. -/
def IsEven (ρ : GaloisRepresentation k n) : Prop :=
  ∀ ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ,
    (ρ (AlgebraicClosure.complexConjugation ι) : Matrix (Fin n) (Fin n) k).det = 1

end GaloisRepresentation

namespace MonoidHom

open Matrix Matrix.GeneralLinearGroup ComplementaryLemmas.Cocharacter Topology

variable {Γ LZ n k : Type*} [Group Γ] [Group LZ] [Fintype n] [DecidableEq n] [Field k]
  [IsAlgClosed k] {L : Subgroup (GL n k)}

/-- The semisimplification `σ^ss : Γ → ᴸG(F_ℓ)` of `σ : Γ → ᴸG(ℤ_ℓ)`, for a linear algebraic group
`L` (the source's `ᴸG`) over an algebraically closed field: the reduction `σ̄ = red ∘ σ`, then the
projection `P(λ) → M(λ) ⊆ L` to a Levi subgroup of a parabolic subgroup `P(λ)` that is minimal among
those containing the image of `σ̄`.
See more: lafforgue-v-chtoucas, §13, unnumbered (end of chapter).
Catalogue: nt-con-semisimplification-of-a-galois-representation.

Convention: the parabolic subgroups are the `P(λ)` of the cocharacters `λ` of `L`, connected or not.

See more: agkrrv-restricted-variation p.51 -/
def semisimplification (hL : IsClosed[LinearAlgebraicGroup.zariskiTopology n k] (L : Set (GL n k)))
    (red : LZ →* L) (σ : Γ →* LZ) (c : Cocharacter L)
    (hc : Minimal (fun Q => Q ∈ Set.range Cocharacter.parabolic ∧ ∀ g, red (σ g) ∈ Q)
      c.parabolic) : Γ →* L :=
  c.levi.subtype.comp ((leviProjection c hL).comp ((red.comp σ).codRestrict c.parabolic hc.1.2))

end MonoidHom

namespace NumberField

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L] {n : ℕ}

/-- The family `c(r) = {c_v(r) : v ∉ S}` of a representation `r : Gal(L/K) → GL_n(ℂ)`, `S` a
finite set of primes of `K` outside which `L` is unramified (`_hS`): `c_v(r)` is the conjugacy
class of `r(Frob_v)`, `Frob_v` an arithmetic Frobenius at a prime of `L` above `v`.
See more: arthur-intro-trace-formula, §26, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §26, unnumbered, p. 186.
Catalogue: nt-con-family-of-conjugacy-classes-c-r-attached-to-a-galois-represe. -/
@[nolint unusedArguments]
def frobeniusFamily (r : Gal(L/K) →* GL (Fin n) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (_hS : ∀ v ∉ S, v.asIdeal.ramificationIdxIn (𝓞 L) = 1)
    (v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S}) : ConjClasses (GL (Fin n) ℂ) :=
  ConjClasses.mk (r (Classical.epsilon fun σ : Gal(L/K) =>
    ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.LiesOver v.1.asIdeal ∧ IsArithFrobAt (𝓞 K) σ Q))

end NumberField

namespace NumberField.IdeleGroup.NormMap

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The base change `ω_{K/F}(α) = ω(N_{K/F} α)` to `C_L` of a generalized character
`ω : C_K → ℂ^×` (continuous homomorphism) along the norm `N_{L/K} : C_L → C_K`.
See more: jacquet-langlands-gl2, §12, unnumbered (p. 206, in the proof of Proposition 12.1).
Catalogue: nt-con-base-change-of-a-hecke-character-along-the-norm-map. -/
def baseChange (N : NormMap K L)
    (ω : ContinuousMonoidHom (IdeleGroup K ⧸ (principal K).range) ℂˣ) :
    IdeleGroup L ⧸ (principal L).range →* ℂˣ :=
  ω.toMonoidHom.comp N.classNorm

end NumberField.IdeleGroup.NormMap

namespace AutomorphicRepresentation

/-- `π''` is the automorphic induction of `π₁` (`E/F` cyclic of prime degree `ℓ`, `σ` a generator):
`π₁ ∈ P₁` (cuspidal on `GL(n₁)_E`) with `π₁^σ ≠ π₁`, `π'' ∈ P''` (cuspidal on `GL(n)_F`,
`n = ℓ n₁`) with `π'' ⊗ η = π''`, and the base change of `π''` is `π₁ ⊞ π₁^σ ⊞ ⋯ ⊞ π₁^{σ^{ℓ-1}}`.
See more: arthur-intro-trace-formula, §26, Remark following Theorem 26.1.
See more: clay-harmonic-analysis-trace-formula, Remark following Theorem 26.1, p. 188.
Catalogue: nt-def-automorphic-induction. -/
def IsAutomorphicInduction {R₁ R R'' : Type*} (ℓ : ℕ) (P₁ : Set R₁) (P'' : Set R'')
    (σ : R₁ → R₁) (twistη : R'' → R'') (baseChange : R'' → R) (isobaricSum : (Fin ℓ → R₁) → R)
    (π₁ : R₁) (π'' : R'') : Prop :=
  π₁ ∈ P₁ ∧ σ π₁ ≠ π₁ ∧ π'' ∈ P'' ∧ twistη π'' = π'' ∧
    baseChange π'' = isobaricSum fun i => σ^[i] π₁

end AutomorphicRepresentation

end
