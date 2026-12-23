import Canon.NumberTheory.Automorphic.JacquetLanglands.Archimedean.HeckeAlgebra
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Eigenspace.Basic

noncomputable section

open Matrix UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Real.GLTwo

/-- `A`, the universal enveloping algebra of `𝔤_ℂ = 𝔤𝔩(2, ℝ) ⊗_ℝ ℂ = 𝔤𝔩(2, ℂ)`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 78).
Catalogue: nt-def-universal-enveloping-algebra. -/
abbrev EnvelopingAlgebra := UniversalEnvelopingAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)

/-- `exp X ∈ G_R` for `X ∈ 𝔤 = 𝔤𝔩(2, ℝ)`, the matrix exponential.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 78).
Catalogue: nt-def-universal-enveloping-algebra. -/
def expGL (X : Matrix (Fin 2) (Fin 2) ℝ) : GL (Fin 2) ℝ :=
  (Matrix.isUnit_exp X).unit

/-- `X ∗ f (g) = d/dt f(exp(-tX) g)|_{t=0}` for `X ∈ 𝔤`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 78).
Catalogue: nt-def-universal-enveloping-algebra. -/
def lieConvLeft (X : Matrix (Fin 2) (Fin 2) ℝ) (f : GL (Fin 2) ℝ → ℂ) (g : GL (Fin 2) ℝ) : ℂ :=
  deriv (fun t : ℝ => f (expGL (-t • X) * g)) 0

/-- `f ∗ X (g) = d/dt f(g exp(-tX))|_{t=0}` for `X ∈ 𝔤`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 78).
Catalogue: nt-def-universal-enveloping-algebra. -/
def lieConvRight (X : Matrix (Fin 2) (Fin 2) ℝ) (f : GL (Fin 2) ℝ → ℂ) (g : GL (Fin 2) ℝ) : ℂ :=
  deriv (fun t : ℝ => f (g * expGL (-t • X))) 0

/-- `Ad(g)` on `A`: the algebra automorphism induced by `X ↦ g X g⁻¹` on `𝔤_ℂ`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 79).
Catalogue: nt-con-the-representations-of-o-2-r-and-of-zr-associated-to-an-admi. -/
def adjoint (g : GL (Fin 2) ℝ) : EnvelopingAlgebra →ₐ[ℂ] EnvelopingAlgebra :=
  lift ℂ ((ι ℂ).comp (Matrix.lieConj _
    (Units.invertible (Matrix.GeneralLinearGroup.map Complex.ofRealHom g))).toLieHom)

/-- `λ(g)f = δ_g ∗ f`, that is `λ(g)f(x) = f(g⁻¹x)`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 79).
Catalogue: nt-con-the-representations-of-o-2-r-and-of-zr-associated-to-an-admi. -/
def diracConv (g : GL (Fin 2) ℝ) (f : GL (Fin 2) ℝ → ℂ) : GL (Fin 2) ℝ → ℂ :=
  fun x => f (g⁻¹ * x)

section Translation

variable [MeasurableSpace (GL (Fin 2) ℝ)] [BorelSpace (GL (Fin 2) ℝ)]
  {μ : MeasureTheory.Measure (GL (Fin 2) ℝ)} [μ.IsHaarMeasure] {V : Type*} [AddCommGroup V]
  [Module ℂ V]

namespace HeckeRep

/-- `σ` is the representation of `H ≤ G_R` attached to `π`: `σ(h)π(f)v = π(δ_h ∗ f)v` for `f ∈ H₁`
(whenever `δ_h ∗ f ∈ H₁`; for `H = O(2, ℝ)` or `Z_R` always, as catalogued).
See more: jacquet-langlands-gl2, §5, unnumbered (p. 79).
Catalogue: nt-con-the-representations-of-o-2-r-and-of-zr-associated-to-an-admi. -/
def IsTranslationRep (ρ : HeckeRep μ V) (H : Subgroup (GL (Fin 2) ℝ))
    (σ : Representation ℂ H V) : Prop :=
  ∀ (h : H) (f : hOne) (hf : diracConv h f.1 ∈ hOne) (v : V),
    σ h (ρ.act ⟨(f.1, 0), Submodule.mem_prod.2 ⟨f.2, zero_mem _⟩⟩ v) =
      ρ.act ⟨(diracConv h f.1, 0), Submodule.mem_prod.2 ⟨hf, zero_mem _⟩⟩ v

open Classical in
/-- The representation of `H ≤ G_R` attached to `π` (chosen; trivial if none exists).
See more: jacquet-langlands-gl2, §5, unnumbered (p. 79).
Catalogue: nt-con-the-representations-of-o-2-r-and-of-zr-associated-to-an-admi. -/
def translationRep (ρ : HeckeRep μ V) (H : Subgroup (GL (Fin 2) ℝ)) : Representation ℂ H V :=
  if h : ∃ σ, ρ.IsTranslationRep H σ then h.choose else 1

/-- The representation `u ↦ π(u)` of `O(2, ℝ)` attached to `π`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 79).
Catalogue: nt-con-the-representations-of-o-2-r-and-of-zr-associated-to-an-admi. -/
def orthogonalRep (ρ : HeckeRep μ V) : Representation ℂ orthogonal V :=
  ρ.translationRep orthogonal

/-- The representation `z ↦ π(z)` of `Z_R`, the scalar matrices (the centre of `G_R`).
See more: jacquet-langlands-gl2, §5, unnumbered (p. 79).
Catalogue: nt-con-the-representations-of-o-2-r-and-of-zr-associated-to-an-admi. -/
def centerRep (ρ : HeckeRep μ V) : Representation ℂ (Subgroup.center (GL (Fin 2) ℝ)) V :=
  ρ.translationRep _

end HeckeRep

end Translation

/-- `ε = diag(-1, 1)`, representing the non-identity component of `O(2, ℝ)` and of `G_R`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 80).
Catalogue: nt-def-representation-of-the-system-a. -/
def epsilon : GL (Fin 2) ℝ :=
  ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

/-- A representation of the system `{A, ε}` on `V`: a representation `π₁` of `A` and an operator
`π₁(ε)` with `π₁(ε)² = 1` and `π₁(Ad(ε)X) = π₁(ε)π₁(X)π₁(ε)⁻¹` for `X ∈ A` (`π₁(ε)⁻¹ = π₁(ε)`).
See more: jacquet-langlands-gl2, §5, unnumbered (p. 80).
Catalogue: nt-def-representation-of-the-system-a. -/
structure SystemRep (V : Type*) [AddCommGroup V] [Module ℂ V] where
  /-- The representation `π₁` of `A`. -/
  act : EnvelopingAlgebra →ₐ[ℂ] Module.End ℂ V
  /-- The operator `π₁(ε)`. -/
  eps : Module.End ℂ V
  /-- `π₁(ε)² = 1`. -/
  eps_mul_eps : eps * eps = 1
  /-- `π₁(Ad(ε)X) = π₁(ε)π₁(X)π₁(ε)⁻¹`. -/
  act_adjoint (X : EnvelopingAlgebra) : act (adjoint epsilon X) = eps * act X * eps

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The `κ_n`-isotypic subspace of `π` on `𝔰𝔬(2)`: `π(Y)v = κ_n(Y)v` for all `Y ∈ 𝔰𝔬(2) ⊆ 𝔤_ℂ`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 81).
Catalogue: nt-def-admissible-g-k-module-2. -/
def circleIsotypic (σ : EnvelopingAlgebra →ₐ[ℂ] Module.End ℂ V) (n : ℤ) : Submodule ℂ V :=
  ⨅ Y : LieAlgebra.Orthogonal.so (Fin 2) ℝ,
    Module.End.eigenspace (σ (ι ℂ ((Y : Matrix (Fin 2) (Fin 2) ℝ).map ((↑) : ℝ → ℂ))))
      (circleLieCharacter n Y)

/-- `π` is admissible: on `𝔰𝔬(2)`, `V` is the sum of the `κ_n`-isotypic subspaces, each
finite-dimensional.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 81).
Catalogue: nt-def-admissible-g-k-module-2. -/
def IsAdmissibleRep (σ : EnvelopingAlgebra →ₐ[ℂ] Module.End ℂ V) : Prop :=
  (⨆ n, circleIsotypic σ n) = ⊤ ∧ ∀ n, FiniteDimensional ℂ (circleIsotypic σ n)

/-- A representation of `{A, ε}` is admissible when its underlying representation of `A` is.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 81).
Catalogue: nt-def-admissible-g-k-module-2. -/
def SystemRep.IsAdmissible (σ : SystemRep V) : Prop :=
  IsAdmissibleRep σ.act

/-- `D = X₊X₋ + X₋X₊ + Z²/2 ∈ A`, `X₊ = [[0, 1], [0, 0]]`, `X₋ = [[0, 0], [1, 0]]`,
`Z = [[1, 0], [0, -1]]`.
See more: jacquet-langlands-gl2, §5, unnumbered (p. 83).
Catalogue: nt-def-casimir-element-2. -/
def casimir : EnvelopingAlgebra :=
  ι ℂ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
      ι ℂ (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
    ι ℂ (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
      ι ℂ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
    (1 / 2 : ℂ) • (ι ℂ (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) *
      ι ℂ (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ))

end Real.GLTwo
