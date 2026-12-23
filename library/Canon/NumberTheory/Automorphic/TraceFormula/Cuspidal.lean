import Canon.NumberTheory.Automorphic.AutomorphicRepresentation
import Canon.AlgebraicGeometry.Group.Linear.Torus
import Mathlib.RingTheory.Norm.Defs

open CategoryTheory MeasureTheory AlgebraicGeometry.AffineGroupScheme IsDedekindDomain NumberField
open scoped TensorProduct Manifold ContDiff

noncomputable section

namespace AlgebraicGroup

variable {F : Type} [Field F] [NumberField F] (G : CommAlgCat.{0} F ⥤ GrpCat.{0}) {n : ℕ}

variable (F n) in
/-- `(Res_{F/ℚ} 𝔾_mⁿ)(ℝ)⁰ ≤ ((F ⊗_ℚ ℝ)ˣ)ⁿ`, the identity component in the real topology: the
subgroup of squares.
See more: getz-hahn, §12.1, unnumbered (defining A_G and A_G^r).
Catalogue: nt-con-split-component-a-g. -/
def realTorusIdentityComponent : Subgroup (Fin n → (F ⊗[ℚ] ℝ)ˣ) :=
  (powMonoidHom 2 : (Fin n → (F ⊗[ℚ] ℝ)ˣ) →* _).range

/-- `A^G = (Res_{F/ℚ} T)(ℝ)⁰ / A_G` for `T ≅ 𝔾_mⁿ` embedded by `τ`: the quotient by the
preimage of the central split component `A_G ≤ G(F ⊗_ℚ ℝ)`.
See more: getz-hahn, §12.1, unnumbered (defining A_G and A_G^r).
Catalogue: nt-con-split-component-a-g. -/
abbrev relativeSplitComponent (τ : splitTorus F n ⟶ G) : Type :=
  realTorusIdentityComponent F n ⧸ ((splitComponent G).comap
    ((τ.app (.of F (F ⊗[ℚ] ℝ))).hom : (Fin n → (F ⊗[ℚ] ℝ)ˣ) →* _)).subgroupOf
      (realTorusIdentityComponent F n)

/-- `A^G` is a commutative group (the quotient of the abelian `(Res_{F/ℚ} T)(ℝ)⁰`); registered
because instance search does not see through the `abbrev`.
See more: getz-hahn, §12.1, unnumbered (defining A_G and A_G^r).
Catalogue: nt-con-split-component-a-g. -/
instance (τ : splitTorus F n ⟶ G) : CommGroup (relativeSplitComponent G τ) :=
  QuotientGroup.Quotient.commGroup _

/-- `t^α = N_{F⊗ℝ/ℝ}(∏ᵢ tᵢ^{αᵢ})` for a character `α ∈ ℤⁿ = X^*(𝔾_mⁿ)` and `t ∈ ((F ⊗_ℚ ℝ)ˣ)ⁿ`.
See more: getz-hahn, §12.1, unnumbered (defining A_G and A_G^r).
Catalogue: nt-con-split-component-a-g. -/
def rootModulus (α : Fin n → ℤ) (t : Fin n → (F ⊗[ℚ] ℝ)ˣ) : ℝ :=
  Algebra.norm ℝ (Algebra.TensorProduct.comm ℚ F ℝ ((∏ i, t i ^ α i : (F ⊗[ℚ] ℝ)ˣ) : F ⊗[ℚ] ℝ))

variable (F) in
/-- The preimage in `(Res_{F/ℚ} T)(ℝ)⁰` of the chamber `A^G_r = {t : t^α > r for all α ∈ Δ}`.
See more: getz-hahn, §12.1, unnumbered (defining A_G and A_G^r).
Catalogue: nt-con-split-component-a-g. -/
def positiveChamber (Δ : Set (Fin n → ℤ)) (r : ℝ) : Set (Fin n → (F ⊗[ℚ] ℝ)ˣ) :=
  {t | t ∈ realTorusIdentityComponent F n ∧ ∀ α ∈ Δ, r < rootModulus α t}

variable {G} {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin]
  [TopologicalSpace (G.obj (.of F (F ⊗[ℚ] ℝ)))]

/-- The decay half of Definition 12.1: for every compact `Ω ⊆ G(𝔸_F)`, `r > 0` and `N ∈ ℕ` there
is `C` with `|φ(tx)| ≤ C (t^α)^{-N}` for `x ∈ Ω`, `t ∈ A^G_r` (acting at infinity) and `α ∈ Δ`.
See more: getz-hahn, Definition 12.1.
Catalogue: nt-def-rapidly-decreasing-automorphic-function-2. -/
def HasRapidDecay (τ : splitTorus F n ⟶ G) (Δ : Set (Fin n → ℤ))
    (φ : G.obj (.of F (F ⊗[ℚ] ℝ)) × Gfin → ℂ) : Prop :=
  ∀ Ω : Set (G.obj (.of F (F ⊗[ℚ] ℝ)) × Gfin), IsCompact Ω → ∀ r : ℝ, 0 < r → ∀ N : ℕ,
    ∃ C : ℝ, ∀ x ∈ Ω, ∀ t ∈ positiveChamber F Δ r, ∀ α ∈ Δ,
      ‖φ (((τ.app (.of F (F ⊗[ℚ] ℝ))).hom t, 1) * x)‖ ≤ C * (rootModulus α t)⁻¹ ^ N

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) [ChartedSpace H (G.obj (.of F (F ⊗[ℚ] ℝ)))]
  [LieGroup 𝓜 ∞ (G.obj (.of F (F ⊗[ℚ] ℝ)))]

variable (G) in
/-- The embedding `G(F) → G(𝔸_F) = G(F_∞) × G(𝔸_F^∞)`.
See more: getz-hahn, Definition 12.1.
Catalogue: nt-def-rapidly-decreasing-automorphic-function-2. -/
def rationalAdelicPoint :
    G.obj (.of F F) →* G.obj (.of F (F ⊗[ℚ] ℝ)) × G.obj (.of F (FiniteAdeleRing (𝓞 F) F)) :=
  (G.map (CommAlgCat.ofHom (Algebra.ofId F (F ⊗[ℚ] ℝ)))).hom.prod
    (G.map (CommAlgCat.ofHom (Algebra.ofId F (FiniteAdeleRing (𝓞 F) F)))).hom

variable [TopologicalSpace (G.obj (.of F (FiniteAdeleRing (𝓞 F) F)))]

/-- `φ` is a rapidly decreasing function on `G(F) A_G \ G(𝔸_F)`: a function on
`G(𝔸_F) = G(F_∞) × G(𝔸_F^∞)` that is invariant under `G(F)` and `A_G`, smooth (`C^∞` in `G(F_∞)`,
locally constant in `G(𝔸_F^∞)`), with rapid decay along `A^G_r`.
See more: getz-hahn, Definition 12.1.
Catalogue: nt-def-rapidly-decreasing-automorphic-function-2. -/
structure IsRapidlyDecreasing (τ : splitTorus F n ⟶ G) (Δ : Set (Fin n → ℤ))
    (φ : G.obj (.of F (F ⊗[ℚ] ℝ)) × G.obj (.of F (FiniteAdeleRing (𝓞 F) F)) → ℂ) : Prop where
  rational_mul : ∀ γ x, φ (rationalAdelicPoint G γ * x) = φ x
  splitComponent_mul : ∀ a ∈ splitComponent G, ∀ x, φ ((a, 1) * x) = φ x
  contMDiff : ∀ y, (fun x => φ (x, y)) ∈ smoothComplexFunctions 𝓜 (G.obj (.of F (F ⊗[ℚ] ℝ)))
  isLocallyConstant : ∀ x, IsLocallyConstant fun y => φ (x, y)
  hasRapidDecay : HasRapidDecay τ Δ φ

end AlgebraicGroup

namespace MeasureTheory

variable {G : Type*} [Group G] [MeasurableSpace G] (A : Subgroup G)

/-- `R(f)φ(g) = ∫_{A_G \ G(𝔸_F)} f(x) φ(g x) dx` for `f` on `A_G \ G(𝔸_F)` and the measure `μA`
(integrand read at `Quotient.out`, harmless for `φ` left-invariant under the central `A_G`).
See more: getz-hahn, §12.2, unnumbered (defining R(f)).
Catalogue: nt-con-hecke-convolution-operator-on-the-automorphic-spectrum. -/
def quotientConvolution (μA : Measure (Quotient (QuotientGroup.rightRel A)))
    (f : Quotient (QuotientGroup.rightRel A) → ℂ) (φ : G → ℂ) (g : G) : ℂ :=
  ∫ x, f x * φ (g * Quotient.out x) ∂μA

/-- The kernel `K(x, y) = Σ_{φ ∈ B} R(f)φ(x) conj(φ(y))` of `R(f)` on the span of the family `B`;
for `B = B(π)` this is `K_{π(f)}`.
See more: getz-hahn, p. 61, prose.
Catalogue: nt-con-kernel-function-of-the-trace-formula-cuspidal-part. -/
def spectralKernel (μA : Measure (Quotient (QuotientGroup.rightRel A)))
    (f : Quotient (QuotientGroup.rightRel A) → ℂ) {β : Type*} (b : β → G → ℂ) (x y : G) : ℂ :=
  ∑' i, quotientConvolution A μA f (b i) x * starRingEnd ℂ (b i y)

/-- `K_f^cusp(x, y) = Σ_π K_{π(f)}(x, y)`, `B p` an orthonormal basis of `L²₀(π_p)` for the
classes `π_p` of cuspidal automorphic representations of `A_G \ G(𝔸_F)`.
See more: getz-hahn, p. 61, prose.
Catalogue: nt-con-kernel-function-of-the-trace-formula-cuspidal-part. -/
def cuspidalKernel (μA : Measure (Quotient (QuotientGroup.rightRel A)))
    (f : Quotient (QuotientGroup.rightRel A) → ℂ) {P : Type*} {β : P → Type*}
    (B : ∀ p, β p → G → ℂ) (x y : G) : ℂ :=
  ∑' p, spectralKernel A μA f (B p) x y

end MeasureTheory

namespace AutomorphicForm

variable {G : Type*} [Group G] [MeasurableSpace G]

open Classical in
/-- `b` is an orthonormal basis of `W` for `⟨φ₁, φ₂⟩ = ∫_{G(F) A_G \ G(𝔸_F)} φ₁ conj(φ₂)`: each
`b i ∈ W`, `⟨b i, b j⟩ = δᵢⱼ`, and Parseval's identity `Σᵢ |⟨φ, b i⟩|² = ⟨φ, φ⟩` holds for every
`φ ∈ W` (completeness of `b` in the closure of `W`; mere maximality would be weaker on a
non-closed `W`).
See more: getz-hahn, p. 61 and p. 70, prose.
Catalogue: nt-def-isotypic-subspace-2. -/
structure IsOrthonormalBasis {Γ A : Subgroup G} (μ : Measure (Quotient (QuotientGroup.rightRel
    (Γ ⊔ A)))) (W : Submodule ℂ (G → ℂ)) {β : Type*} (b : β → G → ℂ) : Prop where
  mem : ∀ i, b i ∈ W
  orthonormal : ∀ i j, automorphicPairing μ (b i) (b j) = if i = j then 1 else 0
  parseval : ∀ φ ∈ W,
    HasSum (fun i => ‖automorphicPairing μ φ (b i)‖ ^ 2) (automorphicPairing μ φ φ).re

variable [TopologicalSpace G] [BorelSpace G] (Γ A : Subgroup G)
  (μ : Measure (Quotient (QuotientGroup.rightRel (Γ ⊔ A)))) (𝒩 : Set (Subgroup G))
  (μN : ∀ N : Subgroup G, Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf N))))
  (hμN : ∀ N ∈ 𝒩, IsConstantTermMeasure Γ N (μN N)) (ν : Measure G) [ν.IsHaarMeasure]

/-- `R^cusp(f) : L²₀ → L²₀`, the restriction of `R(f)` to the cuspidal subspace (that it lands in
`L²₀` is catalogued separately).
See more: getz-hahn, p. 61, prose.
Catalogue: nt-con-cuspidal-restriction-of-the-convolution-operator-r-f. -/
def cuspidalConvolution (μA : Measure (Quotient (QuotientGroup.rightRel A)))
    (f : Quotient (QuotientGroup.rightRel A) → ℂ) (φ : cuspidalL2 Γ A μ 𝒩 μN hμN ν) : G → ℂ :=
  quotientConvolution A μA f φ

end AutomorphicForm

namespace AutomorphicRepresentation

variable {ι V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]

/-- The `π`-isotypic subspace `L(π)` of `L ≤ M`: the sum of the `ρ`-stable `W ≤ L` isomorphic to
`π` (for `L = L²₀ ∩ C^∞` with `ρ` the right regular action this is `L²₀(π)`).
See more: getz-hahn, p. 61 and p. 70, prose.
Catalogue: nt-def-isotypic-subspace-2. -/
def isotypicSubspace (π : ι → Module.End ℂ V) (ρ : ι → M → M) (L : Submodule ℂ M) :
    Submodule ℂ M :=
  ⨆ (W : Submodule ℂ M) (_ : ∃ (hW : ∀ i, ∀ w ∈ W, ρ i w ∈ W) (e : V ≃ₗ[ℂ] W),
    W ≤ L ∧ ∀ i (w : W), e (π i (e.symm w)) = ⟨ρ i w, hW i w w.2⟩), W

end AutomorphicRepresentation
