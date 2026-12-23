import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Instances.Matrix
import Canon.AlgebraicGeometry.FundamentalGroup.Arithmetic
import Canon.FieldTheory.Galois.Infinite
import Canon.NumberTheory.GlobalField.Adele

universe u

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {X₀ : Scheme.{u}}

/-- The *arithmetic fundamental group* `π₁(X₀, x̄)` of a scheme `X₀` over `k` (structure morphism
`p`). It is the étale fundamental group of `X₀` itself, based at the image in `X₀` of a geometric
point `x̄` of `X = X₀ ⊗_k k̄`, with `k̄ = AlgebraicClosure k`. For `k = F_q` and `X₀` normal it is
profinite, and it is an extension of `Gal(k̄/k)` by the geometric fundamental group.
See more: Deligne, La conjecture de Weil II, (1.1.15), p. 153.
Catalogue: rt-def-arithmetic-fundamental-group. -/
abbrev arithmeticFundamentalGroup (p : X₀ ⟶ Spec (.of k))
    (x : (pullback p
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).GeometricPoint) :
    Type (u + 1) :=
  EtaleFundamentalGroup X₀ (x.map (pullback.fst _ _))

/-- The *geometric fundamental group* `π₁(X, x̄)` of a scheme `X₀` over `k` (structure morphism
`p`). It is the étale fundamental group of the extension of scalars
`X = X₀ ⊗_k k̄ = X₀ ×_{Spec k} Spec k̄` (`k̄ = AlgebraicClosure k`), based at a geometric point
`x̄` of `X`. For `k = F_q` and `X₀` normal it is profinite.
See more: Deligne, La conjecture de Weil II, (1.1.15), p. 153.
Catalogue: rt-def-geometric-fundamental-group. -/
abbrev geometricFundamentalGroup (p : X₀ ⟶ Spec (.of k))
    (x : (pullback p
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).GeometricPoint) :
    Type (u + 1) :=
  EtaleFundamentalGroup
    (pullback p (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))) x

end AlgebraicGeometry.Scheme

namespace Representation

variable {ℓ : ℕ} [Fact ℓ.Prime] {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V]
  [Module (PadicAlgCl ℓ) V]

/-- A representation `σ : π → GL(V)` of a topological group `π` on a `Q̄_ℓ`-vector space `V` is
*ℓ-adic* if there are a finite extension `E` of `Q_ℓ` inside `Q̄_ℓ` and an `E`-structure `V_E` on
`V` such that `σ` is induced by a continuous representation `π → GL(V_E)`. Equivalently, `V` has
a finite `Q̄_ℓ`-basis in which every matrix coefficient of every `σ(g)` lies in `E`, and the
matrix of `σ(g)` depends continuously on `g` for the `ℓ`-adic topology.
See more: Deligne, La conjecture de Weil II, (1.1.6), p. 150.
Catalogue: rt-def-adic-representation. -/
def IsLAdic (ρ : Representation (PadicAlgCl ℓ) G V) : Prop :=
  ∃ (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (_ : FiniteDimensional ℚ_[ℓ] E) (d : ℕ)
    (b : Module.Basis (Fin d) (PadicAlgCl ℓ) V),
    (∀ g i j, LinearMap.toMatrix b b (ρ g) i j ∈ E) ∧
      Continuous fun g => LinearMap.toMatrix b b (ρ g)

end Representation

namespace FunctionField

variable (k F Fs : Type*) [Field k] [Field F] [Algebra k F] [Field Fs] [Algebra F Fs]
  [IsSepClosure F Fs]

/-- A *global reciprocity map* `i_K : A_K^× → Gal(K^s/K)^ab` for the function field `K = F` of a
curve over `k` (Deligne's normalisation). It is a continuous homomorphism with dense image. Its
kernel is exactly the principal idèles `K^×`, so it is injective on the idèle class group
`A_K^×/K^×`. It is compatible with the local maps `i_{K_x}`, which send uniformisers to geometric
Frobenius elements. So an idèle equal to a uniformiser `π_x` at `x` and to `1` elsewhere goes to
the class of some `σ`. This `σ` stabilises a valuation ring `B` of `K^s` over `x`, and `σ⁻¹` acts
on `B` modulo its maximal ideal as `b ↦ b ^ q_x`.
See more: Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil, (3.1.4), second paragraph, p. 184.
Catalogue: rt-def-global-reciprocity-map. -/
structure GlobalReciprocityMap where
  /-- The reciprocity homomorphism `i_K : A_K^× → G_K^ab`. -/
  toMonoidHom : (AdeleRing k F)ˣ →* TopologicalAbelianization (Field.absoluteGaloisGroupOf F Fs)
  /-- `i_K` is continuous. -/
  continuous : Continuous toMonoidHom
  /-- `i_K` has dense image. -/
  denseRange : DenseRange toMonoidHom
  /-- `i_K` is trivial on the principal idèles `K^×`. -/
  map_principal : ∀ (f : Fˣ) (a : (AdeleRing k F)ˣ),
    (∀ x : Place k F, (a : AdeleRing k F) x = ((f : F) : x.Completion)) → toMonoidHom a = 1
  /-- The kernel of `i_K` consists of principal idèles. -/
  principal_of_eq_one : ∀ a : (AdeleRing k F)ˣ, toMonoidHom a = 1 →
    ∃ f : Fˣ, ∀ x : Place k F, (a : AdeleRing k F) x = ((f : F) : x.Completion)
  /-- Normalisation: a uniformiser at `x` goes to a geometric Frobenius at `x`. -/
  geometricFrobenius : ∀ (x : Place k F) (a : (AdeleRing k F)ˣ) (π : x.integers),
    x.IsUniformizer π → (a : AdeleRing k F) x = π →
    (∀ y : Place k F, y ≠ x → (a : AdeleRing k F) y = 1) →
    ∃ (σ : Field.absoluteGaloisGroupOf F Fs) (B : ValuationSubring Fs),
      (QuotientGroup.mk σ : TopologicalAbelianization (Field.absoluteGaloisGroupOf F Fs)) =
        toMonoidHom a ∧ (∀ f : F, algebraMap F Fs f ∈ B ↔ f ∈ x.1) ∧
      ∀ b ∈ B, σ⁻¹ b ∈ B ∧ B.valuation (σ⁻¹ b - b ^ x.residueCard) < 1

end FunctionField

end
