/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LoopGroup.ConnesFusion.Rotation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Fusion of positive energy representations of loop groups

For a circle extension `E` of the loop group of a compact Lie group, two representations `H` and
`K` are fused through the intertwiners out of the vacuum which commute with the loops supported in
a semicircle. The fused space is pinned down by its inner products on those pairs of intertwiners,
so no positivity has to be assumed: where the form is indefinite no fusion exists.

Energy generates the rotations. The rotation of loops is lifted to `E` once and for all, and every
representation of positive energy is compatible with this one lift.

## Main definitions

* `LoopGroup.IsConnesFusion`: the fusion of two representations over a vacuum vector.
* `LoopGroup.IsFusionCoefficient`: the structure constants of the fusion.
-/

open scoped Manifold ContDiff

noncomputable section

namespace LoopGroup

open ComplementaryLemmas

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*}
  [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup I ∞ G] {E : Type*} [Group E]
  (S : GroupExtension Circle E (LoopGroup I G))

/-- The lifts to `E` of the loops which are `1` outside the set `A` of the circle. -/
def supportedLift (A : Set Circle) : Subgroup E :=
  Subgroup.comap S.rightHom
    { carrier := {γ | ∀ z ∉ A, γ z = 1}
      one_mem' := fun _ _ => rfl
      mul_mem' := fun hγ hδ z hz => show _ * _ = (1 : G) by rw [hγ z hz, hδ z hz, one_mul]
      inv_mem' := fun hγ z hz => show _⁻¹ = (1 : G) by rw [hγ z hz, inv_one] }

/-- The closed upper semicircle. -/
def upperSemicircle : Set Circle :=
  {z | 0 ≤ (z : ℂ).im}

/-- The closed lower semicircle. -/
def lowerSemicircle : Set Circle :=
  {z | (z : ℂ).im ≤ 0}

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
  [InnerProductSpace ℂ H']

/-- The bounded maps `H → H'` intertwining the two actions of the lifts of the loops supported in
`A`. -/
def intertwiners (A : Set Circle) (π : E →* (H ≃ₗᵢ[ℂ] H)) (π' : E →* (H' ≃ₗᵢ[ℂ] H')) :
    Submodule ℂ (H →L[ℂ] H') where
  carrier := {x | ∀ g ∈ supportedLift S A, ∀ v, x (π g v) = π' g (x v)}
  zero_mem' := fun g _ _ => (map_zero (π' g)).symm
  add_mem' := fun hx hy g hg v => by
    simp only [add_apply, hx g hg v, hy g hg v, map_add]
  smul_mem' := fun c x hx g hg v => by
    simp only [smul_apply, hx g hg v, map_smul]

/-- The vectors of energy `a` of a unitary action `R` of the line. -/
def energySubspace (R : Multiplicative ℝ →* (H ≃ₗᵢ[ℂ] H)) (a : ℝ) : Submodule ℂ H where
  carrier := {v | ∀ t : ℝ, R (Multiplicative.ofAdd t) v = (Circle.exp (a * t) : ℂ) • v}
  zero_mem' := fun t => by rw [map_zero, smul_zero]
  add_mem' := fun hv hw t => by rw [map_add, hv t, hw t, smul_add]
  smul_mem' := fun c v hv t => by rw [map_smul, hv t, smul_comm]

variable [TopologicalSpace E] {S} (τ : LoopRotation S)

/-- A positive energy structure on `π`: a continuous unitary action of the line over the lifted
rotation of loops, whose eigenvalues are bounded below, with finitely many of them, each of finite
multiplicity, below each bound and with a dense span of eigenvectors. -/
def IsEnergyAction (π : E →* (H ≃ₗᵢ[ℂ] H)) (R : Multiplicative ℝ →* (H ≃ₗᵢ[ℂ] H)) : Prop :=
  (∀ v, Continuous fun t : ℝ => R (Multiplicative.ofAdd t) v) ∧
  (∀ (t : ℝ) (e : E) (v : H), R (Multiplicative.ofAdd t) (π e v) =
    π (τ.rotation (Circle.exp t) e) (R (Multiplicative.ofAdd t) v)) ∧
  (∀ M : ℝ, FiniteDimensional ℂ ↥(⨆ a ≤ M, energySubspace R a)) ∧
  (⨆ a, energySubspace R a).topologicalClosure = ⊤ ∧
  ∃ N : ℝ, ∀ a < N, energySubspace R a = ⊥

/-- A representation at the level given by the extension which admits a positive energy structure:
a strongly continuous unitary representation in which the central circle acts by scalars. -/
def IsPositiveEnergyRepresentation (π : E →* (H ≃ₗᵢ[ℂ] H)) : Prop :=
  (∀ (z : Circle) (v : H), π (S.inl z) v = (z : ℂ) • v) ∧
  (∀ v, Continuous fun e => π e v) ∧
  ∃ R, IsEnergyAction τ π R

omit [TopologicalSpace E] in
/-- A representation is irreducible if it is nonzero and has no closed invariant subspace but the
trivial ones. -/
def IsIrreducibleRepresentation (π : E →* (H ≃ₗᵢ[ℂ] H)) : Prop :=
  Nontrivial H ∧ ∀ W : Submodule ℂ H, IsClosed (W : Set H) → (∀ e, ∀ v ∈ W, π e v ∈ W) →
    W = ⊥ ∨ W = ⊤

/-- A vacuum representation with its vacuum vector: an irreducible positive energy representation
and a unit vector of lowest energy, whose line is kept by the constant loops. -/
def IsVacuumVector (π₀ : E →* (H ≃ₗᵢ[ℂ] H)) (Ω : H) : Prop :=
  IsPositiveEnergyRepresentation τ π₀ ∧ IsIrreducibleRepresentation π₀ ∧ ‖Ω‖ = 1 ∧
  (∀ e, (∃ g : G, ∀ z, S.rightHom e z = g) → ∃ c : ℂ, π₀ e Ω = c • Ω) ∧
  ∃ R a, IsEnergyAction τ π₀ R ∧ Ω ∈ energySubspace R a ∧
      IsLeast {b | energySubspace R b ≠ ⊥} a

variable {H₀ K F : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {π₀ : E →* (H₀ ≃ₗᵢ[ℂ] H₀)} {πH : E →* (H ≃ₗᵢ[ℂ] H)} {πK : E →* (K ≃ₗᵢ[ℂ] K)}

variable (S) in
omit [TopologicalSpace E] in
/-- The action `σ` restricts on the loops of the upper semicircle to composition with the first
intertwiner, and on those of the lower semicircle to composition with the second. -/
def ExtendsLocalActions
    (j : intertwiners S lowerSemicircle π₀ πH →ₗ[ℂ]
      intertwiners S upperSemicircle π₀ πK →ₗ[ℂ] F)
    (σ : E →* (F ≃ₗᵢ[ℂ] F)) : Prop :=
  (∀ g ∈ supportedLift S upperSemicircle, ∀ x : intertwiners S lowerSemicircle π₀ πH,
      ∃ x' : intertwiners S lowerSemicircle π₀ πH,
        (∀ v, (x' : H₀ →L[ℂ] H) v = πH g ((x : H₀ →L[ℂ] H) v)) ∧ ∀ y, σ g (j x y) = j x' y) ∧
    ∀ g ∈ supportedLift S lowerSemicircle, ∀ y : intertwiners S upperSemicircle π₀ πK,
      ∃ y' : intertwiners S upperSemicircle π₀ πK,
        (∀ v, (y' : H₀ →L[ℂ] K) v = πK g ((y : H₀ →L[ℂ] K) v)) ∧ ∀ x, σ g (j x y) = j x y'

variable [CompleteSpace H₀] [CompleteSpace H] [CompleteSpace K]

/-- Let the topological group `E` be a central extension by the circle of the loop group of the
compact Lie group `G`. The representation `σ` on the Hilbert space `F`, with the pairing map `j` on
the pairs of local intertwiners out of the vacuum `(π₀, Ω)`, is the Connes fusion `πH ⊠ πK`: `j` sends
`x ⊗ y` to vectors with dense span whose inner product of `x₁ ⊗ y₁` by `x₂ ⊗ y₂` is the vacuum
expectation of `x₂* x₁ y₂* y₁`; the loops `g` of the upper semicircle carry `x` to an intertwiner
`πH g ∘ x`, those of the lower one `y` to `πK g ∘ y`, as they do when the lifts of the two
semicircles commute; and `σ` is the only positive energy representation extending these actions.

See more: fhlt-tqft-compact-lie-groups p.38
Convention: universal property; any compact G and central extension. Positive energy: some unitary line action over rotation, bounded below, finite below each bound. Vacuum: irreducible, unit lowest vector, line fixed by constants. Locality asked only as g∘x intertwining. ⟪,⟫ linear on the right. -/
structure IsConnesFusion [IsTopologicalGroup E] (πH : E →* (H ≃ₗᵢ[ℂ] H))
    (πK : E →* (K ≃ₗᵢ[ℂ] K)) (π₀ : E →* (H₀ ≃ₗᵢ[ℂ] H₀)) (Ω : H₀)
    (j : intertwiners S lowerSemicircle π₀ πH →ₗ[ℂ]
      intertwiners S upperSemicircle π₀ πK →ₗ[ℂ] F)
    (σ : E →* (F ≃ₗᵢ[ℂ] F)) : Prop where
  compactSpace : CompactSpace G
  central : S.inl.range ≤ Subgroup.center E
  continuous_inl : Continuous S.inl
  continuous_eval : Continuous fun p : E × Circle => S.rightHom p.1 p.2
  completeSpace : CompleteSpace F
  vacuum : IsVacuumVector τ π₀ Ω
  left_positive : IsPositiveEnergyRepresentation τ πH
  right_positive : IsPositiveEnergyRepresentation τ πK
  inner_eq : ∀ x₁ x₂ y₁ y₂, inner ℂ (j x₂ y₂) (j x₁ y₁) =
    inner ℂ Ω (ContinuousLinearMap.adjoint (x₂ : H₀ →L[ℂ] H) ((x₁ : H₀ →L[ℂ] H)
      (ContinuousLinearMap.adjoint (y₂ : H₀ →L[ℂ] K) ((y₁ : H₀ →L[ℂ] K) Ω))))
  dense : (Submodule.span ℂ {w : F | ∃ x y, j x y = w}).topologicalClosure = ⊤
  positive : IsPositiveEnergyRepresentation τ σ
  extends_local : ExtendsLocalActions S j σ
  unique : ∀ σ' : E →* (F ≃ₗᵢ[ℂ] F), IsPositiveEnergyRepresentation τ σ' →
    ExtendsLocalActions S j σ' → σ' = σ

/-- Let `ρ k` be irreducible positive energy representations of which no two are equivalent. The
numbers `N k` are the structure constants `N_{ij}^k` of the fusion: the fusion product `σ` of `ρ i`
and `ρ j` is the Hilbert sum of `N k` copies of each `ρ k`.

See more: fhlt-tqft-compact-lie-groups p.38
Convention: the family need not contain all irreducible representations, only those which occur in the fusion product. -/
structure IsFusionCoefficient [IsTopologicalGroup E] {κ : Type*} {L : κ → Type*}
    [∀ k, NormedAddCommGroup (L k)] [∀ k, InnerProductSpace ℂ (L k)] [∀ k, CompleteSpace (L k)]
    [CompleteSpace F]
    (ρ : ∀ k, E →* (L k ≃ₗᵢ[ℂ] L k)) (i j : κ) (π₀ : E →* (H₀ ≃ₗᵢ[ℂ] H₀)) (Ω : H₀)
    (p : intertwiners S lowerSemicircle π₀ (ρ i) →ₗ[ℂ]
      intertwiners S upperSemicircle π₀ (ρ j) →ₗ[ℂ] F)
    (σ : E →* (F ≃ₗᵢ[ℂ] F)) (N : κ → ℕ) : Prop where
  positive : ∀ k, IsPositiveEnergyRepresentation τ (ρ k)
  irreducible : ∀ k, IsIrreducibleRepresentation (ρ k)
  eq_of_equiv : ∀ k l, (∃ U : L k ≃ₗᵢ[ℂ] L l, ∀ e v, U (ρ k e v) = ρ l e (U v)) → k = l
  fusion : IsConnesFusion τ (ρ i) (ρ j) π₀ Ω p σ
  exists_hilbertSum : ∃ V : ∀ q : (Σ k, Fin (N k)), L q.1 →ₗᵢ[ℂ] F,
    IsHilbertSum ℂ (fun q : Σ k, Fin (N k) => L q.1) V ∧
      ∀ q e v, V q (ρ q.1 e v) = σ e (V q v)

end LoopGroup
