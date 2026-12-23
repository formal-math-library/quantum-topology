import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.InfiniteSum.Defs

noncomputable section

open scoped InnerProductSpace

universe u

namespace ConjClasses

variable {Ĝ V : Type*} [Group Ĝ] [AddCommGroup V] [Module ℂ V]

/-- The local L-factor `L(s, π_v, ρ) = det(1 - ρ(α(π_v)) N(v)^{-s})⁻¹` of an unramified `π_v`
whose Satake parameter is the class `c` of `Ĝ`, for `ρ` a representation of `Ĝ` and `q = N(v)`;
for `ρ : Ĝ → GL_n(ℂ)` it is `∏_j (1 - α_j q^{-s})⁻¹`, `α_j` the eigenvalues of `ρ(c)`.
See more: clay-harmonic-analysis-trace-formula, p. 661, eq. (6)-(8).
Catalogue: nt-def-local-l-function-langlands-satake-definition. -/
def satakeLFactor (ρ : Representation ℂ Ĝ V) (q : ℕ) (c : ConjClasses Ĝ) (s : ℂ) : ℂ :=
  Quotient.lift (fun t => (LinearMap.det (1 - (q : ℂ) ^ (-s) • ρ t))⁻¹) (fun a b hab => by
    obtain ⟨g, rfl⟩ := isConj_iff.1 hab
    have e : (1 : Module.End ℂ V) - (q : ℂ) ^ (-s) • ρ (g * a * g⁻¹) =
        ρ g * (1 - (q : ℂ) ^ (-s) • ρ a) * ρ g⁻¹ := by
      rw [map_mul ρ, map_mul ρ, mul_sub, sub_mul, mul_one, ← map_mul ρ g g⁻¹, mul_inv_cancel,
        map_one ρ, mul_smul_comm, smul_mul_assoc]
    rw [e, map_mul LinearMap.det, map_mul LinearMap.det, mul_comm (LinearMap.det (ρ g)),
      mul_assoc, ← map_mul LinearMap.det (ρ g), ← map_mul ρ, mul_inv_cancel, map_one ρ,
      map_one LinearMap.det, mul_one]) c

end ConjClasses

namespace NumberField.InfinitePlace

/-- The archimedean local L-factor `L(s, π_w) = ∏_j Γ_w(s - μ_j(π_w))` at an infinite place `w`,
`μ` the parameters of `π_w`: `Γ_w(s) = π^{-s/2} Γ(s/2)` if `F_w = ℝ`, `Γ_w(s) = (2π)^{-s} Γ(s)`
(half of Mathlib's `Gammaℂ`) if `F_w = ℂ`.
See more: clay-harmonic-analysis-trace-formula, p. 661, eq. (6)-(8).
Catalogue: nt-def-local-l-function-langlands-satake-definition. -/
def archimedeanLFactor {K : Type*} [Field K] (w : InfinitePlace K) (μ : Multiset ℂ) (s : ℂ) : ℂ :=
  by classical exact Multiset.prod (μ.map fun m =>
    if w.IsReal then Complex.Gammaℝ (s - m) else Complex.Gammaℂ (s - m) / 2)

end NumberField.InfinitePlace

namespace Matrix.GeneralLinearGroup

open MvPolynomial

/-- `sym^k : GL₂(ℂ) → GL_{k+1}(ℂ)`: `GL₂(ℂ)` acting on the homogeneous polynomials of degree `k` in
`X₀, X₁` by the linear substitution `P(X) ↦ P(gᵀX)`, i.e. `Xᵢ ↦ ∑ⱼ gⱼᵢ Xⱼ`.
See more: clay-harmonic-analysis-trace-formula, p. 665, eq. (18).
Catalogue: nt-con-symmetric-power-l-function. -/
def symPowRep (k : ℕ) :
    Representation ℂ (GL (Fin 2) ℂ) (homogeneousSubmodule (Fin 2) ℂ k) where
  toFun g := (aeval fun i => ∑ j, (g : Matrix (Fin 2) (Fin 2) ℂ) j i • X j).toLinearMap.restrict
    fun p hp => by
      have h1 : ∀ i, (∑ j, (g : Matrix (Fin 2) (Fin 2) ℂ) j i • X j :
          MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 := fun i =>
        (mem_homogeneousSubmodule 1 _).1 (Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ ((mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X ℂ j)))
      have h2 := ((mem_homogeneousSubmodule k p).1 hp).aeval _ h1
      rw [one_mul] at h2
      exact (mem_homogeneousSubmodule k _).2 h2
  map_one' := LinearMap.ext fun p => Subtype.ext <| by
    have h : (aeval fun i => ∑ j, ((1 : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) j i •
        (X j : MvPolynomial (Fin 2) ℂ)) = AlgHom.id ℂ _ :=
      algHom_ext fun i => by
        simp only [Units.val_one, Matrix.one_apply, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, aeval_X, AlgHom.coe_id, id_eq]
    exact congrArg (fun φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ => φ p.1) h
  map_mul' g h := LinearMap.ext fun p => Subtype.ext <| by
    have e : (aeval fun i => ∑ j, ((g * h : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) j i •
        (X j : MvPolynomial (Fin 2) ℂ)) =
        (aeval fun i => ∑ j, (g : Matrix (Fin 2) (Fin 2) ℂ) j i •
            (X j : MvPolynomial (Fin 2) ℂ)).comp
          (aeval fun i => ∑ j, (h : Matrix (Fin 2) (Fin 2) ℂ) j i •
            (X j : MvPolynomial (Fin 2) ℂ)) :=
      algHom_ext fun i => by
        simp only [AlgHom.comp_apply, aeval_X, map_sum, map_smul, Units.val_mul, Matrix.mul_apply,
          Finset.smul_sum, Finset.sum_smul, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
    exact congrArg (fun φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ => φ p.1) e

/-- The symmetric power L-function `Λ(s, π, sym^k) = ∏_v L(s, π_v, sym^k)` over the places `v : P`
at which `π_v` has Satake class `c v` in `GL₂(ℂ)` and `N(v) = q v` (`∏'`, `1` if not multipliable).
See more: clay-harmonic-analysis-trace-formula, p. 665, eq. (18).
Catalogue: nt-con-symmetric-power-l-function. -/
def symPowEulerProduct (k : ℕ) {P : Type*} (q : P → ℕ) (c : P → ConjClasses (GL (Fin 2) ℂ))
    (s : ℂ) : ℂ :=
  ∏' v, ConjClasses.satakeLFactor (symPowRep k) (q v) (c v) s

end Matrix.GeneralLinearGroup

/-- A strongly continuous unitary representation `π : G → U(H)` of a topological group on a
Hilbert space `H`: a point of the space `R(G)` carrying the Fell topology.
See more: clay-harmonic-analysis-trace-formula, p. 668, prose.
Catalogue: nt-con-automorphic-dual. -/
structure HilbertUnitaryRep (G : Type u) [Group G] [TopologicalSpace G] where
  /-- The Hilbert space. -/
  H : Type u
  [instNormedAddCommGroup : NormedAddCommGroup H]
  [instInnerProductSpace : InnerProductSpace ℂ H]
  [instCompleteSpace : CompleteSpace H]
  /-- The action by unitary operators. -/
  ρ : G →* unitary (H →L[ℂ] H)
  /-- Strong continuity: each orbit map `g ↦ π(g)x` is continuous. -/
  continuous_apply (x : H) : Continuous fun g => (ρ g : H →L[ℂ] H) x

namespace HilbertUnitaryRep

attribute [instance] instNormedAddCommGroup instInnerProductSpace instCompleteSpace

section Fell

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- `π` is irreducible: `H ≠ 0` and the only closed `G`-stable subspaces are `0` and `H`; up to
unitary equivalence these are the points of the unitary dual `Ĝ`.
See more: clay-harmonic-analysis-trace-formula, p. 668, prose.
Catalogue: nt-con-automorphic-dual. -/
def IsIrreducible (π : HilbertUnitaryRep G) : Prop :=
  Nontrivial π.H ∧ ∀ W : Submodule ℂ π.H, IsClosed (W : Set π.H) →
    (∀ g, ∀ x ∈ W, (π.ρ g : π.H →L[ℂ] π.H) x ∈ W) → W = ⊥ ∨ W = ⊤

/-- The basic Fell set `W(π, x, Q, ε)`: the `σ` with vectors `y₁, …, yₙ` such that
`|⟨σ(g)yᵢ, yⱼ⟩ - ⟨π(g)xᵢ, xⱼ⟩| < ε` for all `g` in the compact `Q`.
See more: clay-harmonic-analysis-trace-formula, p. 668, prose.
Catalogue: nt-con-automorphic-dual. -/
def fellBasic (π : HilbertUnitaryRep G) {n : ℕ} (x : Fin n → π.H) (Q : TopologicalSpace.Compacts G)
    (ε : ℝ) : Set (HilbertUnitaryRep G) :=
  {σ | ∃ y : Fin n → σ.H, ∀ g ∈ Q, ∀ i j,
    ‖⟪(σ.ρ g : σ.H →L[ℂ] σ.H) (y i), y j⟫_ℂ - ⟪(π.ρ g : π.H →L[ℂ] π.H) (x i), x j⟫_ℂ‖ < ε}

/-- The Fell topology: generated by the range of `fellBasic`, the sets `W(π, x, Q, ε)`.
See more: clay-harmonic-analysis-trace-formula, p. 668, prose.
Catalogue: nt-con-automorphic-dual. -/
instance instTopologicalSpace : TopologicalSpace (HilbertUnitaryRep G) :=
  TopologicalSpace.generateFrom {W | ∃ (π : HilbertUnitaryRep G) (n : ℕ) (x : Fin n → π.H)
    (Q : TopologicalSpace.Compacts G) (ε : ℝ), fellBasic π x Q ε = W}

end Fell

end HilbertUnitaryRep

namespace Matrix.SpecialLinearGroup

/-- `Cont(v) = {μ_t = (1/2 + it, -2it, -1/2 + it) : t ∈ ℝ}`: the non-tempered spherical parameters
(normalised as in the source's eq. (4)) contributed by the Eisenstein integral of the `(2,1)`
parabolic of `SL₃` with trivial representation on its Levi.
See more: clay-harmonic-analysis-trace-formula, p. 670, eq. (29′).
Catalogue: nt-con-the-non-tempered-continuous-family-cont-v-for-sl3. -/
def contParametersSL3 : Set (Fin 3 → ℂ) :=
  {μ | ∃ t : ℝ, μ = ![1 / 2 + t * Complex.I, -2 * t * Complex.I, -1 / 2 + t * Complex.I]}

end Matrix.SpecialLinearGroup
