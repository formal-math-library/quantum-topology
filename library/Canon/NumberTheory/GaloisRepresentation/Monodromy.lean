import Canon.RingTheory.Perfectoid.AlmostPurity
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.Valuation.RamificationGroup

noncomputable section

open Polynomial

namespace PerfectoidTilt.CompatibleRoots

variable {k Ks : Type*} [Field k] [Field Ks] [Algebra k Ks] {ℓ : ℕ} {ϖ : k}

/-- The `ℓ`-adic Kummer cocycle of a compatible system `c = (ϖ^{1/ℓⁿ})ₙ` of `ℓ`-power roots of
`ϖ ∈ k^×` in `Ks`: `σ ↦ (σ(ϖ^{1/ℓⁿ}) · (ϖ^{1/ℓⁿ})⁻¹)ₙ ∈ ℤ_ℓ(1) = lim μ_{ℓⁿ}(Ks)`, defined on all of
`Gal(Ks/k)`; its restriction to inertia is the tame character `t_ℓ`.
See more: Scholze, Perfectoid spaces, §9, unnumbered (p. 47, before Proposition 9.1).
Catalogue: nt-def-the-maximal-pro-quotient-of-inertia-and-its-character-t. -/
def kummerCocycle (hϖ : ϖ ≠ 0) (c : CompatibleRoots Ks ℓ (algebraMap k Ks ϖ))
    (σ : Ks ≃ₐ[k] Ks) : CompatibleRoots Ks ℓ 1 :=
  ⟨(⟨fun n => σ (c.root n) * (c.root n)⁻¹, fun n => by
      have h : c.root (n + 1) ^ ℓ = c.root n := c.1.2 n
      rw [mul_pow, inv_pow, ← map_pow, h]⟩ : Perfection Ks ℓ), by
    change σ (c.root 0) * (c.root 0)⁻¹ = 1
    rw [show c.root 0 = algebraMap k Ks ϖ from c.2, AlgEquiv.commutes]
    exact mul_inv_cancel₀ ((_root_.map_ne_zero _).2 hϖ)⟩

end PerfectoidTilt.CompatibleRoots

namespace ValuationSubring

variable {k Ks : Type*} [Field k] [Field Ks] [Algebra k Ks] (A : ValuationSubring Ks) {ℓ : ℕ}

/-- The `ℓ`-adic tame character `t_ℓ : I_k → ℤ_ℓ(1)` of the inertia subgroup `I_k` of the valuation
ring `A` of `Ks`: for a uniformiser `ϖ` of `k` (an irreducible element of `A ∩ k`) and a compatible
system `c = (ϖ^{1/ℓⁿ})ₙ` of its `ℓ`-power roots, `t_ℓ(σ) = (t_{ℓ,n}(σ))ₙ ∈ lim μ_{ℓⁿ}` with
`σ(ϖ^{1/ℓⁿ}) = t_{ℓ,n}(σ) ϖ^{1/ℓⁿ}`. Its image is the maximal pro-`ℓ` quotient of `I_k` (`ℓ ≠ p`).
See more: Scholze, Perfectoid spaces, §9, unnumbered (p. 47, before Proposition 9.1).
Catalogue: nt-def-the-maximal-pro-quotient-of-inertia-and-its-character-t. -/
def tameCharacter {ϖ : A.comap (algebraMap k Ks)} (hϖ : Irreducible ϖ)
    (c : PerfectoidTilt.CompatibleRoots Ks ℓ (algebraMap k Ks ϖ)) (σ : A.inertiaSubgroup k) :
    PerfectoidTilt.CompatibleRoots Ks ℓ 1 :=
  c.kummerCocycle (fun h => hϖ.ne_zero (Subtype.ext h))
    ((σ : A.decompositionSubgroup k) : Ks ≃ₐ[k] Ks)

end ValuationSubring

namespace Representation

variable {E G V : Type*} [Field E] [Group G] [AddCommGroup V] [Module E V] [FiniteDimensional E V]

/-- The Euler polynomial `det(1 - T Φ | V^I) ∈ E[T]` of `Φ ∈ G` on the invariants `V^I` of a normal
subgroup `I` (which `Φ` preserves): the reverse of the characteristic polynomial of `Φ` on `V^I`.
See more: Scholze, Perfectoid spaces, §9, unnumbered (p. 48, after Conjecture 9.3).
Catalogue: nt-con-l-function-attached-to-an-adic-galois-representation. -/
def eulerPolynomial (ρ : Representation E G V) (I : Subgroup G) [I.Normal] (Φ : G) : E[X] :=
  (LinearMap.charpoly ((ρ Φ).restrict (p := invariants (ρ.comp I.subtype))
    (q := invariants (ρ.comp I.subtype)) fun v hv => by
      rw [mem_invariants] at hv ⊢
      intro g
      have hg : Φ⁻¹ * (g : G) * Φ⁻¹⁻¹ ∈ I := ‹I.Normal›.conj_mem _ g.2 _
      have h := hv ⟨_, hg⟩
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, inv_inv] at h ⊢
      rw [← Module.End.mul_apply, ← map_mul, show (g : G) * Φ = Φ * (Φ⁻¹ * g * Φ) by group,
        map_mul, Module.End.mul_apply, h])).reverse

variable {K Ks : Type*} [Field K] [Field Ks] [Algebra K Ks]

open Classical in
/-- The local L-factor `L_v(V, s) = det(1 - q^{-s} Φ | V^{I_v})⁻¹ ∈ ℂ` of a representation `V` of
`Gal(Ks/K)` at the finite place `v` of `K` given by the valuation ring `O`, with `q = |𝒪_v/𝔪_v|`,
read in `ℂ` through `ι : E → ℂ`. Here `I_v ⊴ D_v` are the inertia and decomposition groups of a
valuation ring `A` of `Ks` over `O`, and `Φ ∈ D_v` is a geometric Frobenius (`Φ⁻¹` acts as
`x ↦ x^q` on the residue field of `A`); the factor is `1` if no such `(A, Φ)` exists.
See more: Scholze, Perfectoid spaces, §9, unnumbered (p. 48, after Conjecture 9.3).
Catalogue: nt-con-l-function-attached-to-an-adic-galois-representation. -/
def galoisLocalLFactor (ι : E →+* ℂ) (ρ : Representation E (Ks ≃ₐ[K] Ks) V) (O : ValuationSubring K)
    (s : ℂ) : ℂ :=
  if h : ∃ (A : ValuationSubring Ks) (Φ : A.decompositionSubgroup K),
      A.comap (algebraMap K Ks) = O ∧
      ∀ x : A, Φ⁻¹ • x - x ^ Nat.card (IsLocalRing.ResidueField O) ∈ IsLocalRing.maximalIdeal A then
    haveI : (h.choose.inertiaSubgroup K).Normal :=
      show (h.choose.inertiaSubgroup K).Normal from MonoidHom.normal_ker _
    (((eulerPolynomial (ρ.comp (h.choose.decompositionSubgroup K).subtype)
      (h.choose.inertiaSubgroup K) h.choose_spec.choose).map ι).eval
        ((Nat.card (IsLocalRing.ResidueField O) : ℂ) ^ (-s)))⁻¹
  else 1

/-- The L-function `L(V, s) = ∏_{v ∤ ℓ} L_v(V, s)` of an `ℓ`-adic representation `V` of
`Gal(Ks/K)`: the Euler product of the local factors over the finite places `v ∤ ℓ` of `K`, the
valuation rings `O ≠ K` in which `ℓ` is a unit (Mathlib's `tprod`, which is `1` off convergence).
See more: Scholze, Perfectoid spaces, §9, unnumbered (p. 48, after Conjecture 9.3).
Catalogue: nt-con-l-function-attached-to-an-adic-galois-representation. -/
def galoisLFunction (ι : E →+* ℂ) (ρ : Representation E (Ks ≃ₐ[K] Ks) V) (ℓ : ℕ) (s : ℂ) : ℂ :=
  ∏' v : {O : ValuationSubring K // O ≠ ⊤ ∧ IsUnit (ℓ : O)}, galoisLocalLFactor ι ρ v.1 s

end Representation
