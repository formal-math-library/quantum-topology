/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.EquivariantSplitting.Coinduced
import Canon.Lemmas.MatrixFactorization.ProductSpace
import Canon.Lemmas.OblomkovRozansky.StabilisationOperators
import Canon.MatrixFactorization.Equivariant.Sections
import Canon.OblomkovRozansky.Descent.Strict
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# Koszul matrix factorizations

A Koszul matrix has rows `[a_k | b_k | θ_k]` with `∑ a_k b_k = F`.  Its factorization is the
exterior algebra on the generators `θ_k` with the differential
`v ↦ (∑ a_k θ_k) ∧ v + (∑ b_k θ_k*) ⌋ v`.  This is a strictly equivariant factorization.

An equivariant factorization `X = (M, D, ∂)` can have corrections `∂`.  It is presented by a Koszul
matrix if the factorization `X^♯ = (M, D)` without them is that of the matrix.

## Main definitions

* `FurtherNotions.IsKoszulFactorization`: a strictly equivariant factorization is that of a Koszul
  matrix.
* `FurtherNotions.sharp`: an equivariant factorization without its corrections.
* `FurtherTheory.KoszulPresentation`: without its corrections, an equivariant factorization is that
  of a Koszul matrix.
-/

noncomputable section

open MatrixFactorization OblomkovRozansky FurtherTheory.EquivariantSplitting

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι]

namespace FurtherNotions

/-- The strictly equivariant factorization `K = (M, D)` is the Koszul matrix factorization
`K(V, d_l, d_r)` of the matrix with the rows `[a k | b k | θ_k]`, with `gens` on the products of the
generators.  Here `V` is the free module over the regular functions on the generators `θ_k`, on
which the group acts by `ρ`.  The elements `d_l = ∑ a_k θ_k` of `V` and `d_r = ∑ b_k θ_k^*` of its
dual satisfy `(d_l, d_r) = F`.  The module `M` is the exterior algebra of `V`, and
`D v = d_l ∧ v + d_r · v`.

See more: oblomkov-rozansky-knot-homology-sheaves p.14
Convention: the group acts on the generators with constant coefficients, as `M = ℂ[Z] ⊗ W` on p.39 and p.45.  `D` is invariant up to its degree `t` under `T_sc`, as on p.46. -/
structure IsKoszulFactorization (a b : ι → S.Point → ℂ)
    (ρ : EquivGroup G n ℓ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (K : StrictFactorization S F)
    (gens : ExteriorAlgebra ℂ (ι → ℂ) ≃ₗ[ℂ] K.1.carrier) : Prop where
  /-- The components of `d_l` are regular functions. -/
  left_mem : ∀ k, a k ∈ S.ring
  /-- The components of `d_r` are regular functions. -/
  right_mem : ∀ k, b k ∈ S.ring
  /-- `(d_l, d_r) = F`. -/
  sum_mul : ∀ z, ∑ k, a k z * b k z = F z
  /-- The action of the group extends the action on the generators. -/
  rep_gens : ∀ h v, K.1.rep h (gens v) = gens (ExteriorAlgebra.map (ρ h) v)
  /-- The generators are odd. -/
  sign_gens : ∀ v, K.1.sign (gens v) = gens (CliffordAlgebra.involute v)
  /-- `D v = d_l ∧ v + d_r · v`. -/
  diff_gens : ∀ z v, K.1.diff ∅ z (gens v) = gens (ExteriorAlgebra.ι ℂ (fun k => a k z) * v +
    CliffordAlgebra.contractLeft (∑ k, b k z • LinearMap.proj k) v)

/-- The same variety with the action of `G × T^ℓ × T_sc` alone: `B^ℓ` acts by its diagonals. -/
abbrev strongSpace (S : BorelSpace G R₀ n ℓ) : BorelSpace G R₀ n ℓ where
  Point := S.Point
  action := MulAction.compHom S.Point torusProj
  ring := S.ring
  regular_inv := S.regular_inv
  regular_smul a ha := prodRing_comp_map torusProj id (fun _ => torusProj_mem_equivGroupRing)
    (fun _ h => h) (S.regular_smul a ha)

/-- The differential commutes with `G × T^ℓ × T_sc`, up to its degree `t`. -/
theorem diff_torusProj_smul (X : MixedFactorization S F) (h : EquivGroup G n ℓ) (z : S.Point)
    (w : X.carrier) : X.diff ∅ (torusProj h • z) (X.rep (torusProj h) w) =
      (h.2.2.2 : ℂ) • X.rep (torusProj h) (X.diff ∅ z w) := by
  have e := X.homogeneous.equivariant (torusPart h) ∅ z w
  rwa [monomialWeight_empty, MonoidHom.one_apply, Units.val_one, one_mul, zpow_one] at e

/-- The factorization `X^♯ = (M, D)`, which forgets the corrections `∂` of `X = (M, D, ∂)`.  It is
strictly equivariant for `G × T^ℓ × T_sc`. -/
def sharp (X : MixedFactorization S F) : StrictFactorization (strongSpace S) F :=
  ⟨.ofStrict (strongSpace S) F (X.rep.comp torusProj)
    (fun v => comp_mem_regularMaps _ (fun _ => torusProj_mem_equivGroupRing) (X.rational v))
    X.sign X.sign_sign (fun _ => X.sign_rep _) (X.diff ∅) (X.homogeneous.regular ∅)
    (FurtherTheory.sign_diff_empty X) (fun s => diff_torusProj_smul X (strongIncl G n ℓ s))
    (fun a t z w => (diff_torusProj_smul X (rootSubgroup a t) z w).trans (one_smul ℂ _))
    fun z w => FurtherTheory.diff_diff_empty X (const_mem_regularMaps w) z,
    fun _ hT => Forms.single_apply_ne hT _⟩

end FurtherNotions

namespace FurtherTheory

open FurtherNotions

/-- A presentation of an equivariant factorization `X = (M, D, ∂)` by the Koszul matrix with the
rows `[a k | b k | θ_k]`: the factorization `X^♯ = (M, D)` is the Koszul matrix factorization
`K(V, d_l, d_r)`, and the group acts on the generators `θ_k` of `V` by `ρ`.

See more: oblomkov-rozansky-knot-homology-sheaves p.14
See more: oblomkov-rozansky-knot-homology-sheaves p.39; `♯`
See more: oblomkov-rozansky-knot-homology-sheaves p.65; objects `C` with `C^♯` given by Koszul matrices
Convention: `∂` belongs to `X`, not to the matrix, as for `C^♯` on p.65: if it vanishes, `X` is the `K` of p.14 (proved).  The group acts on the generators with constant coefficients, as `M = ℂ[Z] ⊗ W` on p.39; functions as coefficients, as on p.77, are corrections (proved). -/
structure KoszulPresentation (a b : ι → S.Point → ℂ)
    (ρ : EquivGroup G n ℓ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (X : MixedFactorization S F) where
  /-- `M` is the exterior algebra of `V`: it is free on the products of the generators. -/
  gens : ExteriorAlgebra ℂ (ι → ℂ) ≃ₗ[ℂ] X.carrier
  /-- The action of the group extends the action on the generators. -/
  rep_gens : ∀ h v, X.rep h (gens v) = gens (ExteriorAlgebra.map (ρ h) v)
  /-- `X^♯ = K(V, d_l, d_r)`. -/
  isKoszul : IsKoszulFactorization (S := strongSpace S) a b (fun h => ρ (torusProj h))
    (sharp X) gens

/-- With one form the corrections take the product of the generators in `R` to no multiple of
itself. -/
def KoszulPresentation.IsNormalised [LinearOrder ι] {a b : ι → S.Point → ℂ}
    {ρ : EquivGroup G n ℓ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} {X : MixedFactorization S F}
    (P : KoszulPresentation a b ρ X) (R : Finset ι) : Prop :=
  ∀ r z, (Pi.basisFun ℂ ι).ExteriorAlgebra.repr
    (P.gens.symm (X.diff {r} z (P.gens ((Pi.basisFun ℂ ι).ExteriorAlgebra R)))) R = 0

/-- The action through the tori on generators of weights `χ k`.  Functions `f` of weight `χ` are
those with `f (s z) = χ s * f z`, so vectors of weight `χ` are multiplied by `χ⁻¹`. -/
def weightAction (χ : ι → StrongGroup G n ℓ → ℂˣ) (h : EquivGroup G n ℓ) :
    (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.mulLeft ℂ fun k => (((χ k (strongProj G n ℓ h))⁻¹ : ℂˣ) : ℂ)

end FurtherTheory
