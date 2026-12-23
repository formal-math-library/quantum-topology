/-
Twisted intersection numbers of cocycles with compact support.
-/
import Canon.Lemmas.Duality.OrientationSmall
import Canon.Lemmas.Knot.TwistedPairing
import Canon.Lemmas.CassonGordon.Twisted.CoverChains
import Canon.Lemmas.RelativeCohomology.Basic.Basic

/-!
# Twisted intersection numbers of cocycles with compact support

On an oriented 4-manifold the twisted intersection number of two twisted cocycles, the second
with compact support, does not depend on the fundamental chain of a compact set off which the
second vanishes, as the integrand is a cocycle.  It is the value of the first on the cap of the
second with the chain, a twisted cycle, and it is hermitian.

## Main definitions

* `FarTopology.CG.Anchor.twistedCap a z ψ`: the cap.
* `FarTopology.CG.Anchor.CompactCocycle O a`: cocycles with compact support, with a chain.

## Main results

* `FarTopology.CG.Anchor.twistedPairing_singularChainBoundary`: boundaries give zero.
* `FarTopology.CG.Anchor.twistedPairing_eq_of_isOrientedFundamentalChain`: independence.
* `FarTopology.CG.Anchor.CompactCocycle.pairing_symm`: hermitian symmetry.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set
open scoped LaurentPolynomial
open Knot.IsTwistedIntersectionMatrix
open Knot.CassonGordon (twistedBoundary twistedDifferential linearCombination_twistedDifferential
  twistedDifferential_monomial multiplier)

noncomputable section

namespace FarTopology.CG.Anchor

variable {X : Type} [TopologicalSpace X] {m : ℕ} {a : singularCochain X (ZMod m × ℤ) 1}

/-- The integrand of the twisted intersection number of two cocycles is a cocycle: the
intersection number on the boundary of a chain is zero. -/
theorem twistedPairing_singularChainBoundary (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    {φ ψ : singularCochain X ℂ[T;T⁻¹] 2} (hφ : twistedCoboundary a φ = 0)
    (hψ : twistedCoboundary a ψ = 0) (w : singularChain X 5) :
    twistedPairing a (singularChainBoundary X 5 w) φ ψ = 0 := by
  rw [twistedPairing_eq_linearCombination, ← linearCombination_singularCoboundary_eq (R := ℤ)]
  suffices h : singularCoboundary ℤ X ℂ[T;T⁻¹] 4
      (fun ρ => twistedPairing a (Finsupp.single ρ 1) φ ψ) = 0 by
    rw [h]
    simp
  funext ρ
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_six]
  simp only [δ_eq_reindex, twistedPairing_single, one_smul, reindex_reindex]
  have e3 : ∀ (f : Fin 5 → Fin 6) i j k, f ∘ ![i, j, k] = ![f i, f j, f k] := fun f i j k =>
    funext fun l => by fin_cases l <;> rfl
  have e2 : ∀ (f : Fin 5 → Fin 6) i j, f ∘ ![i, j] = ![f i, f j] := fun f i j =>
    funext fun l => by fin_cases l <;> rfl
  have s0 : (0 : Fin 6).succAbove = ![1, 2, 3, 4, 5] := by decide
  have s1 : (1 : Fin 6).succAbove = ![0, 2, 3, 4, 5] := by decide
  have s2 : (2 : Fin 6).succAbove = ![0, 1, 3, 4, 5] := by decide
  have s3 : (3 : Fin 6).succAbove = ![0, 1, 2, 4, 5] := by decide
  have s4 : (4 : Fin 6).succAbove = ![0, 1, 2, 3, 5] := by decide
  have s5 : (5 : Fin 6).succAbove = ![0, 1, 2, 3, 4] := by decide
  simp only [e3, e2, s0, s1, s2, s3, s4, s5, Matrix.cons_val]
  norm_num [Pi.zero_apply]
  have p123 := trivialised_cocycle hφ ρ 1 2 3
  have c234 := congrArg conjugate (trivialised_cocycle hψ ρ 2 3 4)
  have c345 := congrArg conjugate (trivialised_cocycle hψ ρ 3 4 5)
  have c235 := congrArg conjugate (trivialised_cocycle hψ ρ 2 3 5)
  have c245 := congrArg conjugate (trivialised_cocycle hψ ρ 2 4 5)
  rw [monomial_edge ha ρ 1 3] at *
  simp only [conjugate_mul, conjugate_add, conjugate_sub, conjugate_monomial, neg_neg] at *
  linear_combination (monomial (-a (reindex ![0, 3] ρ)) * conjugate (ψ (reindex ![3, 4, 5] ρ))) *
      p123 +
    φ (reindex ![0, 1, 2] ρ) * (c345 - c245 + c235 - c234)

/-- Chains that are homologous relative to a set on which the second cocycle vanishes have the same
twisted intersection numbers. -/
theorem twistedPairing_eq_of_homologousRel (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    {φ ψ : singularCochain X ℂ[T;T⁻¹] 2} (hφ : twistedCoboundary a φ = 0)
    (hψ : twistedCoboundary a ψ = 0) {S : Set X} (hψS : ψ ∈ relativeCochains ℤ X ℂ[T;T⁻¹] S 2)
    {z z' : singularChain X 4} (h : HomologousRel S z z') :
    twistedPairing a z φ ψ = twistedPairing a z' φ ψ := by
  obtain ⟨w, u, hu, hw⟩ := h
  have h0 := twistedPairing_singularChainBoundary ha hφ hψ w
  have hu0 : twistedPairing a u φ ψ = 0 := by
    rw [twistedPairing_eq_linearCombination]
    refine linearCombination_eq_zero_of_mem_relativeCochains
      (R := ℤ) (mem_relativeCochains_iff_forall.2 fun ρ hρ => ?_) hu
    rw [twistedPairing_single, mem_relativeCochains_iff_forall.1 hψS _
      (forall_toMap_reindex_mem hρ _), mul_zero, conjugate_zero, mul_zero, smul_zero]
  rw [hw] at h0
  simp only [twistedPairing, map_sub] at h0 hu0 ⊢
  rw [hu0, sub_zero, sub_eq_zero] at h0
  exact h0.symm

/-- The cap of a cochain with a chain, a twisted chain of degree two. -/
def twistedCap (a : singularCochain X (ZMod m × ℤ) 1) (z : singularChain X 4)
    (ψ : singularCochain X ℂ[T;T⁻¹] 2) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌ →₀ ℂ[T;T⁻¹] :=
  Finsupp.linearCombination ℤ (fun σ =>
    Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 2 4).op σ)
      (conjugate (monomial (a ((TopCat.toSSet.obj (TopCat.of X)).δ 1
          ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 2 4).op σ))) *
        ψ ((TopCat.toSSet.obj (TopCat.of X)).map (backFace 2 4).op σ)))) z

/-- The value of a cochain on the cap is the intersection number. -/
theorem linearCombination_twistedCap (a : singularCochain X (ZMod m × ℤ) 1)
    (z : singularChain X 4) (φ ψ : singularCochain X ℂ[T;T⁻¹] 2) :
    Finsupp.linearCombination ℂ[T;T⁻¹] φ (twistedCap a z ψ) = twistedPairing a z φ ψ := by
  induction z using Finsupp.induction_linear with
  | zero => simp [twistedCap, twistedPairing]
  | add f g hf hg =>
    simp only [twistedCap, twistedPairing, map_add] at hf hg ⊢
    rw [hf, hg]
  | single σ j =>
    simp only [twistedCap, twistedPairing, Finsupp.linearCombination_single, map_zsmul]
    rw [smul_eq_mul, mul_comm]

/-- The cap of a cocycle vanishing where the boundary of the chain lies is a cycle. -/
theorem twistedBoundary_twistedCap (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1) {S : Set X}
    {z : singularChain X 4} (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3)
    {ψ : singularCochain X ℂ[T;T⁻¹] 2} (hψS : ψ ∈ relativeCochains ℤ X ℂ[T;T⁻¹] S 2)
    (hψ : twistedCoboundary a ψ = 0) :
    twistedBoundary (multiplier a) 2 (twistedCap a z ψ) = 0 := by
  classical
  refine Finsupp.ext fun τ => ?_
  have h := linearCombination_twistedDifferential (multiplier a) 1 (Pi.single τ (1 : ℂ[T;T⁻¹]))
    (twistedCap a z ψ)
  rw [linearCombination_twistedCap, twistedDifferential_monomial,
    ← conjugate_conjugate (twistedPairing a z _ ψ), conjugate_twistedPairing ha hz hψS hψ
      (twistedCoboundary_twistedCoboundary ha (Pi.single τ (1 : ℂ[T;T⁻¹]))),
    twistedPairing_twistedCoboundary_right ha hz hψS hψ, conjugate_zero,
    Finsupp.linearCombination_apply, Finsupp.sum] at h
  rw [Finsupp.zero_apply, h, Finset.sum_eq_single τ]
  · simp
  · exact fun σ _ hσ => by simp [hσ]
  · intro hτ
    simp [Finsupp.notMem_support_iff.1 hτ]

variable [T2Space X] {O : singularChain X 4 → X → Prop}

/-- **Independence of the chain.** -/
theorem twistedPairing_eq_of_isOrientedFundamentalChain (hO : IsOrientation O)
    (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1) {φ ψ : singularCochain X ℂ[T;T⁻¹] 2}
    (hφ : twistedCoboundary a φ = 0) (hψ : twistedCoboundary a ψ = 0) {K : Set X}
    (hK : IsCompact K) (hψK : ψ ∈ relativeCochains ℤ X ℂ[T;T⁻¹] Kᶜ 2) {z z' : singularChain X 4}
    (hz : IsOrientedFundamentalChain O K z) (hz' : IsOrientedFundamentalChain O K z') :
    twistedPairing a z φ ψ = twistedPairing a z' φ ψ :=
  twistedPairing_eq_of_homologousRel ha hφ hψ hψK (hz.homologousRel hO hK hz')

/-- A twisted cocycle with compact support, with a compact set off which it vanishes and a
fundamental chain of this set. -/
structure CompactCocycle (O : singularChain X 4 → X → Prop)
    (a : singularCochain X (ZMod m × ℤ) 1) where
  /-- The cocycle. -/
  toCochain : singularCochain X ℂ[T;T⁻¹] 2
  /-- The compact set. -/
  carrier : Set X
  /-- The chain. -/
  chain : singularChain X 4
  isCompact : IsCompact carrier
  vanishes : toCochain ∈ relativeCochains ℤ X ℂ[T;T⁻¹] carrierᶜ 2
  cocycle : twistedCoboundary a toCochain = 0
  isFundamental : IsOrientedFundamentalChain O carrier chain

namespace CompactCocycle

omit [T2Space X] in
/-- The cap of a cocycle with its chain is a cycle. -/
theorem twistedBoundary_cap (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    (ψ : CompactCocycle O a) :
    twistedBoundary (multiplier a) 2 (twistedCap a ψ.chain ψ.toCochain) = 0 :=
  twistedBoundary_twistedCap ha ψ.isFundamental.1 ψ.vanishes ψ.cocycle

/-- A cocycle vanishing off a compact set has such a chain. -/
theorem exists_toCochain_eq (hO : IsOrientation O) {φ : singularCochain X ℂ[T;T⁻¹] 2}
    (hφ : twistedCoboundary a φ = 0) {K : Set X} (hK : IsCompact K)
    (hφK : φ ∈ relativeCochains ℤ X ℂ[T;T⁻¹] Kᶜ 2) :
    ∃ x : CompactCocycle O a, x.toCochain = φ ∧ x.carrier = K :=
  have ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO hK
  ⟨⟨φ, K, z, hK, hφK, hφ, hz⟩, rfl, rfl⟩

/-- **Hermitian symmetry.** -/
theorem pairing_symm (hO : IsOrientation O) (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    (φ ψ : CompactCocycle O a) :
    conjugate (twistedPairing a φ.chain ψ.toCochain φ.toCochain) =
      twistedPairing a ψ.chain φ.toCochain ψ.toCochain := by
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO (φ.isCompact.union ψ.isCompact)
  rw [twistedPairing_eq_of_isOrientedFundamentalChain hO ha ψ.cocycle φ.cocycle φ.isCompact
      φ.vanishes φ.isFundamental (hz.mono subset_union_left),
    twistedPairing_eq_of_isOrientedFundamentalChain hO ha φ.cocycle ψ.cocycle ψ.isCompact
      ψ.vanishes ψ.isFundamental (hz.mono subset_union_right)]
  exact conjugate_twistedPairing ha hz.1
    (mem_relativeCochains_iff_forall.2 fun ρ hρ => mem_relativeCochains_iff_forall.1 φ.vanishes ρ
      fun s h => hρ s (Or.inl h)) φ.cocycle ψ.cocycle

end CompactCocycle

end FarTopology.CG.Anchor
