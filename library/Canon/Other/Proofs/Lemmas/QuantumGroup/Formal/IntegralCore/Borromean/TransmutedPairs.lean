import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.PairTerms

/-!
# Operations on transmuted pairs

Products and multiples of transmuted pairs are transmuted pairs, and so is a pair read in the other
order with the `K` of its weight moved across, as in the conjugate by the Cartan part of the
R-matrix of the exchanged pair.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 7.11.

## Main results

* `Canon.FormalQuantumGroup.IsTransmutedPair.mul`, `smul`: products and multiples.
* `Canon.FormalQuantumGroup.IsTransmutedPair.swap`: the exchanged pair.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {ι : Type*}
  {e : ι → FormalQuantumGroup D.a d} {wt : ι → I →₀ ℤ} {s : ι → PowerSeries ℂ}
  (hd : ∀ i, (d i : ℂ) = D.d i)
  (hwt : ∀ J, IsRootWeight D d (wt J) (rootLeg D.a d 0 (e J)))
  (h1 : ∀ J K, rootLeg D.a d 0 (e J * e K) ∈ weightSpan e wt (wt J + wt K))
  (h2 : ∀ J K, (s J * s K) • rootLeg D.a d 0 (e J * e K) ∈ weightLattice e wt s (wt J + wt K))
  {g g₁ g₂ : I →₀ ℤ} {l r l₁ r₁ l₂ r₂ : RootPower D.a d 1}

include hd hwt h1 h2 in
/-- The product of two transmuted pairs is one. -/
theorem IsTransmutedPair.mul (hp₁ : IsTransmutedPair e wt s g₁ l₁ r₁)
    (hp₂ : IsTransmutedPair e wt s g₂ l₂ r₂) :
    IsTransmutedPair e wt s (g₁ + g₂) (l₁ * l₂) (r₁ * r₂) := by
  obtain ⟨hl₁, hr₁, l₁', r₁', hl₁', hr₁', hβ₁⟩ := hp₁
  obtain ⟨hl₂, hr₂, l₂', r₂', hl₂', hr₂', hβ₂⟩ := hp₂
  refine ⟨mul_mul_K_mem_weightSpan hd hwt h1 hl₁ hl₂, ?_, l₁' * l₂', r₁' * r₂',
    mul_mul_K_mem_weightLattice hd h2
      (isRootWeight_of_mul_K (isRootWeight_of_mem_weightLattice hwt hl₂')) hl₁' hl₂', ?_,
    fun m β ↦ ?_⟩
  · rw [neg_add]; exact mul_mem_weightSpan_of_gen h1 hr₁ hr₂
  · rw [neg_add]; exact mul_mem_weightLattice_of_gen h2 hr₁' hr₂'
  · exact (hβ₁ m (β.compl₁₂ (LinearMap.mulRight _ l₂) (LinearMap.mulRight _ r₂))).trans
      (hβ₂ m (β.compl₁₂ (LinearMap.mulLeft _ l₁') (LinearMap.mulLeft _ r₁')))

omit [DecidableEq I] in
/-- A multiple by an element of `ℤ[v, v⁻¹]` of a transmuted pair is one. -/
theorem IsTransmutedPair.smul (c : ℤ[T;T⁻¹]) (hp : IsTransmutedPair e wt s g l r) :
    IsTransmutedPair e wt s g (parameterHom c • l) r := by
  obtain ⟨hl, hr, l', r', hl', hr', hβ⟩ := hp
  refine ⟨?_, hr, parameterHom c • l', r', ?_, hr', fun m β ↦ by
    simp only [map_smul, LinearMap.smul_apply, hβ m β]⟩
  · rw [smul_mul_assoc]
    exact (weightSpan e wt g).smul_mem (⟨_, c, rfl⟩ : ↥parameterHom.range) hl
  · rw [smul_mul_assoc]
    exact (weightLattice e wt s g).smul_mem (⟨_, parameterHom_mem c⟩ : rootCyclotomicRing) hl'

include hd hwt h1 h2 in
/-- When the lattices contain the even `K`, the exchanged pair, with `K` of the weight moved
across, is a transmuted pair of the opposite weight. -/
theorem IsTransmutedPair.swap (hK : ∀ γ : I →₀ ℤ, rootLeg D.a d 0 (K D.a d (γ + γ)) ∈
    weightSpan e wt 0)
    (hK' : ∀ γ : I →₀ ℤ, rootLeg D.a d 0 (K D.a d (γ + γ)) ∈ weightLattice e wt s 0)
    (hp : IsTransmutedPair e wt s g l r) :
    IsTransmutedPair e wt s (-g) (r * rootLeg D.a d 0 (K D.a d g))
      (rootLeg D.a d 0 (K D.a d (-g)) * l) := by
  obtain ⟨hl, hr, l', r', hl', hr', hβ⟩ := hp
  have hpast : ∀ {x : RootPower D.a d 1}, IsRootWeight D d g x →
      rootLeg D.a d 0 (K D.a d (-g)) * x = parameterHom (T (D.form (-g) g)) •
        (x * rootLeg D.a d 0 (K D.a d g) * rootLeg D.a d 0 (K D.a d (-g + -g))) := fun hx ↦ by
    rw [hx.K_mul hd, ← parameterHom_T, mul_assoc, ← map_mul, K_mul_K,
      show g + (-g + -g) = -g by abel]
  refine ⟨?_, ?_, r' * rootLeg D.a d 0 (K D.a d g), rootLeg D.a d 0 (K D.a d (-g)) * l', ?_, ?_,
    fun m β ↦ ?_⟩
  · rwa [mul_K_mul_K_neg]
  · rw [neg_neg, hpast (isRootWeight_of_mul_K (isRootWeight_of_mem_weightSpan hwt hl))]
    refine (weightSpan e wt g).smul_mem (⟨_, _, rfl⟩ : ↥parameterHom.range) ?_
    simpa using mul_mem_weightSpan_of_gen h1 hl (hK (-g))
  · rwa [mul_K_mul_K_neg]
  · rw [neg_neg, hpast (isRootWeight_of_mul_K (isRootWeight_of_mem_weightLattice hwt hl'))]
    refine (weightLattice e wt s g).smul_mem (⟨_, parameterHom_mem _⟩ : rootCyclotomicRing) ?_
    simpa using mul_mem_weightLattice_of_gen h2 hl' (hK' (-g))
  · exact hβ m ((β.compl₁₂ (LinearMap.mulRight _ (rootLeg D.a d 0 (K D.a d g)))
      (LinearMap.mulLeft _ (rootLeg D.a d 0 (K D.a d (-g))))).flip)

end Canon.FormalQuantumGroup

end
