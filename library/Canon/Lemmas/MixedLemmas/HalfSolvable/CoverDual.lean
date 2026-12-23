/-
Dual cocycles on an infinite cyclic covering of an oriented 4-manifold.
-/
import Canon.Lemmas.Duality.Oriented.MiddlePairing
import Canon.Lemmas.StableMappingClass.Recon.Comparison.Supported
import Canon.Lemmas.MixedLemmas.HalfSolvable.TranslatePairing

/-!
# Dual cocycles on an infinite cyclic covering

Let `E` be an infinite cyclic covering of an oriented 4-manifold and `α` a 2-cocycle of `E` with
compact support which is Poincaré dual to the cycle `l`.  The integral of the product of a sum of
translates of `α` with a 2-cocycle `ω` of bounded height is the sum of the values of `ω` on the
translates of `l`.

## Main definitions

* `MixedLemmas.HalfSolvable.IsCoverLagrangian`: cycles with dual cocycles whose translates fill their
  own orthogonal complement.

## Main results

* `MixedLemmas.HalfSolvable.IsTurnHeight.linearCombination_transfer_cup_translateSum`: for `ω` of
  bounded height.
* `MixedLemmas.HalfSolvable.IsTurnHeight.cupPairing_translateSum`: for `ω` with compact support.
-/

open AlgebraicTopology CategoryTheory CyclicCovering Opposite Set Simplicial

noncomputable section

namespace MixedLemmas.HalfSolvable

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [AddAction ℤ E] {p : E → X}
  (hp : IsAddQuotientCoveringMap p ℤ) {θ : C(E, ℝ)} (hθ : IsTurnHeight θ)

/-- The transfer of the translate of a cochain. -/
theorem transfer_deck {n : ℕ} (k : ℤ) (φ : singularCochain E ℚ n) :
    transfer hp (singularCochainMap ℚ ℚ n (deck hp k) φ) = transfer hp φ := by
  rw [transfer_singularCochainMap hp hp (g := ContinuousMap.id X) (fun e => hp.map_vadd k)
    (fun j e => by
      show k +ᵥ (j +ᵥ e) = j +ᵥ (k +ᵥ e)
      rw [← add_vadd, ← add_vadd, add_comm])]
  rfl

/-- The translate of a cocycle is a cocycle. -/
theorem singularCoboundary_deck {n : ℕ} (k : ℤ) {φ : singularCochain E ℚ n}
    (hφ : singularCoboundary ℚ E ℚ n φ = 0) :
    singularCoboundary ℚ E ℚ n (singularCochainMap ℚ ℚ n (deck hp k) φ) = 0 := by
  rw [← singularCochainMap_singularCoboundary, hφ, map_zero]

/-- The cycles `l i` of an infinite cyclic covering of an oriented 4-manifold have intersection
number zero with all translates of each other, and their translates fill the rational homology
orthogonal to them, as far as cocycles of bounded height can see it.  This is said by dual cocycles
`α i`, with compact support over the set `L`. -/
structure IsCoverLagrangian (O : singularChain X 4 → X → Prop) (L : Set X) {m : ℕ}
    (α : Fin m → singularCochain E ℚ 2) (l : Fin m → singularChain E 2) : Prop where
  /-- The cochains `α i` are closed. -/
  cocycle : ∀ i, singularCoboundary ℚ E ℚ 2 (α i) = 0
  /-- The chains `l i` are cycles. -/
  cycle : ∀ i, singularChainBoundary E 2 (l i) = 0
  /-- The cochains `α i` have compact support over `L`. -/
  support : ∃ K : Set E, IsCompact K ∧ p '' K ⊆ L ∧ ∀ i, IsVanishingOn (α i) Kᶜ
  /-- The class of `α i` is Poincaré dual to that of `l i`. -/
  dual : ∀ i ω, singularCoboundary ℚ E ℚ 2 ω = 0 →
    Oriented.cupPairing (pullbackOrientation (proj hp) O) univ ω (α i) =
      Finsupp.linearCombination ℤ ω (l i)
  /-- All equivariant intersection numbers vanish. -/
  isotropic : ∀ i j k,
    Finsupp.linearCombination ℤ (α i) (singularChainPush 2 (deck hp k) (l j)) = 0
  /-- A cocycle of bounded height which vanishes on all translates of the `l i` vanishes on the
  cycles orthogonal to these. -/
  orthogonal : ∀ θ : C(E, ℝ), IsTurnHeight θ → ∀ K : Set E, Bornology.IsBounded (θ '' K) →
    ∀ ω, IsVanishingOn ω Kᶜ → singularCoboundary ℚ E ℚ 2 ω = 0 →
    (∀ i k, Finsupp.linearCombination ℤ ω (singularChainPush 2 (deck hp k) (l i)) = 0) →
    ∀ Z, singularChainBoundary E 2 Z = 0 →
    (∀ i k, Finsupp.linearCombination ℤ (α i) (singularChainPush 2 (deck hp k) Z) = 0) →
    Finsupp.linearCombination ℤ ω Z = 0

variable {O : singularChain X 4 → X → Prop} {L : Set X} {z : singularChain X 4}
  (hz : IsOrientedFundamentalChain O L z) {α ω : singularCochain E ℚ 2}
  (hα : singularCoboundary ℚ E ℚ 2 α = 0) {K : Set E} (hK : IsCompact K)
  (hαK : IsVanishingOn α Kᶜ) (hL : p '' K ⊆ L)

include hθ hz hα hK hαK hL in
/-- The integral of the product with a cocycle with compact support does not depend on the order of
the factors. -/
theorem IsTurnHeight.linearCombination_transfer_comm (hω : singularCoboundary ℚ E ℚ 2 ω = 0) :
    Finsupp.linearCombination ℤ
        (transfer hp (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 α ω)) z =
      Finsupp.linearCombination ℤ
        (transfer hp (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 ω α)) z := by
  have hflip : (LinearMap.mul ℚ ℚ).flip = LinearMap.mul ℚ ℚ :=
    LinearMap.ext fun a => LinearMap.ext fun b => mul_comm b a
  have hb : Bornology.IsBounded (θ '' K) := (hK.image θ.continuous).isBounded
  have h := StableMappingClass.cochainCupAux_sub_mem_relativeCoboundaries_of_left (R := ℚ)
    (S := Kᶜ) (LinearMap.mul ℚ ℚ) (p := 2) (q := 2) (φ := α) (ψ := ω)
    ⟨mem_relativeCochains_iff_isVanishingOn.2 hαK, hα⟩ hω
  rw [hflip, (even_two.mul_right 2).neg_one_pow, one_smul] at h
  obtain ⟨η, hη, h⟩ := mem_relativeCoboundaries_succ_iff.1 h
  rw [mem_relativeCochains_iff_isVanishingOn] at hη
  obtain ⟨Z, hZ⟩ := hθ.exists_chain_transfer hp hb z
  have h1 := hZ _ (hη.singularCoboundary ℚ)
  rw [← hθ.singularCoboundary_transfer hp hb hη, linearCombination_singularCoboundary_eq,
    (isVanishingOn_transfer hp hη hL).linearCombination_eq_zero hz.1] at h1
  rw [hZ _ (IsVanishingOn.cochainCupAux_left _ 2 4 ω hαK),
    hZ _ (IsVanishingOn.cochainCupAux_right _ 2 4 ω hαK), ← sub_eq_zero,
    ← linearCombination_sub_cochain]
  exact (congrArg (fun φ => Finsupp.linearCombination ℤ φ Z) h.symm).trans h1.symm

variable [T2Space X] [T2Space E] (hO : IsOrientation O) {l : singularChain E 2}
  (hl : ∀ ω, singularCoboundary ℚ E ℚ 2 ω = 0 →
    Oriented.cupPairing (pullbackOrientation (proj hp) O) univ ω α =
      Finsupp.linearCombination ℤ ω l)

include hz hα hK hαK hL hO hl in
/-- The integral of the product with a translate of the dual cocycle. -/
theorem linearCombination_transfer_cup_deck (hω : singularCoboundary ℚ E ℚ 2 ω = 0) (k : ℤ) :
    Finsupp.linearCombination ℤ (transfer hp (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 ω
        (singularCochainMap ℚ ℚ 2 (deck hp k) α))) z =
      Finsupp.linearCombination ℤ ω (singularChainPush 2 (deck hp (-k)) l) := by
  have hω' := singularCoboundary_deck hp (-k) hω
  have h : singularCochainMap ℚ ℚ 2 (deck hp k) (singularCochainMap ℚ ℚ 2 (deck hp (-k)) ω) = ω :=
    funext fun σ => congrArg ω (by
      refine (CassonGordon.singularSimplexMap_deck_add hp (-k) k σ).symm.trans ?_
      rw [neg_add_cancel, CassonGordon.singularSimplexMap_deck_zero])
  rw [← linearCombination_singularCochainMap_eq (R := ℚ), ← hl _ hω',
    cupPairing_eq_transfer hp hO rfl hω' hα hK hαK hL hz]
  refine Eq.trans ?_ (congrArg (fun φ => Finsupp.linearCombination ℤ φ z) (transfer_deck hp k _))
  rw [singularCochainMap_cochainCupAux, h]

omit [T2Space X] [T2Space E] in
include hK hαK hL in
/-- The support of a translate. -/
theorem exists_isCompact_deck (k : ℤ) : ∃ K' : Set E, IsCompact K' ∧ p '' K' ⊆ L ∧
    IsVanishingOn (singularCochainMap ℚ ℚ 2 (deck hp k) α) K'ᶜ := by
  refine ⟨(fun e => k +ᵥ e) ⁻¹' K, ?_, ?_, hαK.singularCochainMap ℚ (deck hp k)⟩
  · have hk : (fun e => k +ᵥ e) ⁻¹' K = (fun e => (-k) +ᵥ e) '' K := by
      ext e
      exact ⟨fun h => ⟨_, h, neg_vadd_vadd k e⟩, fun ⟨e', h, he⟩ => by
        rw [← he, mem_preimage, vadd_neg_vadd]
        exact h⟩
    rw [hk]
    exact hK.image (hp.continuous_const_vadd (-k))
  · rintro _ ⟨e, he, rfl⟩
    exact hL ⟨_, he, hp.map_vadd k⟩

include hθ hz hα hK hαK hL hO hl in
/-- **The product with a sum of translates of the dual cocycle**, for a cocycle of bounded
height. -/
theorem IsTurnHeight.linearCombination_transfer_cup_translateSum
    (hω : singularCoboundary ℚ E ℚ 2 ω = 0) {K' : Set E} (hK' : Bornology.IsBounded (θ '' K'))
    (hωK : IsVanishingOn ω K'ᶜ) {a : ℤ →₀ ℚ}
    (ha : ∀ k, Finsupp.linearCombination ℤ ω (singularChainPush 2 (deck hp (-k)) l) = a k)
    (c : ℤ → ℚ) :
    Finsupp.linearCombination ℤ
        (transfer hp (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 (translateSum hp c α) ω)) z =
      Finsupp.linearCombination ℚ c a := by
  obtain ⟨Z, hZ⟩ := hθ.exists_chain_transfer hp hK' z
  rw [hZ _ (IsVanishingOn.cochainCupAux_right _ 2 4 _ hωK)]
  refine hθ.linearCombination_cup_translateSum hp (hK.image θ.continuous).isBounded hαK
    (fun k => ?_) c
  rw [← hZ _ (IsVanishingOn.cochainCupAux_right _ 2 4 _ hωK), ← ha,
    ← linearCombination_transfer_cup_deck hp hz hα hK hαK hL hO hl hω k]
  obtain ⟨K₁, hK₁, hL₁, hαK₁⟩ := exists_isCompact_deck hp hK hαK hL k
  exact hθ.linearCombination_transfer_comm hp hz (singularCoboundary_deck hp k hα) hK₁ hαK₁ hL₁ hω

include hθ hz hα hK hαK hL hO hl in
/-- **The cup pairing with a sum of translates of the dual cocycle**, for a cocycle with compact
support. -/
theorem IsTurnHeight.cupPairing_translateSum
    (hω : ω ∈ compactSupportCocycles (univ : Set E) 2) {a : ℤ →₀ ℚ}
    (ha : ∀ k, Finsupp.linearCombination ℤ ω (singularChainPush 2 (deck hp (-k)) l) = a k)
    (c : ℤ → ℚ) :
    Oriented.cupPairing (pullbackOrientation (proj hp) O) univ (translateSum hp c α) ω =
      Finsupp.linearCombination ℚ c a := by
  have hb : Bornology.IsBounded (θ '' K) := (hK.image θ.continuous).isBounded
  have hOE := hO.pullback (p := proj hp) hp.isCoveringMap.isLocalHomeomorph
  obtain ⟨⟨K', hK', -, hωK⟩, hω'⟩ := id hω
  obtain ⟨Z, hZ⟩ := exists_isOrientedFundamentalChain hOE hK'
  have hpair : ∀ ψ, singularCoboundary ℚ E ℚ 2 ψ = 0 →
      Oriented.cupPairing (pullbackOrientation (proj hp) O) univ ψ ω =
        Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 ψ ω) Z :=
    fun ψ hψ => Oriented.cupPairing_eq hOE isOpen_univ rfl (by rw [cocyclesOn_univ]; exact hψ) hω'
      hK' (subset_univ K') hωK ((mem_singularChainsIn_iff Z).2 fun _ _ _ => mem_univ _) hZ
  rw [hpair _ ?_]
  · refine hθ.linearCombination_cup_translateSum hp hb hαK (fun k => ?_) c
    obtain ⟨K₁, hK₁, hL₁, hαK₁⟩ := exists_isCompact_deck hp hK hαK hL k
    have hk := singularCoboundary_deck hp k hα
    rw [← hpair _ hk, Oriented.cupPairing_comm hOE rfl even_two ⟨⟨K₁, hK₁, subset_univ _, hαK₁⟩, hk⟩
      hω, cupPairing_eq_transfer hp hO rfl hω' hk hK₁ hαK₁ hL₁ hz, ← ha]
    exact linearCombination_transfer_cup_deck hp hz hα hK hαK hL hO hl hω' k
  · exact hθ.singularCoboundary_translateSum_eq_zero hp hb hαK hα c

end MixedLemmas.HalfSolvable
