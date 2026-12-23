/-
The Gram matrix of the translates of cocycles with compact support in an infinite cyclic covering.
-/
import Canon.Lemmas.TopologicalTheories.CG.Anchor.Span

/-!
# The Gram matrix of the translates

For rational cocycles with compact support on an oriented infinite cyclic covering the cup
pairings with the translates form a Laurent polynomial.  It is the twisted intersection number of
the push downs of the cocycles.

## Main definitions

* `FarTopology.CG.Anchor.deckPairing`, `FarTopology.CG.Anchor.deckGram`.

## Main results

* `FarTopology.CG.Anchor.twistedPairing_pushCochain`: the comparison.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set CassonGordon
  CyclicCovering
open scoped LaurentPolynomial
open Knot.IsTwistedIntersectionMatrix
open Knot.CassonGordon (coverMap pushTwisted_single IsCocycleCover)

noncomputable section

namespace FarTopology.CG.Anchor

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}

/-- The Laurent polynomial of the cup pairings of the translates of one cochain with another. -/
def deckPairing (hp : IsAddQuotientCoveringMap p ℤ) (O : singularChain E 4 → E → Prop)
    (φ ψ : singularCochain E ℚ 2) : ℂ[T;T⁻¹] :=
  ∑ᶠ j : ℤ, LaurentPolynomial.C
      (Oriented.cupPairing O univ (singularCochainMap ℚ ℚ 2 (deck hp j) φ) ψ : ℂ) *
    LaurentPolynomial.T (-j)

/-- The Gram matrix of the translates of a family of cochains. -/
def deckGram (hp : IsAddQuotientCoveringMap p ℤ) (O : singularChain E 4 → E → Prop) {ι : Type*}
    (φ : ι → singularCochain E ℚ 2) : Matrix ι ι ℂ[T;T⁻¹] :=
  Matrix.of fun i k => deckPairing hp O (φ i) (φ k)

end FarTopology.CG.Anchor

namespace FarTopology.CG.Anchor

variable {X E : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace E] [AddAction ℤ E]
  {m : ℕ} {a : singularCochain X (ZMod m × ℤ) 1} {p : E → ↥(univ : Set X)}
  (hp : IsAddQuotientCoveringMap p ℤ) {b : E → ZMod m × ℤ}
  {O : singularChain X 4 → X → Prop}

/-- **The twisted intersection numbers of push downs.** -/
theorem twistedPairing_pushCochain (hO : IsOrientation O)
    (hb : IsCocycleCover a (coverProj hp) b)
    (hbt : ∀ (j : ℤ) (e : E), b (j +ᵥ e) = (0, j) + b e) {K K' : Set E} (hK : IsCompact K)
    (hK' : IsCompact K') {φ ψ : singularCochain E ℚ 2} (hφK : IsVanishingOn φ Kᶜ)
    (hψK : IsVanishingOn ψ K'ᶜ) (hφ : singularCoboundary ℚ E ℚ 2 φ = 0)
    (hψ : singularCoboundary ℚ E ℚ 2 ψ = 0) {z : singularChain X 4}
    (hz : IsOrientedFundamentalChain O (coverProj hp '' K') z) :
    twistedPairing a z (pushCochain hp K b φ) (pushCochain hp K' b ψ) =
      deckPairing hp (pullbackOrientation (coverProj hp) O) φ ψ := by
  classical
  have : T2Space E := IsCoveringMap.t2Space (p := p) hp.isCoveringMap
  have hOE : IsOrientation (pullbackOrientation (coverProj hp) O) :=
    hO.pullback (isLocalHomeomorph_coverProj hp isOpen_univ)
  set w := liftChain hp K' z with hwdef
  have hw : IsOrientedFundamentalChain (pullbackOrientation (coverProj hp) O) K' w :=
    isOrientedFundamentalChain_liftChain hp hO isOpen_univ hK'
      ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _) hz
  let L : Set E := ⋃ τ ∈ w.support, range (toMap τ)
  have hL : IsCompact L :=
    w.support.isCompact_biUnion fun τ _ => isCompact_range (toMap τ).continuous
  obtain ⟨S, hS, hS'⟩ := exists_finset_liftSum_comp hp hK hL hφK
  have hdeck : ∀ j, singularCochainMap ℚ ℚ 2 (deck hp j) φ ∈ cocyclesOn (univ : Set E) 2 :=
    fun j => by
      rw [cocyclesOn_univ]
      exact (singularCocycleMap ℚ ℚ 2 (deck hp j) ⟨φ, hφ⟩).2
  have hval : ∀ j, Oriented.cupPairing (pullbackOrientation (coverProj hp) O) univ
      (singularCochainMap ℚ ℚ 2 (deck hp j) φ) ψ = Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 (singularCochainMap ℚ ℚ 2 (deck hp j) φ) ψ) w :=
    fun j => Oriented.cupPairing_eq hOE isOpen_univ rfl (hdeck j) hψ hK' (subset_univ _) hψK
      ((mem_singularChainsIn_iff w).2 fun _ _ _ => mem_univ _) hw
  have hmem : ∀ τ ∈ w.support, ∀ t, toMap ((TopCat.toSSet.obj (TopCat.of E)).map
      (frontFace 2 4).op τ) t ∈ L := fun τ hτ t => by
    rw [toMap_map_op_apply]
    exact mem_iUnion₂.2 ⟨τ, hτ, mem_range_self _⟩
  have hzero : ∀ j ∉ S, Oriented.cupPairing (pullbackOrientation (coverProj hp) O) univ
      (singularCochainMap ℚ ℚ 2 (deck hp j) φ) ψ = 0 := fun j hj => by
    rw [hval, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    have h0 : singularCochainMap ℚ ℚ 2 (deck hp j) φ _ = 0 := hS j hj _ (hmem τ hτ)
    rw [cochainCupAux_apply, h0, map_zero, LinearMap.zero_apply, smul_zero]
  -- the value at the image of a simplex
  have hpoint : ∀ ρ : (TopCat.toSSet.obj (TopCat.of E)) _⦋2⦌, (∀ t, toMap ρ t ∈ L) →
      Finsupp.linearCombination ℂ[T;T⁻¹] (pushCochain hp K b φ)
        (coverMap (coverProj hp) b 2 (Finsupp.single ρ 1)) =
      ∑ j ∈ S, LaurentPolynomial.C (singularCochainMap ℚ ℚ 2 (deck hp j) φ ρ : ℂ) *
        LaurentPolynomial.T (-j) := fun ρ hρ => by
    rw [linearCombination_pushCochain_single hp (θ := fun j => (0, j)) hbt hφK hS hρ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LaurentPolynomial.smul_eq_C_mul]
    refine congrArg₂ (· * ·) rfl ?_
    simp [monomial]
  rw [deckPairing, finsum_eq_sum_of_support_subset _ (s := S) fun j hj => by_contra fun h =>
      hj (by rw [hzero j h, Rat.cast_zero, map_zero, zero_mul]),
    ← linearCombination_twistedCap, twistedCap_pushCochain hp hb hK' hψK z, ← hwdef,
    Finsupp.linearCombination_apply ℤ, Finsupp.sum, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun τ hτ => ?_) (Eq.trans Finset.sum_comm
    (Finset.sum_congr rfl fun j _ => ?_)) (b := ∑ τ ∈ w.support, ∑ j ∈ S,
      LaurentPolynomial.C ((w τ • (singularCochainMap ℚ ℚ 2 (deck hp j) φ
        ((TopCat.toSSet.obj (TopCat.of E)).map (frontFace 2 4).op τ) *
        ψ ((TopCat.toSSet.obj (TopCat.of E)).map (backFace 2 4).op τ)) : ℚ) : ℂ) *
      LaurentPolynomial.T (-j))
  · rw [map_zsmul, LinearMap.map_smul_of_tower, hpoint _ (hmem τ hτ),
      LaurentPolynomial.smul_eq_C_mul, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast, map_mul,
      map_intCast]
    ring
  · rw [hval, Finsupp.linearCombination_apply, Finsupp.sum, Rat.cast_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [cochainCupAux_apply, LinearMap.mul_apply']

end FarTopology.CG.Anchor
