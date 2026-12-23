/-
Cocycles with compact support that are dual to homology classes of an oriented manifold.
-/
import Canon.Lemmas.Duality.Oriented.EndPages
import Canon.Lemmas.Knot.HalfSolvable.RationalCochains
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Lemmas.RelativeCohomology.TriadCup

/-!
# Dual cocycles

Let `M` be an oriented manifold of dimension `2k`, compact or not, and `α` an integral `k`-cocycle
with compact support.  The cap products of `α` with the fundamental chains of compact sets off
which `α` vanishes have one class `x`.  The cocycle `α` is dual to `x`: the value of a rational
cocycle `w` on `x` is the cup pairing of `w` and `α`.  By Poincaré duality the values of `α` on
homology classes depend on `x` alone.

## Main results

* `MixedLemmas.singularCocycleEval_eq_cupPairing_of_isCapClass`
* `MixedLemmas.singularCocycleEval_eq_of_isCapClass`
-/

open AlgebraicTopology CategoryTheory Set

noncomputable section

namespace MixedLemmas

variable {M : Type} [TopologicalSpace M] {k : ℕ} {K : Set M} {α : singularCochain M ℤ k}

/-- An integral cocycle relative to the complement of a compact set is a rational cocycle with
compact support. -/
theorem ratCochain_mem_compactSupportCocycles (hK : IsCompact K)
    (hα : α ∈ relativeCocycles ℤ M ℤ Kᶜ k) :
    ratCochain α ∈ compactSupportCocycles (univ : Set M) k := by
  refine mem_compactSupportCocycles.2
    ⟨⟨K, hK, subset_univ _, (mem_relativeCochains_iff_isVanishingOn.1 hα.1).ratCochain⟩, ?_⟩
  rw [← ratCochain_singularCoboundary, show singularCoboundary ℤ M ℤ k α = 0 from hα.2]
  exact funext fun σ => Int.cast_zero

/-- The value of an integral cocycle on a class, read in the rational numbers. -/
theorem singularCocycleEval_homologyπ_cast (hα : α ∈ singularCocyclesB ℤ M ℤ k)
    (c : (singularChainComplexB ℤ M).cycles k) :
    (singularCocycleEval ℤ k ⟨α, hα⟩ (((singularChainComplexB ℤ M).homologyπ k).hom c) : ℚ) =
      singularChainEval ℤ k (ratCochain α) (((singularChainComplexB ℤ M).iCycles k).hom c) := by
  have h : ∀ {A : Type} [AddCommGroup A] (φ : singularCochain M A k) (z),
      singularChainEval ℤ k φ z =
        Finsupp.linearCombination ℤ φ (singularChainLinearEquivFinsupp ℤ M k z) := fun φ z => by
    rw [← singularChainEval_symm_apply, LinearEquiv.symm_apply_apply]
  rw [h, linearCombination_ratCochain, ← h]
  exact congrArg Int.cast (singularCocycleEval_homologyπ ℤ ⟨α, hα⟩ c)

variable [T2Space M] {O : singularChain M (k + k) → M → Prop} (hO : IsOrientation O)
  {μ : singularChain M (k + k)}

include hO

/-- **A cocycle with compact support is dual to its cap class**: the values of rational cocycles
on the class are their cup pairings with the cocycle. -/
theorem singularCocycleEval_eq_cupPairing_of_isCapClass (hK : IsCompact K)
    (hα : α ∈ relativeCocycles ℤ M ℤ Kᶜ k) (hμ : IsOrientedFundamentalChain O K μ) {x}
    (hx : Manifold.IsHomologyIntersectionForm.IsCapClass μ α x) (w : singularCocyclesB ℤ M ℚ k) :
    singularCocycleEval ℤ k w x = Oriented.cupPairing O univ w.1 (ratCochain α) := by
  obtain ⟨c, rfl, hc⟩ := hx
  have hw : w.1 ∈ cocyclesOn (univ : Set M) k := mem_cocyclesOn.2 (by
    rw [show singularCoboundary ℚ M ℚ k w.1 = 0 from w.2]
    exact isVanishingOn_zero _ _)
  rw [Oriented.cupPairing_eq hO isOpen_univ rfl hw
    (mem_compactSupportCocycles.1 (ratCochain_mem_compactSupportCocycles hK hα)).2 hK
    (subset_univ _) (mem_relativeCochains_iff_isVanishingOn.1 hα.1).ratCochain
    (z := μ) ((mem_singularChainsIn_iff μ).2 fun _ _ _ => trivial) hμ]
  refine (singularCocycleEval_homologyπ ℤ w c).trans
    ((singularChainEval_eq_linearCombination_cochainCup α μ _ hc w.1).trans ?_)
  refine congrArg (fun f => Finsupp.linearCombination ℤ f μ) (funext fun σ => ?_)
  rw [cochainCup_eq_cochainCupAux, cochainCupAux_apply, cochainCupAux_apply]
  simp [ratCochain, mul_comm]

/-- **The values of a dual cocycle depend on the class alone.** -/
theorem singularCocycleEval_eq_of_isCapClass (hk : 0 < k) (hK : IsCompact K)
    (hα : α ∈ relativeCocycles ℤ M ℤ Kᶜ k) (hμ : IsOrientedFundamentalChain O K μ)
    {K' : Set M} {α' : singularCochain M ℤ k} {μ' : singularChain M (k + k)}
    (hK' : IsCompact K') (hα' : α' ∈ relativeCocycles ℤ M ℤ K'ᶜ k)
    (hμ' : IsOrientedFundamentalChain O K' μ') {x}
    (hx : Manifold.IsHomologyIntersectionForm.IsCapClass μ α x)
    (hx' : Manifold.IsHomologyIntersectionForm.IsCapClass μ' α' x) (y) :
    singularCocycleEval ℤ k ⟨α, hα.2⟩ y = singularCocycleEval ℤ k ⟨α', hα'.2⟩ y := by
  have h : ratCochain α - ratCochain α' ∈ compactSupportCoboundaries (univ : Set M) k := by
    refine Oriented.mem_compactSupportCoboundaries_of_forall_cupPairing hO (by omega) isOpen_univ
      rfl (Submodule.sub_mem _ (ratCochain_mem_compactSupportCocycles hK hα)
        (ratCochain_mem_compactSupportCocycles hK' hα')) fun ψ hψ => ?_
    have hψ0 : singularCoboundary ℤ M ℚ k ψ = 0 := by
      exact isVanishingOn_univ_iff.1 (mem_cocyclesOn.1 hψ)
    rw [sub_eq_add_neg, ← neg_one_smul ℚ (ratCochain α'), Oriented.cupPairing_add_right hO
      isOpen_univ rfl hψ (ratCochain_mem_compactSupportCocycles hK hα)
      (Submodule.smul_mem _ _ (ratCochain_mem_compactSupportCocycles hK' hα')),
      Oriented.cupPairing_smul_right hO isOpen_univ rfl _ hψ
        (ratCochain_mem_compactSupportCocycles hK' hα'),
      ← singularCocycleEval_eq_cupPairing_of_isCapClass hO hK hα hμ hx ⟨ψ, hψ0⟩,
      ← singularCocycleEval_eq_cupPairing_of_isCapClass hO hK' hα' hμ' hx' ⟨ψ, hψ0⟩]
    ring
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨η, -, hη⟩ := mem_compactSupportCoboundaries_succ.1 h
  obtain ⟨c, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
    (singularChainComplexB ℤ M) (j + 1) y
  refine Int.cast_injective (α := ℚ) (sub_eq_zero.1 ?_)
  rw [singularCocycleEval_homologyπ_cast hα.2, singularCocycleEval_homologyπ_cast hα'.2,
    ← LinearMap.sub_apply, ← map_sub, ← hη]
  exact singularChainEval_singularCoboundary_iCycles ℤ η c

end MixedLemmas
