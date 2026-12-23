/-
Integral duality on the convex open subsets of the charts of an oriented manifold.
-/
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.Duality.Oriented.ConvexChartTop
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Transfer.Local
import Canon.Lemmas.MixedLemmas.Duality.CapDual
import Canon.Lemmas.MixedLemmas.Duality.RelativeCycles

/-!
# Integral duality on a convex chart

Let `W` be an open subset of an oriented manifold of dimension `n` that a function maps by an open
embedding onto a convex set of `ℝⁿ`.  The integral cohomology with compact support of `W` vanishes
off the degree `n`, where it is `ℤ` by the value on the fundamental chains, and the homology of `W`
is that of a point, so integral duality holds on `W`.

## Main results

* `MixedLemmas.Duality.hasDuality_of_isOpenEmbedding`: integral duality on a convex chart.
-/

open AlgebraicTopology CategoryTheory Opposite Set Simplicial
open StableMappingClass.Moduli (coefficientSum coefficientSum_succBoundary
  exists_succBoundary_eq_of_contractibleSpace exists_succBoundary_eq_of_isPathConnected)

noncomputable section

namespace MixedLemmas.Duality

variable {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ} {O : singularChain M n → M → Prop}
  {f : M → EuclideanSpace ℝ (Fin n)} {W : Set M}

/-- **Cocycles with compact support in a convex chart** are coboundaries with compact support, in
the dimension of the manifold when they vanish on a fundamental chain. -/
theorem isCompactCoboundary_of_isOpenEmbedding (hO : IsOrientation O) (hn : n ≠ 0) (hW : IsOpen W)
    (hf : Topology.IsOpenEmbedding (W.domRestrict f)) (hWc : Convex ℝ (f '' W)) {K : Set M}
    (hK : IsCompact K) (hKW : K ⊆ W) {q : ℕ} {α : singularCochain M ℤ q}
    (hα : α ∈ relativeCocycles ℤ M ℤ Kᶜ q)
    (hα0 : q = n → ∀ K', IsCompact K' → K ⊆ K' → IsPreconnected K' →
      ∀ z ∈ relativeCycles M K'ᶜ q, Finsupp.linearCombination ℤ α z = 0) :
    IsCompactCoboundary W α := by
  obtain ⟨K', hK', hKK', hK'W, hK'c, hK'p⟩ :=
    exists_isCompact_convex_image_superset_of_isOpenEmbedding hf hWc hK hKW
  have hα' := relativeCocycles_compl_mono hKK' hα
  refine ⟨K', hK', hK'W, ?_⟩
  have h0 : ∀ z ∈ relativeCycles M K'ᶜ q, Finsupp.linearCombination ℤ α z = 0 := fun z hz => by
    by_cases hq : q = n
    · exact hα0 hq K' hK' hKK' hK'p z hz
    obtain ⟨w, u, hu, hw⟩ := homologousRel_compl_zero_of_isOpenEmbedding hW hf hK' hK'W hK'c hq z hz
    have := linearCombination_eq_of_mem_relativeCocycles hα' (μ := 0) (μ' := z) hu hw
    rw [← this, map_zero]
  cases q with
  | zero => exact mem_relativeCoboundaries_zero_iff.2 (eq_zero_of_forall_relativeCycles h0)
  | succ m =>
    by_cases hm : m = n
    · subst hm
      rcases K'.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · have : α = 0 := funext fun σ => mem_relativeCochains_iff_forall.1 hα'.1 σ fun _ => by simp
        rw [this]
        exact Submodule.zero_mem _
      obtain ⟨μ, hμ⟩ := exists_isOrientedFundamentalChain hO hK'
      refine mem_relativeCoboundaries_of_forall h0 (μ := μ) (fun k hk => ?_) fun z hz =>
        hμ.exists_homologousRel_zsmul hO hn hK' hK'p z hz
      rw [hO.eq_zero_of_homologousRel_zsmul hn (hμ.2 x hx)
        (hk.mono (compl_subset_compl.2 (singleton_subset_iff.2 hx))), zero_smul]
    · refine mem_relativeCoboundaries_of_forall h0 (μ := 0) (fun k _ => smul_zero k) fun z hz =>
        ⟨0, ?_⟩
      rw [smul_zero]
      exact homologousRel_compl_zero_of_isOpenEmbedding hW hf hK' hK'W hK'c hm z hz

/-- A fundamental chain of a compact set is one of every compact preconnected set that contains it,
up to homology, so a cocycle that vanishes on it vanishes on the relative cycles. -/
theorem linearCombination_eq_zero_of_isOrientedFundamentalChain (hO : IsOrientation O) (hn : n ≠ 0)
    {K : Set M} (hK : IsCompact K) {α : singularCochain M ℤ n}
    (hα : α ∈ relativeCocycles ℤ M ℤ Kᶜ n) {μ : singularChain M n}
    (hμ : IsOrientedFundamentalChain O K μ) (h0 : Finsupp.linearCombination ℤ α μ = 0)
    {K' : Set M} (hK' : IsCompact K') (hKK' : K ⊆ K') (hK'p : IsPreconnected K')
    {z : singularChain M n} (hz : z ∈ relativeCycles M K'ᶜ n) :
    Finsupp.linearCombination ℤ α z = 0 := by
  obtain ⟨μ', hμ'⟩ := exists_isOrientedFundamentalChain hO hK'
  obtain ⟨w, u, hu, hw⟩ := hμ.homologousRel hO hK (hμ'.mono hKK')
  have h1 := linearCombination_eq_of_mem_relativeCocycles hα hu hw
  obtain ⟨k, w', u', hu', hw'⟩ := hμ'.exists_homologousRel_zsmul hO hn hK' hK'p z hz
  have h2 := linearCombination_eq_of_mem_relativeCocycles hα
    (singularChainsIn_mono (compl_subset_compl.2 hKK') n hu') hw'
  rw [← h2, map_zsmul, h1, h0, smul_zero]

/-- In a nonempty convex chart some integral cocycle with compact support has the value one on a
fundamental chain. -/
theorem exists_linearCombination_eq_one (hO : IsOrientation O) (hn : n ≠ 0) (hW : IsOpen W)
    (hf : Topology.IsOpenEmbedding (W.domRestrict f)) (hWc : Convex ℝ (f '' W))
    (hne : W.Nonempty) :
    ∃ K, IsCompact K ∧ K ⊆ W ∧ ∃ α ∈ relativeCocycles ℤ M ℤ Kᶜ n, ∃ μ ∈ singularChainsIn M W n,
      IsOrientedFundamentalChain O K μ ∧ Finsupp.linearCombination ℤ α μ = 1 := by
  obtain ⟨φ, hφ, K, μ, hK, hKW, hφK, -, hμ, h1⟩ :=
    Oriented.exists_compactSupportCocycle_linearCombination_eq_one hO hn hW hne
  obtain ⟨K', hK', hKK', hK'W, -, hK'p⟩ :=
    exists_isCompact_convex_image_superset_of_isOpenEmbedding hf hWc hK hKW
  obtain ⟨μ', hμ'W, hμ'⟩ := exists_isOrientedFundamentalChain_mem hO hK' hW hK'W
  have hδ : singularCoboundary ℚ M ℚ n φ = 0 := (mem_compactSupportCocycles.1 hφ).2
  have hφK' := hφK.mono (compl_subset_compl.2 hKK')
  have h1' : Finsupp.linearCombination ℤ φ μ' = 1 := by
    rw [← (hμ.homologousRel hO hK (hμ'.mono hKK')).linearCombination_eq hφK hδ, h1]
  -- the values of the rational cocycle on the relative cycles are integers
  have hex : ∀ z : relativeCycles M K'ᶜ n, ∃ k : ℤ,
      Finsupp.linearCombination ℤ φ (z : singularChain M n) = k := fun z => by
    obtain ⟨k, hk⟩ := hμ'.exists_homologousRel_zsmul hO hn hK' hK'p z z.2
    exact ⟨k, by rw [hk.linearCombination_eq hφK' hδ, map_zsmul, h1', zsmul_one]⟩
  choose l hl using hex
  obtain ⟨α, hα, hαl⟩ := exists_mem_relativeCocycles_eq_int
    (AddMonoidHom.mk' l fun a b => Int.cast_injective (α := ℚ) (by
      rw [Int.cast_add, ← hl, ← hl, ← hl, Submodule.coe_add, map_add])).toIntLinearMap
    (fun z hz => Int.cast_injective (α := ℚ) ((hl z).symm.trans
      ((hφK'.linearCombination_eq_zero hz).trans Int.cast_zero.symm)))
    (fun w z hz => Int.cast_injective (α := ℚ) ((hl z).symm.trans (by
      rw [hz, ← linearCombination_singularCoboundary_eq (R := ℚ), hδ, Int.cast_zero]
      simp)))
  refine ⟨K', hK', hK'W, α, hα, μ', hμ'W, hμ', ?_⟩
  refine (hαl ⟨μ', hμ'.1⟩).trans (Int.cast_injective (α := ℚ) ?_)
  exact (hl ⟨μ', hμ'.1⟩).symm.trans (h1'.trans Int.cast_one.symm)

omit [T2Space M] in
/-- The cap product of a cocycle with a chain of the same degree has the value of the cocycle as its
coefficient sum. -/
theorem coefficientSum_capChain {q : ℕ} (α : singularCochain M ℤ q) (μ : singularChain M q) :
    coefficientSum M 0 (capChain 0 q q α μ) = Finsupp.linearCombination ℤ α μ := by
  refine (linearCombination_capChain 0 q q α (fun _ => (1 : ℤ)) μ).trans ?_
  congr 2
  funext s
  rw [map_backFace_self _ q q rfl s, smul_eq_mul, mul_one]
  rfl

/-- **Integral duality on a convex chart.** -/
theorem hasDuality_of_isOpenEmbedding (hO : IsOrientation O) (hn : n ≠ 0) (hW : IsOpen W)
    (hf : Topology.IsOpenEmbedding (W.domRestrict f)) (hWc : Convex ℝ (f '' W)) :
    HasDuality O W where
  exists_isDual {p q} hpq z hz hdz := by
    rcases W.eq_empty_or_nonempty with rfl | hne
    · have hz0 : z = 0 := eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_empty ∅) hz hz
      exact ⟨0, ∅, isCompact_empty, subset_rfl, Submodule.zero_mem _, 0, Submodule.zero_mem _,
        ⟨by simp, by simp⟩, 0, Submodule.zero_mem _, by simp [hz0]⟩
    have := contractibleSpace_of_isOpenEmbedding_domRestrict hf hWc hne
    cases p with
    | zero =>
      obtain rfl : q = n := by omega
      obtain ⟨K, hK, hKW, α, hα, μ, hμW, hμ, h1⟩ :=
        exists_linearCombination_eq_one hO hn hW hf hWc hne
      refine ⟨coefficientSum M 0 z • α, K, hK, hKW, Submodule.smul_mem _ _ hα, μ, hμW, hμ, ?_⟩
      refine exists_succBoundary_eq_of_isPathConnected
        (isPathConnected_iff_pathConnectedSpace.2 inferInstance)
        (Submodule.sub_mem _ (capChain_mem _ hμW) hz) ?_
      rw [map_sub, coefficientSum_capChain, linearCombination_smul_cochain, h1, smul_eq_mul,
        mul_one, sub_self]
    | succ p =>
      obtain ⟨w, hw, hwz⟩ := exists_succBoundary_eq_of_contractibleSpace hz hdz
      refine ⟨0, ∅, isCompact_empty, empty_subset _, Submodule.zero_mem _, 0, Submodule.zero_mem _,
        ⟨by simp, by simp⟩, -w, Submodule.neg_mem _ hw, ?_⟩
      rw [map_neg, map_zero, zero_sub]
      exact congrArg Neg.neg hwz
  isCompactCoboundary {p q} hpq α := by
    rintro ⟨K, hK, hKW, hα, μ, hμW, hμ, v, hvW, hv⟩
    refine isCompactCoboundary_of_isOpenEmbedding hO hn hW hf hWc hK hKW hα
      fun hq K' hK' hKK' hK'p z hz => ?_
    subst hq
    obtain rfl : p = 0 := by omega
    refine linearCombination_eq_zero_of_isOrientedFundamentalChain hO hn hK hα hμ ?_ hK' hKK' hK'p
      hz
    rw [← coefficientSum_capChain, ← sub_zero (capChain 0 q q α μ), ← hv]
    exact coefficientSum_succBoundary v
  isCompactCoboundary_of_lt {q} hq K α hK hKW hα :=
    isCompactCoboundary_of_isOpenEmbedding hO hn hW hf hWc hK hKW hα fun h => absurd h hq.ne'

/-- **Integral duality on a convex piece of a chart.** -/
theorem hasDuality_of_convex_chart (hO : IsOrientation O) (hn : n ≠ 0) (hW : IsOpen W)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hWe : W ⊆ e.source)
    (hWc : Convex ℝ (e '' W)) : HasDuality O W :=
  hasDuality_of_isOpenEmbedding hO hn hW (e.isOpenEmbedding_domRestrict hW hWe) hWc

end MixedLemmas.Duality
