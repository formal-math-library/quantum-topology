/-
Middle homology classes of an oriented manifold have intersection numbers.
-/
import Canon.Lemmas.MixedLemmas.Duality.All
import Canon.Lemmas.MixedLemmas.HalfSolvable.CycleDual

/-!
# Every two middle classes have an intersection number

On an oriented topological manifold of dimension `2k`, compact or not and with or without boundary,
integral duality turns every class of degree `k` into a cocycle with compact support in the
interior, so every two classes of degree `k` have an intersection number.

## Main results

* `MixedLemmas.exists_isIntersectionNumber`
-/

open AlgebraicTopology CategoryTheory Set TopManifold

noncomputable section

namespace MixedLemmas

variable {X : Type} [TopologicalSpace X] {k : ℕ}

/-- The cap product of a cocycle with support in `K` and a fundamental chain of `K` has a class. -/
theorem isCapClass_of_sub_mem_boundariesIn {p q : ℕ} {K : Set X} {α : singularCochain X ℤ q}
    (hα : α ∈ relativeCocycles ℤ X ℤ Kᶜ q) {μ : singularChain X (p + q)}
    (hμ : singularChainBoundary X (p + q) μ ∈ singularChainsIn X Kᶜ (p + q - 1))
    {c : singularChain X p} (hc : singularChainBoundary X p c = 0)
    (h : capChain p q (p + q) α μ - c ∈ Duality.boundariesIn univ p) :
    Manifold.IsHomologyIntersectionForm.IsCapClass μ α (chainClass c) := by
  have hcap := singularChainBoundary_capChain_of_mem_relativeCocycles p q _ rfl hα hμ
  obtain ⟨z, hz, hz'⟩ := exists_cycles_iCycles_eq_symm (capChain p q (p + q) α μ) hcap
  obtain ⟨a, -, ha⟩ := h
  refine ⟨z, hz'.trans ((cycleClass_symm_eq_iff _ _ hcap hc).2 ⟨a, ha⟩), fun φ => ?_⟩
  rw [hz, singularChainEval_symm_apply, linearCombination_capChain_eq_cochainCupAux,
    cochainCup_eq_cochainCupAux]

/-- **Every two middle classes have an intersection number.** -/
theorem exists_isIntersectionNumber (hX : IsTopologicalManifold (k + k) X) (hk : 0 < k)
    (o : Orientation (k + k) X) (x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) : ∃ m, IsIntersectionNumber o x y m := by
  have := hX.2.1
  have hk' : k + k ≠ 0 := by omega
  have : NeZero (k + k) := ⟨hk'⟩
  obtain ⟨O, hO, hOo⟩ := exists_isOrientation_manifoldInterior hX hk o
  obtain ⟨x', rfl⟩ := (bijective_homologyMap_manifoldInterior hX k).2 x
  obtain ⟨y', rfl⟩ := (bijective_homologyMap_manifoldInterior hX k).2 y
  obtain ⟨c, hc, rfl⟩ := exists_chainClass_eq x'
  obtain ⟨α, K, hK, -, hα, μ, -, hμ, hcap⟩ :=
    (Duality.hasDuality_of_isOpen hO hk' isOpen_univ).exists_isDual rfl c
      ((mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _) hc
  exact ⟨singularCocycleEval ℤ k ⟨α, hα.2⟩ y', chainClass c, y', K, μ, ⟨α, hα⟩, rfl, rfl, hK, hμ.1,
    fun p hp => ((hOo μ p).1 (hμ.2 p hp)).2, isCapClass_of_sub_mem_boundariesIn hα hμ.1 hc hcap,
    rfl⟩

end MixedLemmas
