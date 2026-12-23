/-
Cap products of relative cocycles with relative cycles.
-/
import Canon.Lemmas.AlgebraicTopology.CapClass
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.SingularCohomology.Reindex

/-!
# The cap product of a relative cocycle with a relative cycle

Let `S` be a subset of a space `X`.  The cap product of a cochain vanishing on the simplices in
`S` with a chain carried by `S` is zero.  So the cap product of a relative cocycle of `(X, S)`
with a chain whose boundary is carried by `S` is a cycle of `X`, and chains which differ by a
boundary and a chain carried by `S` give homologous cap products and the same values of relative
cocycles.

## Main results

* `AlgebraicTopology.capChain_eq_zero_of_mem_relativeCochains`
* `AlgebraicTopology.singularChainBoundary_capChain_of_mem_relativeCocycles`
* `AlgebraicTopology.linearCombination_eq_of_mem_relativeCocycles`
* `AlgebraicTopology.linearCombination_eq_zero_of_mem_relativeCoboundaries`
* `AlgebraicTopology.cycleClass_capChain_eq_of_sub_sub_mem`
-/

open CategoryTheory Simplicial Opposite

universe u v

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {S : Set X}

/-- The cap product of a relative cochain with a chain carried by the subset is zero. -/
theorem capChain_eq_zero_of_mem_relativeCochains {p q n : ℕ} {α : singularCochain X ℤ q}
    (hα : α ∈ relativeCochains ℤ X ℤ S q) {c : singularChain X n}
    (hc : c ∈ singularChainsIn X S n) : capChain p q n α c = 0 := by
  rw [mem_singularChainsIn_iff] at hc
  rw [capChain, Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  dsimp only
  rw [mem_relativeCochains_iff_forall.1 hα _ fun t => ?_, Finsupp.single_zero, smul_zero]
  rw [SingularSimplex.map_eq_reindex, SingularSimplex.reindex, SingularSimplex.toMap_ofMap]
  exact hc σ hσ _

/-- **The cap product of a relative cocycle with a relative cycle is a cycle.** -/
theorem singularChainBoundary_capChain_of_mem_relativeCocycles (p q n : ℕ) (hn : n = p + q)
    {α : singularCochain X ℤ q} (hα : α ∈ relativeCocycles ℤ X ℤ S q) {μ : singularChain X n}
    (hμ : singularChainBoundary X n μ ∈ singularChainsIn X S (n - 1)) :
    singularChainBoundary X p (capChain p q n α μ) = 0 := by
  cases p with
  | zero => rfl
  | succ p =>
    rw [singularChainBoundary_capChain p q n (by omega) α μ,
      capChain_eq_zero_of_mem_relativeCochains hα.1 hμ,
      (mem_relativeCocycles_iff.1 hα).2, capChain_zero_left, smul_zero, add_zero]

/-- A relative cocycle takes the same value on chains which differ by a boundary and a chain
carried by the subset. -/
theorem linearCombination_eq_of_mem_relativeCocycles {A : Type v} [AddCommGroup A] {n : ℕ}
    {χ : singularCochain X A n} (hχ : χ ∈ relativeCocycles ℤ X A S n)
    {μ μ' v : singularChain X n} (hv : v ∈ singularChainsIn X S n)
    {w : singularChain X (n + 1)} (h : singularChainBoundary X (n + 1) w = μ - μ' - v) :
    Finsupp.linearCombination ℤ χ μ = Finsupp.linearCombination ℤ χ μ' := by
  have h1 := linearCombination_singularCoboundary_eq (R := ℤ) n χ w
  rw [(mem_relativeCocycles_iff.1 hχ).2, h, map_sub, map_sub,
    linearCombination_eq_zero_of_mem_relativeCochains hχ.1 hv, sub_zero] at h1
  exact sub_eq_zero.1 (h1.symm.trans (LinearMap.congr_fun (Finsupp.linearCombination_zero _ A ℤ) w))

/-- A relative coboundary vanishes on every chain with boundary carried by the subset. -/
theorem linearCombination_eq_zero_of_mem_relativeCoboundaries {A : Type v} [AddCommGroup A]
    {n : ℕ} {χ : singularCochain X A n} (hχ : χ ∈ relativeCoboundaries ℤ X A S n)
    {μ : singularChain X n}
    (hμ : singularChainBoundary X n μ ∈ singularChainsIn X S (n - 1)) :
    Finsupp.linearCombination ℤ χ μ = 0 := by
  obtain ⟨η, hη, rfl⟩ := mem_relativeCoboundaries_iff.1 hχ
  rw [linearCombination_singularCoboundaryTo]
  exact linearCombination_eq_zero_of_mem_relativeCochains hη hμ

/-- **The cap products of a relative cocycle with chains which differ by a boundary and a chain
carried by the subset are homologous.** -/
theorem cycleClass_capChain_eq_of_sub_sub_mem {p q : ℕ} {α : singularCochain X ℤ q}
    (hα : α ∈ relativeCocycles ℤ X ℤ S q) {μ μ' : singularChain X (p + q)}
    (hμ : singularChainBoundary X (p + q) μ ∈ singularChainsIn X S (p + q - 1))
    (hμ' : singularChainBoundary X (p + q) μ' ∈ singularChainsIn X S (p + q - 1))
    {v : singularChain X (p + q)} (hv : v ∈ singularChainsIn X S (p + q))
    {w : singularChain X (p + q + 1)}
    (h : singularChainBoundary X (p + q + 1) w = μ - μ' - v) :
    cycleClass ℤ (singularChainComplexB ℤ X) p
        ((singularChainLinearEquivFinsupp ℤ X p).symm (capChain p q (p + q) α μ)) =
      cycleClass ℤ (singularChainComplexB ℤ X) p
        ((singularChainLinearEquivFinsupp ℤ X p).symm (capChain p q (p + q) α μ')) := by
  rw [cycleClass_symm_eq_iff _ _
    (singularChainBoundary_capChain_of_mem_relativeCocycles p q _ rfl hα hμ)
    (singularChainBoundary_capChain_of_mem_relativeCocycles p q _ rfl hα hμ')]
  refine ⟨capChain (p + 1) q (p + q + 1) α w, ?_⟩
  rw [← capChain_singularChainBoundary p q (p + q + 1) rfl α (mem_relativeCocycles_iff.1 hα).2 w,
    h, map_sub, map_sub]
  exact (congrArg _ (capChain_eq_zero_of_mem_relativeCochains hα.1 hv)).trans (sub_zero _)

end AlgebraicTopology
