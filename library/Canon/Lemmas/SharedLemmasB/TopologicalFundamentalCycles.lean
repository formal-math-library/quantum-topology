/-
Fundamental cycles of a smooth orientation and of an orientation in local homology.
-/
import Canon.Lemmas.Checks.FundamentalOrientation
import Canon.TopManifold.OrientationFundamentalCycle

/-!
# Fundamental cycles of smooth and of topological orientations

The library has fundamental cycles twice: `Manifold.IsFundamentalCycle` for an orientation of the
tangent spaces, as finite combinations of simplices, and `TopManifold.OrientationFundamentalCycle`
for generators of the local homology groups, as elements of the singular chain complex.  On a closed
oriented smooth manifold they are the same chains.

## Main results

* `isFundamentalCycle_iff`: the two kinds of fundamental cycles agree.
* `existsUnique_isFundamentalCycle_iff`: they do so for exactly one family of generators.
-/

open AlgebraicTopology BordismB CategoryTheory Export.Manifold Manifold Set TopManifold
open Checks.FundamentalOrientation

namespace SharedLemmasB.TopologicalFundamentalCycles

/-- A finite combination of simplices as an element of the singular chain complex. -/
noncomputable def toChain (X : Type) [TopologicalSpace X] (n : ℕ) :
    singularChain X n →ₗ[ℤ] (singularChainComplexB ℤ (univ : Set X)).X n :=
  ((singularChainMap ℤ (toUniv X)).f n).hom ∘ₗ
    (singularChainLinearEquivFinsupp ℤ X n).symm.toLinearMap

/-- Every element of the singular chain complex is exactly one combination of simplices. -/
theorem bijective_toChain (X : Type) [TopologicalSpace X] (n : ℕ) :
    Function.Bijective (toChain X n) := by
  let r : C((univ : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  have h₁ : singularChainMap ℤ (toUniv X) ≫ singularChainMap ℤ r = 𝟙 _ :=
    (singularChainMap_comp ℤ _ _).symm.trans (singularChainMap_id ℤ)
  have h₂ : singularChainMap ℤ r ≫ singularChainMap ℤ (toUniv X) = 𝟙 _ :=
    (singularChainMap_comp ℤ _ _).symm.trans (singularChainMap_id ℤ)
  exact (Function.bijective_iff_has_inverse.2 ⟨((singularChainMap ℤ r).f n).hom,
    fun c => congrArg (fun g => (g.f n).hom c) h₁,
    fun c => congrArg (fun g => (g.f n).hom c) h₂⟩).comp
      (singularChainLinearEquivFinsupp ℤ X n).symm.bijective

/-- A combination of simplices which is a cycle modulo the empty set has no boundary. -/
theorem boundary_eq_zero {X : Type} [TopologicalSpace X] {n : ℕ} {z : singularChain X n}
    (hz : IsCycleModulo ℤ univ ∅ (empty_subset _) n (toChain X n z)) :
    singularChainBoundary X n z = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    have h : ((relativeChainComplex ℤ univ (∅ : Set X) (subset_univ _)).d (n + 1) n).hom
        (toRelativeChain ∅ (n + 1) z) = 0 := (isCycle_succ_iff _ _ _).1 hz
    rw [← toRelativeChain_singularChainBoundary, toRelativeChain_eq_zero_iff,
      mem_singularChainsIn_iff] at h
    refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun τ hτ => ?_)
    exact h τ hτ (stdSimplex.vertex 0)

variable {m : ℕ} (Y : ClosedOrientedManifold m) {μ : ROrientation ℤ m Y.carrier}

/-- **The two kinds of fundamental cycles agree** on a closed oriented smooth manifold, for the
generators of local homology that belong to the orientation. -/
theorem isFundamentalCycle_iff (hμ : IsFundamentalClass μ Y.fundamentalClass)
    (z : singularChain Y.carrier m) :
    IsFundamentalCycle Y.orientation z ↔
      ∃ c : OrientationFundamentalCycle μ, c.chain = toChain Y.carrier m z := by
  constructor
  · intro hz
    refine ⟨⟨toChain Y.carrier m z, ?_, (isFundamentalClass_iff_relChainClass Y hz μ).1 hμ⟩, rfl⟩
    refine isCycle_toRelativeChain ?_
    rw [hz.boundary_eq_zero]
    exact Submodule.zero_mem _
  · rintro ⟨⟨c, hc, h⟩, rfl⟩
    have hb : singularChainBoundary Y.carrier m z = 0 := boundary_eq_zero hc
    exact (Y.cycleClass_eq_fundamentalClass_iff hb).1 ((isFundamentalClass_iff Y hμ _).1
      ((isFundamentalClass_cycleClass_iff hb μ).2 h))

/-- **Every orientation of a closed smooth manifold is one in local homology.**  There is exactly
one family of generators with the same fundamental cycles. -/
theorem existsUnique_isFundamentalCycle_iff :
    ∃! μ : ROrientation ℤ m Y.carrier, ∀ z : singularChain Y.carrier m,
      IsFundamentalCycle Y.orientation z ↔
        ∃ c : OrientationFundamentalCycle μ, c.chain = toChain Y.carrier m z := by
  obtain ⟨μ, hμ, -⟩ := existsUnique_rOrientation Y
  refine ⟨μ, isFundamentalCycle_iff Y hμ, fun ν hν => rOrientation_ext fun x => ?_⟩
  obtain ⟨y⟩ := FundamentalCycle.nonempty Y
  obtain ⟨c, hc⟩ := (hν y.chain).1 y.isFundamentalCycle
  obtain ⟨c', hc'⟩ := (isFundamentalCycle_iff Y hμ y.chain).1 y.isFundamentalCycle
  rw [← c.class_at, ← c'.class_at, hc, hc']

end SharedLemmasB.TopologicalFundamentalCycles
