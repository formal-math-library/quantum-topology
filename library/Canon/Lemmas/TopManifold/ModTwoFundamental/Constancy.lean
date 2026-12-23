/-
The points of a manifold at which a cycle modulo two has a given local class.
-/
import Canon.Lemmas.SingularHomology.ChainSupport
import Canon.Lemmas.SingularHomology.DetectionPropagation
import Canon.Lemmas.TopManifold.Basic.Basic
import Canon.Lemmas.TopManifold.ModTwoFundamental.ChainClass

/-!
# Local classes modulo two of a cycle

The local classes modulo two of a cycle of top degree vanish at the points of an open and closed
set.  The class of a single simplex is the one of the relative homology.

## Main results

* `AlgebraicTopology.modTwoClass_single`
* `TopManifold.isClopen_setOf_modTwoClass_eq_zero`
-/

open AlgebraicTopology Set Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ}

namespace AlgebraicTopology

/-- The class modulo two of a single simplex. -/
theorem modTwoClass_single (S : Set X) (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    modTwoClass S n (Finsupp.single (SingularSimplex.ofMap σ) 1) =
      relativeHomology.ofSimplex (ZMod 2) univ S (subset_univ S) n σ := by
  have h : (singularChainLinearEquivFinsupp ℤ X n).symm
      (Finsupp.single (SingularSimplex.ofMap σ) 1) = singularChainComplexB.ofSimplex ℤ n σ := by
    rw [LinearEquiv.symm_apply_eq, singularChainLinearEquivFinsupp_ofSimplex]
    rfl
  rw [relativeHomology.ofSimplex_of_mem _ _ _ _ _ _ fun _ => mem_univ _, modTwoClass,
    modTwoChain_apply, h, singularChainComplexB.map_ofSimplex,
    singularChainComplexB.changeCoeff_ofSimplex]
  rfl

end AlgebraicTopology

namespace TopManifold

/-- The points of a manifold at which a cycle modulo two of top degree has the local class zero form
an open and closed set. -/
theorem isClopen_setOf_modTwoClass_eq_zero (hX : IsTopologicalManifold (n + 1) X)
    {c : singularChain X (n + 1)} (hc : IsModTwoCycle univᶜ c) :
    IsClopen {x | modTwoClass {x}ᶜ (n + 1) c = 0} := by
  have := hX.t2Space
  have h : ∀ x : X, ∃ A ∈ 𝓝 x, ∀ y ∈ A,
      (modTwoClass {y}ᶜ (n + 1) c = 0 ↔ modTwoClass {x}ᶜ (n + 1) c = 0) := fun x => by
    obtain ⟨A, hA, h⟩ := exists_mem_nhds_forall_map_eq_zero_imp (ZMod 2) (fun y => by
      obtain ⟨Φ, hΦ⟩ := hX.exists_halfSpace_chart y
      exact ⟨Φ.source, fun z => Φ z, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩) x (n + 1)
    have key : ∀ y ∈ A, (modTwoClass {y}ᶜ (n + 1) c = 0 ↔ modTwoClass Aᶜ (n + 1) c = 0) :=
      fun y hy => by
        have hs : Aᶜ ⊆ {y}ᶜ := compl_subset_compl.2 (singleton_subset_iff.2 hy)
        rw [← map_modTwoClass hs (hc.mono (compl_subset_compl.2 (subset_univ A)))]
        exact ⟨h _ y hy fun _ h => hs h, fun h => by rw [h, map_zero]⟩
    exact ⟨A, hA, fun y hy => (key y hy).trans (key x (mem_of_mem_nhds hA)).symm⟩
  refine ⟨⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
  · obtain ⟨A, hA, h⟩ := h x
    exact Filter.mem_of_superset hA fun y hy hy' => hx ((h y hy).1 hy')
  · obtain ⟨A, hA, h⟩ := h x
    exact Filter.mem_of_superset hA fun y hy => (h y hy).2 hx

end TopManifold
