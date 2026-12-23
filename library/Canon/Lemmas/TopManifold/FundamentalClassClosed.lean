/-
The fundamental class of a closed oriented topological manifold.
-/
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.TopManifold.RelativeFundamentalClassExists
import Canon.TopManifold.SimplicialVolume

/-!
# Fundamental classes of closed oriented topological manifolds

A compact manifold with an `R`-orientation carries a class of its top homology which restricts
at every point to the generator that the orientation selects (Hatcher, Theorem 3.26).

## Main results

* `TopManifold.exists_homologyAlong_univ_restrict_eq`: the class along the whole space.
* `TopManifold.exists_homology_fromAbsolute_eq`: the class of absolute homology.
* `TopManifold.exists_isCycle_ofChain_eq`: a chain that represents it.
-/

open AlgebraicTopology Set Topology

universe u v

namespace TopManifold

variable {R : Type v} [CommRing R] {M : Type u} [TopologicalSpace M]

/-- **Existence of the fundamental class.**  On a compact manifold `M` of positive dimension an
`R`-orientation is the family of restrictions of one class of `H_n(M | M; R)`. -/
theorem exists_homologyAlong_univ_restrict_eq [CompactSpace M] {n : ℕ}
    (hM : IsTopologicalManifold (n + 1) M) (μ : ROrientation R (n + 1) M) :
    ∃ z : homologyAlong R (univ : Set M) (n + 1), ∀ x : M,
      (homologyAlong.restrict R (subset_univ ({x} : Set M)) (n + 1)).hom z = (μ.toFun x).val := by
  have := hM.t2Space
  have hdet : ∀ A : Set M, IsCompact A → IsDetectedAlong R (n + 1) A := fun A hA =>
    (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts R (fun x => by
      obtain ⟨Φ, hΦ⟩ := hM.exists_halfSpace_chart x
      exact ⟨Φ.source, fun z => Φ z, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩) hA).2
  obtain ⟨α, hα⟩ := homologyAlong.exists_restrict_eq_of_isCompact hdet isCompact_univ
    (fun x _ => (μ.toFun x).val) fun x _ => by
      obtain ⟨U, hU, hxU, z, -, hz⟩ := μ.locally_consistent x
      obtain ⟨A, hA, hAc, hAU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hxU)
      refine ⟨A, hA, hAc, (homologyAlong.restrict R hAU (n + 1)).hom z, fun y hy _ => ?_⟩
      rw [homologyAlong.restrict_restrict, hz y (hAU hy)]
  exact ⟨α, fun x => hα x (mem_univ x)⟩

/-- **The fundamental class in absolute homology.**  On a compact manifold `M` of positive
dimension an `R`-orientation is the family of images of one class of `H_n(M; R)`. -/
theorem exists_homology_fromAbsolute_eq [CompactSpace M] {n : ℕ}
    (hM : IsTopologicalManifold (n + 1) M) (μ : ROrientation R (n + 1) M) :
    ∃ z : (singularChainComplexB R (univ : Set M)).homology (n + 1), ∀ x : M,
      (relativeHomology.fromAbsolute R (univ : Set M) {x}ᶜ (subset_univ _) (n + 1)).hom z =
        (μ.toFun x).val := by
  obtain ⟨α, hα⟩ := exists_homologyAlong_univ_restrict_eq hM μ
  have : IsEmpty ↥((univ : Set M)ᶜ) := by rw [compl_univ]; infer_instance
  obtain ⟨z, rfl⟩ := (relativeHomology.bijective_fromAbsolute_of_isEmpty R
    (subset_univ ((univ : Set M)ᶜ)) (n + 1)).2 α
  refine ⟨z, fun x => (Eq.trans ?_ (hα x))⟩
  exact (congrArg (fun f => f.hom z) (relativeHomology.fromAbsolute_comp_map_id R
    (subset_univ ((univ : Set M)ᶜ)) (subset_univ ({x}ᶜ : Set M)) (mapsTo_id _)
    (fun _ hy => compl_subset_compl.2 (subset_univ {x}) hy) (n + 1))).symm

/-- **A fundamental cycle.**  On a compact manifold `M` of positive dimension an `R`-orientation
is the family of local classes of one cycle. -/
theorem exists_isCycle_ofChain_eq [CompactSpace M] {n : ℕ}
    (hM : IsTopologicalManifold (n + 1) M) (μ : ROrientation R (n + 1) M) :
    ∃ c : (singularChainComplexB R (univ : Set M)).X (n + 1),
      IsCycle R (singularChainComplexB R (univ : Set M)) (n + 1) c ∧
      ∀ x : M, relativeHomology.ofChain R (univ : Set M) {x}ᶜ (subset_univ _) (n + 1) c =
        (μ.toFun x).val := by
  obtain ⟨z, hz⟩ := exists_homology_fromAbsolute_eq hM μ
  obtain ⟨c, hc, rfl⟩ := exists_cycleClass R (n + 1) z
  exact ⟨c, hc, fun x => (homologyMap_cycleClass R _ (n + 1) c hc).symm.trans (hz x)⟩

end TopManifold
