/-
The singular class of a simplicial cycle in the cellular homology of a triangulated space.
-/
import Canon.Lemmas.Triangulation.SimplicialCycle

/-!
# The cellular class of a simplicial cycle

A simplicial chain of a triangulated space whose singular chain is a cycle gives a cellular chain,
and the cellular class of this chain corresponds to the singular class.

## Main results

* `TriangulationB.isCellularRepresentative_sum`: the correspondence.
-/

open CategoryTheory AlgebraicTopology

universe v

namespace TriangulationB

open Topology.RelCWComplex

variable (R : Type v) [CommRing R] {X : Type} [TopologicalSpace X] (T : TriangulationB X)

/-- The chain of the singular simplices of a family is a cycle of the subspace that contains
them, when its image in the space is one. -/
theorem isCycle_sum_corestrict {n : ℕ} {κ : Type*} [Fintype κ] (A : Set X)
    (σ : κ → C(stdSimplex ℝ (Fin (n + 1)), X)) (hσ : ∀ k x, σ k x ∈ A) (a : κ → R)
    (hz : IsCycle R (singularChainComplexB R X) n
      (∑ k, a k • singularChainComplexB.ofSimplex R n (σ k))) :
    IsCycle R (singularChainComplexB R A) n
      (∑ k, a k • singularChainComplexB.ofSimplex R n (corestrict (σ k) A (hσ k))) := by
  cases n with
  | zero => exact isCycle_zero R _
  | succ m =>
    rw [isCycle_succ_iff] at hz ⊢
    refine injective_singularChainMap R (f := ⟨Subtype.val, continuous_subtype_val⟩)
      Subtype.val_injective m ?_
    rw [map_zero]
    have h := congrArg (fun g => g.hom
        (∑ k, a k • singularChainComplexB.ofSimplex R (m + 1) (corestrict (σ k) A (hσ k))))
      ((singularChainMap R (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X))).comm (m + 1) m)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [← h, map_sum]
    simp only [map_smul, singularChainComplexB.map_ofSimplex]
    exact hz

/-- **The cellular class of a simplicial cycle.**  Let `q` be simplices and `a` coefficients such
that the singular chain `∑ a k • q k` is a cycle.  The class of the cellular chain `∑ a k • [q k]`
corresponds to the class of this singular cycle. -/
theorem isCellularRepresentative_sum [T2Space X] {n : ℕ} {κ : Type*} [Fintype κ]
    (q : κ → T.Simplex n) (a : κ → R)
    (hz : IsCycle R (singularChainComplexB R X) n
      (∑ k, a k • singularChainComplexB.ofSimplex R n (q k).toSingular)) :
    letI := T.cwComplex
    IsCellularRepresentative R (id : X → X) n
      (cycleClass R (cellularChainComplexB R (id : X → X) (Set.univ : Set X)) n
        (∑ k, a k • cellClass R (id : X → X) (Set.univ : Set X) n (ballLift (q k).toSingular)))
      (cycleClass R (singularChainComplexB R X) n
        (∑ k, a k • singularChainComplexB.ofSimplex R n (q k).toSingular)) := by
  let _ := T.cwComplex
  set A := liftedSkeletonLT (id : X → X) (Set.univ : Set X) (n + 1) with hA
  set B := liftedSkeletonLT (id : X → X) (Set.univ : Set X) n with hB
  have hBA : B ⊆ A := liftedSkeletonLT_subset_succ _ _ n
  have hmem : ∀ k x, (q k).toSingular x ∈ A := fun k x =>
    Simplex.toSingular_mem_skeletonLT T (q k) x
  have hxc := isCycle_sum_corestrict R A (fun k => (q k).toSingular) hmem a hz
  have hP : ∀ k, IsCycle R (relativeChainComplex R A B hBA) n
      (((toRelativeChainComplex R A B hBA).f n).hom
        (singularChainComplexB.ofSimplex R n (corestrict (q k).toSingular A (hmem k)))) := by
    intro k
    cases n with
    | zero => exact isCycle_zero R _
    | succ m =>
      refine isCycle_toRelativeChainComplex_ofSimplex R A B hBA m _ (hmem k) fun i x => ?_
      have h := Simplex.toSingular_mem_skeletonLT T ((q k).face i) x
      rwa [← (q k).toSingular_stdFace i x] at h
  refine ⟨cycleClass R (singularChainComplexB R A) n
    (∑ k, a k • singularChainComplexB.ofSimplex R n (corestrict (q k).toSingular A (hmem k))),
    congrArg _ ?_, ?_⟩
  · rw [relativeHomology.fromAbsolute_cycleClass R _ _ _ _ _ hxc, map_sum]
    simp only [map_smul]
    rw [cycleClass_sum R n Finset.univ _ fun k _ => (hP k).smul R n (a k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cycleClass_smul R n (a k) _ (hP k)]
    congr 1
    unfold cellClass
    rw [ballLift_comp_toClosedBall, relativeHomology.ofSimplex_of_mem R _ _ _ _ _ (hmem k)]
  · rw [homologyMap_cycleClass R _ n _ hxc, map_sum]
    simp only [map_smul, singularChainComplexB.map_ofSimplex]
    rfl

end TriangulationB
