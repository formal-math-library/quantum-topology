/-
A simplicial chain that bounds in the singular chains of a triangulated space bounds simplicially.
-/
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.Triangulation.SimplicialBasis
import Canon.Lemmas.SingularHomology.ChainSupport
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.Covering.TransportCochain

/-!
# Simplicial boundaries in a triangulated space

The simplicial chains of a triangulation map to the singular chains of the space, a simplex going
to itself with its vertices in increasing order.  The induced map on homology is injective: it is
the comparison of cellular with singular homology.

## Main results

* `AlgebraicTopology.injective_singularChainMap`: the chain map of an injective map is injective.
* `TriangulationB.exists_boundary_eq_of_d_eq`: a simplicial chain whose singular chain is a
  boundary is a simplicial boundary.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology

universe u v

namespace AlgebraicTopology

/-- The chain map of an injective continuous map is injective. -/
theorem injective_singularChainMap (R : Type v) [CommRing R] {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(Y, X)} (hf : Function.Injective f) (n : ℕ) :
    Function.Injective ((singularChainMap R f).f n).hom := by
  have hg : Function.Injective ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌)) :=
    fun σ σ' h => SingularSimplex.ext_toMap fun z => hf (by
      rw [← SingularSimplex.toMap_map f σ z, ← SingularSimplex.toMap_map f σ' z, h])
  have key : (singularChainLinearEquivFinsupp R X n).toLinearMap ∘ₗ ((singularChainMap R f).f n).hom
      = Finsupp.lmapDomain R R ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌)) ∘ₗ
        (singularChainLinearEquivFinsupp R Y n).toLinearMap :=
    singularChain_linearMap_ext R fun σ => by
      simp [map_singularSimplexChain, singularChainLinearEquivFinsupp_singularSimplexChain]
  intro a b hab
  refine (singularChainLinearEquivFinsupp R Y n).injective (Finsupp.mapDomain_injective hg ?_)
  exact (LinearMap.congr_fun key a).symm.trans
    ((congrArg (singularChainLinearEquivFinsupp R X n) hab).trans (LinearMap.congr_fun key b))

end AlgebraicTopology

namespace TriangulationB

open Topology.RelCWComplex

variable {X : Type} [TopologicalSpace X] (T : TriangulationB X)

/-- **A simplicial chain that is a singular boundary is a simplicial boundary.** -/
theorem exists_boundary_eq_of_d_eq {n : ℕ} (a : T.Simplex (n + 1) → ℤ)
    (w : (singularChainComplexB ℤ X).X (n + 2))
    (hw : ((singularChainComplexB ℤ X).d (n + 2) (n + 1)).hom w =
      ∑ q : T.Simplex (n + 1), a q • singularChainComplexB.ofSimplex ℤ (n + 1) q.toSingular) :
    ∃ m : T.Simplex (n + 2) → ℤ, ∑ q : T.Simplex (n + 1), a q • Finsupp.single q (1 : ℤ) =
      ∑ s : T.Simplex (n + 2), m s •
        ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (s.face i) (1 : ℤ) := by
  have : T2Space X := T.toHomeomorph.t2Space
  let _ := T.cwComplex
  set A := liftedSkeletonLT (id : X → X) (Set.univ : Set X) (n + 1 + 1) with hA
  set B := liftedSkeletonLT (id : X → X) (Set.univ : Set X) (n + 1) with hB
  have hBA : B ⊆ A := liftedSkeletonLT_subset_succ _ _ (n + 1)
  have hmem : ∀ (q : T.Simplex (n + 1)) x, q.toSingular x ∈ A := fun q x =>
    Simplex.toSingular_mem_skeletonLT T q x
  have hface : ∀ (q : T.Simplex (n + 1)) (i : Fin (n + 2)) x, q.toSingular (stdFace i x) ∈ B :=
    fun q i x => by
      have h := Simplex.toSingular_mem_skeletonLT T (q.face i) x
      rw [← q.toSingular_stdFace i x] at h
      exact h
  set ι : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  set x := ∑ q : T.Simplex (n + 1),
    a q • singularChainComplexB.ofSimplex ℤ (n + 1) (corestrict q.toSingular A (hmem q)) with hx
  have hιx : ((singularChainMap ℤ ι).f (n + 1)).hom x =
      ((singularChainComplexB ℤ X).d (n + 2) (n + 1)).hom w := by
    rw [hw, hx, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_zsmul, singularChainComplexB.map_ofSimplex]
    rfl
  have hxc : IsCycle ℤ (singularChainComplexB ℤ A) (n + 1) x := by
    rw [isCycle_succ_iff]
    refine injective_singularChainMap ℤ (f := ι) Subtype.val_injective n ?_
    rw [map_zero]
    have h := congrArg (fun g => g.hom x) ((singularChainMap ℤ ι).comm (n + 1) n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [← h, hιx]
    exact congrArg (fun g => g.hom w) ((singularChainComplexB ℤ X).d_comp_d (n + 2) (n + 1) n)
  set z := ∑ q : T.Simplex (n + 1),
    a q • cellClass ℤ (id : X → X) (Set.univ : Set X) (n + 1) (ballLift q.toSingular) with hz
  have hfrom : (relativeHomology.fromAbsolute ℤ A B hBA (n + 1)).hom
      (cycleClass ℤ (singularChainComplexB ℤ A) (n + 1) x) = z := by
    let P := fun q : T.Simplex (n + 1) => ((toRelativeChainComplex ℤ A B hBA).f (n + 1)).hom
      (singularChainComplexB.ofSimplex ℤ (n + 1) (corestrict q.toSingular A (hmem q)))
    have hP : ∀ q, IsCycle ℤ (relativeChainComplex ℤ A B hBA) (n + 1) (P q) := fun q =>
      isCycle_toRelativeChainComplex_ofSimplex ℤ A B hBA n _ (hmem q) (hface q)
    have hsum : ∀ S : Finset (T.Simplex (n + 1)),
        IsCycle ℤ (relativeChainComplex ℤ A B hBA) (n + 1) (∑ q ∈ S, a q • P q) ∧
        cycleClass ℤ (relativeChainComplex ℤ A B hBA) (n + 1) (∑ q ∈ S, a q • P q) =
          ∑ q ∈ S, a q • cycleClass ℤ (relativeChainComplex ℤ A B hBA) (n + 1) (P q) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact ⟨IsCycle.zero ℤ _, cycleClass_zero ℤ _⟩
      | insert q S hq ih =>
        rw [Finset.sum_insert hq, Finset.sum_insert hq]
        have h1 : IsCycle ℤ (relativeChainComplex ℤ A B hBA) (n + 1) (a q • P q) :=
          (congrArg (IsCycle ℤ (relativeChainComplex ℤ A B hBA) (n + 1))
            (int_smul_eq_zsmul _ _ _)).mp ((hP q).smul ℤ (n + 1) (a q))
        refine ⟨h1.add ℤ _ ih.1, ?_⟩
        rw [cycleClass_add ℤ _ _ _ h1 ih.1, ih.2]
        congr 1
        exact ((congrArg _ (int_smul_eq_zsmul _ _ _)).symm.trans
          (cycleClass_smul ℤ (n + 1) (a q) _ (hP q))).trans (int_smul_eq_zsmul _ _ _)
    rw [relativeHomology.fromAbsolute_cycleClass ℤ _ _ _ _ _ hxc, hx, map_sum, hz]
    simp only [map_zsmul]
    rw [(hsum Finset.univ).2]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    unfold cellClass
    rw [ballLift_comp_toClosedBall, relativeHomology.ofSimplex_of_mem ℤ _ _ _ _ _ (hmem q)]
  have hrep : IsCellularRepresentative ℤ (id : X → X) (n + 1)
      (cycleClass ℤ (cellularChainComplexB ℤ (id : X → X) (Set.univ : Set X)) (n + 1) z) 0 := by
    refine ⟨cycleClass ℤ (singularChainComplexB ℤ A) (n + 1) x, congrArg _ hfrom, ?_⟩
    rw [homologyMap_cycleClass ℤ _ _ _ hxc, hιx]
    exact cycleClass_d ℤ _ w
  have hN : ∀ j, T.numVertices ≤ j → IsEmpty (cell (Set.univ : Set X) j) :=
    fun j hj => ⟨fun s => absurd s.down.succ_le_numVertices (by omega)⟩
  obtain ⟨e, he⟩ := exists_linearEquiv_isCellularRepresentative_of_isZero ℤ (p := (id : X → X))
    (fun m k hk => (relativeHomology_skeletonLT_succ ℤ (Set.univ : Set X) m).1 k hk)
    T.numVertices (Topology.CWComplex.skeletonLT_eq_of_isEmpty_cell (Set.univ : Set X) _ hN) (n + 1)
  have hzero := e.injective (((he _ _).1 hrep).trans e.map_zero.symm)
  have hzc : IsCycle ℤ (cellularChainComplexB ℤ (id : X → X) (Set.univ : Set X)) (n + 1) z :=
    hfrom ▸ isCycle_fromAbsolute ℤ (id : X → X) (n + 1) _
  obtain ⟨w', hw'⟩ := (cycleClass_eq_zero_iff ℤ (n + 1) z hzc).1 hzero
  obtain ⟨c₁, h₁⟩ := exists_basis_cellularChainComplex_id ℤ (Set.univ : Set X) (n + 2)
  obtain ⟨c₀, h₀⟩ := exists_basis_cellularChainComplex_id ℤ (Set.univ : Set X) (n + 1)
  have hc₁ : ∀ s : T.Simplex (n + 2), c₁.reindex Equiv.ulift s =
      cellClass ℤ (id : X → X) (Set.univ : Set X) (n + 2) (ballLift s.toSingular) := fun s => by
    rw [Module.Basis.reindex_apply]
    exact h₁ _ _ fun x => (s.cellFun_coe x).symm
  have hc₀ : ∀ s : T.Simplex (n + 1), c₀.reindex Equiv.ulift s =
      cellClass ℤ (id : X → X) (Set.univ : Set X) (n + 1) (ballLift s.toSingular) := fun s => by
    rw [Module.Basis.reindex_apply]
    exact h₀ _ _ fun x => (s.cellFun_coe x).symm
  set b₁ := c₁.reindex Equiv.ulift
  set b₀ := c₀.reindex Equiv.ulift
  refine ⟨fun s => b₁.repr w' s, ?_⟩
  have h := congrArg b₀.repr hw'
  rw [← b₁.sum_repr w'] at h
  simp only [hz, ← hc₀, map_sum, map_zsmul, hc₁, Module.Basis.repr_self] at h
  refine h.symm.trans (Finset.sum_congr rfl fun s _ => ?_)
  refine (congrArg b₀.repr (LinearMap.map_smul _ _ _)).trans
    ((LinearMap.map_smul b₀.repr.toLinearMap _ _).trans ?_)
  congr 1
  rw [T.cellularChainComplexB_d_cellClass_ballLift ℤ (id : X → X) _ _ fun _ => rfl, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  congr 1
  have hf : s.toSingular.comp (stdFace i) = (s.face i).toSingular :=
    ContinuousMap.ext fun x => s.toSingular_stdFace i x
  rw [hf, ← hc₀]
  exact b₀.repr_self _

end TriangulationB
