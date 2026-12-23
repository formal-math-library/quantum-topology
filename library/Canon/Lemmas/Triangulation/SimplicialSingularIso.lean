/-
The homology of the simplicial chains of a triangulated space is its singular homology.
-/
import Canon.Lemmas.Algebra.Homology.DualQuasiIso
import Canon.Lemmas.Manifold.SphereFundamentalCycle
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.Triangulation.SimplicialRepresentative
import Canon.Lemmas.Triangulation.SingularChainValue

/-!
# Simplicial and singular homology of a triangulated space

The map from the simplicial chains of a triangulation to the singular chains of the space, a
simplex going to itself with its vertices in increasing order, is an isomorphism of the integral
homology, stated on elements (`TriangulationB.isHomologyIso_toSingularChain`).  It is the
comparison of cellular with singular homology for the CW structure whose cells are the simplices.

## Main definitions

* `TriangulationB.simplicialBoundary T n`: the boundary of simplicial chains.
* `TriangulationB.toSingularChain T n`: the map to singular chains.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Topology.RelCWComplex

noncomputable section

namespace TriangulationB

variable {X : Type} [TopologicalSpace X] (T : TriangulationB X)

/-- A linear combination over a finite type is a sum. -/
theorem linearCombination_eq_sum {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Fintype ι] (f : ι → M) (x : ι →₀ R) :
    Finsupp.linearCombination R f x = ∑ i, x i • f i := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ fun i => zero_smul R (f i)]

/-- The boundary of simplicial chains, the alternating sum of the faces. -/
def simplicialBoundary (n : ℕ) : (T.Simplex (n + 1) →₀ ℤ) →ₗ[ℤ] (T.Simplex n →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun q =>
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (q.face i) 1

/-- A simplicial chain as a singular chain. -/
def toSingularChain (n : ℕ) : (T.Simplex n →₀ ℤ) →ₗ[ℤ] singularChain X n :=
  Finsupp.lmapDomain ℤ ℤ fun q => q.toSSet

/-- The boundary of singular chains out of positive degree. -/
def singularBoundarySucc (X : Type) [TopologicalSpace X] (n : ℕ) :
    singularChain X (n + 1) →ₗ[ℤ] singularChain X n :=
  singularChainBoundary X (n + 1)

/-- The map to singular chains commutes with the boundaries. -/
theorem toSingularChain_simplicialBoundary (n : ℕ) (x : T.Simplex (n + 1) →₀ ℤ) :
    T.toSingularChain n (T.simplicialBoundary n x) =
      singularBoundarySucc X n (T.toSingularChain (n + 1) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single q a =>
    simp only [simplicialBoundary, singularBoundarySucc, singularChainBoundary, toSingularChain,
      Finsupp.linearCombination_single, Finsupp.lmapDomain_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, map_smul, map_sum, Finsupp.mapDomain_single, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Simplex.toSSet_δ]
    simp only [Finsupp.smul_single, smul_eq_mul]
    congr 1
    ring

/-- The map to singular chains is injective. -/
theorem toSingularChain_injective (n : ℕ) : Function.Injective (T.toSingularChain n) :=
  Finsupp.mapDomain_injective Simplex.injective_toSSet

/-- A simplicial chain as a chain of the singular chain complex. -/
def complexChain (n : ℕ) (x : T.Simplex n →₀ ℤ) : (singularChainComplexB ℤ X).X n :=
  (singularChainLinearEquivFinsupp ℤ X n).symm (T.toSingularChain n x)

/-- The chain of the singular chain complex is a combination of the simplices. -/
theorem complexChain_eq_linearCombination (n : ℕ) (x : T.Simplex n →₀ ℤ) :
    T.complexChain n x = Finsupp.linearCombination ℤ
      (fun q : T.Simplex n => singularChainComplexB.ofSimplex ℤ n q.toSingular) x := by
  have h : (singularChainLinearEquivFinsupp ℤ X n).symm.toLinearMap ∘ₗ T.toSingularChain n =
      Finsupp.linearCombination ℤ
        fun q : T.Simplex n => singularChainComplexB.ofSimplex ℤ n q.toSingular := by
    refine Finsupp.lhom_ext' fun q => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe, toSingularChain,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.linearCombination_single]
    rw [← singularChainLinearEquivFinsupp_singularSimplexChain, LinearEquiv.symm_apply_apply]
    exact (@one_smul ℤ _ _ (_) _).symm
  exact LinearMap.congr_fun h x

/-- The differential of the chain of a simplicial chain is that of its boundary. -/
theorem d_complexChain (n : ℕ) (x : T.Simplex (n + 1) →₀ ℤ) :
    ((singularChainComplexB ℤ X).d (n + 1) n).hom (T.complexChain (n + 1) x) =
      T.complexChain n (T.simplicialBoundary n x) := by
  apply (singularChainLinearEquivFinsupp ℤ X n).injective
  have h := LinearMap.congr_fun
    (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) n)
      (T.complexChain (n + 1) x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  rw [complexChain, LinearEquiv.apply_symm_apply] at h
  rw [complexChain, complexChain, LinearEquiv.apply_symm_apply,
    toSingularChain_simplicialBoundary]
  exact h.symm

variable [T2Space X]

/-- **The cellular chain of a simplicial chain.**  It is an isomorphism onto the cellular chains
which carries the simplicial boundary to the cellular differential, and whose cycles represent the
singular classes of the simplicial cycles. -/
theorem exists_cellularEquiv :
    letI := T.cwComplex
    ∃ z : ∀ n, (T.Simplex n →₀ ℤ) ≃ₗ[ℤ]
        (cellularChainComplexB ℤ (id : X → X) (Set.univ : Set X)).X n,
      (∀ n x, ((cellularChainComplexB ℤ (id : X → X) (Set.univ : Set X)).d (n + 1) n).hom
          (z (n + 1) x) = z n (T.simplicialBoundary n x)) ∧
        ∀ n x, IsCycle ℤ (singularChainComplexB ℤ X) n (T.complexChain n x) →
          IsCellularRepresentative ℤ (id : X → X) n
            (cycleClass ℤ (cellularChainComplexB ℤ (id : X → X) (Set.univ : Set X)) n (z n x))
            (cycleClass ℤ (singularChainComplexB ℤ X) n (T.complexChain n x)) := by
  let _ := T.cwComplex
  choose c hc using fun n => exists_basis_cellularChainComplex_id ℤ (Set.univ : Set X) n
  let b := fun n => (c n).reindex Equiv.ulift
  have hb : ∀ n (s : T.Simplex n), b n s =
      cellClass ℤ (id : X → X) (Set.univ : Set X) n (ballLift s.toSingular) := fun n s => by
    rw [Module.Basis.reindex_apply]
    exact hc n _ _ fun x => (s.cellFun_coe x).symm
  let z := fun n => (b n).repr.symm
  refine ⟨z, fun n x => ?_, fun n x hx => ?_⟩
  · induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | single q a =>
      have key : ((cellularChainComplexB ℤ (id : X → X) (Set.univ : Set X)).d (n + 1) n).hom
          (z (n + 1) (Finsupp.single q 1)) =
          z n (T.simplicialBoundary n (Finsupp.single q 1)) := by
        simp only [z, simplicialBoundary, Finsupp.linearCombination_single, one_smul, map_sum,
          map_zsmul, Module.Basis.repr_symm_single_one, hb]
        rw [T.cellularChainComplexB_d_cellClass_ballLift ℤ (id : X → X) q q.toSingular
          fun _ => rfl]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show q.toSingular.comp (stdFace i) = (q.face i).toSingular from
          ContinuousMap.ext fun x => q.toSingular_stdFace i x]
      rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, map_zsmul, map_zsmul, key]
  · simp only [z, Module.Basis.repr_symm_apply, linearCombination_eq_sum,
      T.complexChain_eq_linearCombination, hb] at hx ⊢
    exact T.isCellularRepresentative_sum ℤ id (fun q => x q) hx

/-- Cellular and singular homology of a triangulated space. -/
theorem exists_linearEquiv_isCellularRepresentative (n : ℕ) :
    letI := T.cwComplex
    ∃ e : (cellularChainComplexB ℤ (id : X → X) (Set.univ : Set X)).homology n ≃ₗ[ℤ]
        (singularChainComplexB ℤ X).homology n,
      ∀ a ξ, IsCellularRepresentative ℤ (id : X → X) n a ξ ↔ e a = ξ := by
  let _ := T.cwComplex
  have hN : ∀ j, T.numVertices ≤ j → IsEmpty (cell (Set.univ : Set X) j) :=
    fun j hj => ⟨fun s => absurd s.down.succ_le_numVertices (by omega)⟩
  exact exists_linearEquiv_isCellularRepresentative_of_isZero ℤ (p := (id : X → X))
    (fun m k hk => (relativeHomology_skeletonLT_succ ℤ (Set.univ : Set X) m).1 k hk) T.numVertices
    (Topology.CWComplex.skeletonLT_eq_of_isEmpty_cell (Set.univ : Set X) _ hN) n

/-- **A simplicial chain which is a singular boundary is a simplicial boundary.** -/
theorem exists_boundary_of_complexChain_eq_d {n : ℕ} (x : T.Simplex n →₀ ℤ)
    (w : (singularChainComplexB ℤ X).X (n + 1))
    (hw : ((singularChainComplexB ℤ X).d (n + 1) n).hom w = T.complexChain n x) :
    ∃ a, x = T.simplicialBoundary n a := by
  let _ := T.cwComplex
  obtain ⟨z, hzd, hzrep⟩ := T.exists_cellularEquiv
  obtain ⟨e, he⟩ := T.exists_linearEquiv_isCellularRepresentative n
  have hcyc : IsCycle ℤ (singularChainComplexB ℤ X) n (T.complexChain n x) :=
    hw ▸ isCycle_d ℤ n w
  have hzero : cycleClass ℤ (singularChainComplexB ℤ X) n (T.complexChain n x) = 0 := by
    rw [← hw]
    exact cycleClass_d ℤ n w
  have hzc : IsCycle ℤ (cellularChainComplexB ℤ (id : X → X) (Set.univ : Set X)) n (z n x) := by
    cases n with
    | zero => exact isCycle_zero ℤ _
    | succ m =>
      rw [isCycle_succ_iff, hzd]
      have h := (isCycle_succ_iff ℤ m _).1 hcyc
      rw [T.d_complexChain, complexChain, LinearEquiv.map_eq_zero_iff] at h
      rw [(T.toSingularChain_injective m).eq_iff' (map_zero _) |>.1 h, map_zero]
  have h0 := e.injective (((he _ _).1 (hzrep n x hcyc)).trans (hzero.trans e.map_zero.symm))
  obtain ⟨w', hw'⟩ := (cycleClass_eq_zero_iff ℤ n _ hzc).1 h0
  refine ⟨(z (n + 1)).symm w', (z n).injective ?_⟩
  rw [← hzd, LinearEquiv.apply_symm_apply, hw']

/-- **Every singular class comes from a simplicial cycle.** -/
theorem exists_complexChain_add_d {n : ℕ} (y : (singularChainComplexB ℤ X).X n)
    (hy : IsCycle ℤ (singularChainComplexB ℤ X) n y) :
    ∃ x w, IsCycle ℤ (singularChainComplexB ℤ X) n (T.complexChain n x) ∧
      y = T.complexChain n x + ((singularChainComplexB ℤ X).d (n + 1) n).hom w := by
  let _ := T.cwComplex
  obtain ⟨z, hzd, hzrep⟩ := T.exists_cellularEquiv
  obtain ⟨e, he⟩ := T.exists_linearEquiv_isCellularRepresentative n
  obtain ⟨c, hc, hce⟩ :=
    exists_cycleClass ℤ n (e.symm (cycleClass ℤ (singularChainComplexB ℤ X) n y))
  set x := (z n).symm c
  have hx : z n x = c := (z n).apply_symm_apply c
  have hcyc : IsCycle ℤ (singularChainComplexB ℤ X) n (T.complexChain n x) := by
    cases n with
    | zero => exact isCycle_zero ℤ _
    | succ m =>
      have h : z m (T.simplicialBoundary m x) = 0 := by
        rw [← hzd, hx]
        exact (isCycle_succ_iff ℤ m c).1 hc
      rw [isCycle_succ_iff, T.d_complexChain, (z m).map_eq_zero_iff.1 h, complexChain, map_zero,
        map_zero]
  have h := (he _ _).1 (hzrep n x hcyc)
  rw [hx, hce, LinearEquiv.apply_symm_apply] at h
  obtain ⟨w, hw⟩ := (cycleClass_eq_cycleClass_iff ℤ n y _ hy hcyc).1 h
  exact ⟨x, w, hcyc, by rw [hw]; abel⟩

omit [T2Space X] in
/-- The singular boundary is the differential of the singular chain complex. -/
theorem singularBoundarySucc_apply (n : ℕ) (w : singularChain X (n + 1)) :
    singularBoundarySucc X n w = singularChainLinearEquivFinsupp ℤ X n
      (((singularChainComplexB ℤ X).d (n + 1) n).hom
        ((singularChainLinearEquivFinsupp ℤ X (n + 1)).symm w)) := by
  have h := LinearMap.congr_fun
    (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) n)
      ((singularChainLinearEquivFinsupp ℤ X (n + 1)).symm w)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
  exact h

/-- **Simplicial homology is singular homology.** -/
theorem isHomologyIso_toSingularChain :
    LinearMap.IsHomologyIso T.simplicialBoundary (singularBoundarySucc X) T.toSingularChain := by
  have hdd : ∀ q (w : singularChain X (q + 2)),
      singularBoundarySucc X q (singularBoundarySucc X (q + 1) w) = 0 := fun q w =>
    singularChainBoundary_singularChainBoundary q w
  have hinj : ∀ n (x : T.Simplex n →₀ ℤ) c, T.toSingularChain n x = singularBoundarySucc X n c →
      ∃ a, x = T.simplicialBoundary n a := fun n x c h =>
    T.exists_boundary_of_complexChain_eq_d x ((singularChainLinearEquivFinsupp ℤ X (n + 1)).symm c)
      (by rw [complexChain, h, singularBoundarySucc_apply, LinearEquiv.symm_apply_apply])
  have hsurj : ∀ n (y : (singularChainComplexB ℤ X).X n),
      IsCycle ℤ (singularChainComplexB ℤ X) n y →
        ∃ x c, IsCycle ℤ (singularChainComplexB ℤ X) n (T.complexChain n x) ∧
          singularChainLinearEquivFinsupp ℤ X n y =
            T.toSingularChain n x + singularBoundarySucc X n c := by
    intro n y hy
    obtain ⟨x, w, hx, e⟩ := T.exists_complexChain_add_d y hy
    refine ⟨x, singularChainLinearEquivFinsupp ℤ X (n + 1) w, hx, ?_⟩
    rw [e, map_add, complexChain, LinearEquiv.apply_symm_apply, singularBoundarySucc_apply,
      LinearEquiv.symm_apply_apply]
  refine ⟨fun q x => T.toSingularChain_injective q ?_, hdd,
    fun q x => T.toSingularChain_simplicialBoundary q x, fun y => ?_, fun q y hy => ?_,
    fun x c h => hinj 0 x c h, fun q x c _ h => hinj (q + 1) x c h⟩
  · rw [map_zero, toSingularChain_simplicialBoundary, toSingularChain_simplicialBoundary, hdd]
  · obtain ⟨x, c, -, e⟩ := hsurj 0 ((singularChainLinearEquivFinsupp ℤ X 0).symm y) (isCycle_zero ℤ _)
    exact ⟨x, c, by rwa [LinearEquiv.apply_symm_apply] at e⟩
  · obtain ⟨x, c, hx, e⟩ := hsurj (q + 1) ((singularChainLinearEquivFinsupp ℤ X (q + 1)).symm y) (by
      rw [isCycle_succ_iff]
      apply (singularChainLinearEquivFinsupp ℤ X q).injective
      rw [map_zero, ← singularBoundarySucc_apply]
      exact hy)
    rw [LinearEquiv.apply_symm_apply] at e
    refine ⟨x, c, ?_, e⟩
    rw [isCycle_succ_iff, T.d_complexChain, complexChain, LinearEquiv.map_eq_zero_iff] at hx
    exact T.toSingularChain_injective q (hx.trans (map_zero _).symm)

end TriangulationB
