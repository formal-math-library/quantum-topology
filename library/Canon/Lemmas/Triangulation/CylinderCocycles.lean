/-
Simplicial 2-cocycles on the two ends of a triangulated cylinder.
-/
import Canon.FiniteGauge.Cylinder
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.Triangulation.CocycleCount
import Canon.Lemmas.Triangulation.SimplicialRepresentative

/-!
# Cocycles on the ends of a triangulated cylinder

Let `Z` be a triangulation of `X × [0, 1]` that carries `T` on both ends, and let the coefficients
be a field.  Two 2-cocycles of `T` are the restrictions of one 2-cocycle of `Z` exactly when they
differ by a coboundary: the two ends are homotopic maps of `X`, and a simplicial chain that bounds
in the singular chains of a triangulated space is killed by the simplicial cocycles.

## Main results

* `TriangulationB.sum_mul_eq_zero_of_singular_boundary`: simplicial cocycles kill the simplicial
  chains that bound in the singular chains.
* `TriangulationB.Cylinder.sub_mem_range_simplicialCoboundaryOne`: the restrictions to the two
  ends differ by a coboundary.
* `TriangulationB.Cylinder.exists_cocycle_of_ends`: cohomologous cocycles extend.
* `TriangulationB.finrank_simplicialCocycles_two_eq`: the 2-cocycles modulo the coboundaries
  have the dimension of the second singular homology.
-/

open CategoryTheory AlgebraicTopology Module Set Topology.RelCWComplex

noncomputable section

namespace TriangulationB

variable (k : Type) [Field k] {X : Type} [TopologicalSpace X]

/-- The coboundary of simplicial cochains of degree one. -/
def simplicialCoboundaryOne (T : TriangulationB X) :
    (T.Simplex 1 → k) →ₗ[k] (T.Simplex 2 → k) :=
  LinearMap.pi fun s => ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • LinearMap.proj (s.face i)

/-- The value of the coboundary of a simplicial 1-cochain on a triangle. -/
theorem simplicialCoboundaryOne_apply (T : TriangulationB X) (m : T.Simplex 1 → k)
    (s : T.Simplex 2) :
    simplicialCoboundaryOne k T m s = ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • m (s.face i) := by
  simp [simplicialCoboundaryOne]

/-- The dual of the cellular differential in the bases of the simplices is the simplicial
coboundary in degree one. -/
theorem exists_dual_coboundaries (T : TriangulationB X) [T2Space X] :
    letI := T.cwComplex
    ∃ (Φ₁ : (T.Simplex 1 → k) ≃ₗ[k]
        Module.Dual k ((cellularChainComplexB k (id : X → X) (univ : Set X)).X 1))
      (Φ₂ : (T.Simplex 2 → k) ≃ₗ[k]
        Module.Dual k ((cellularChainComplexB k (id : X → X) (univ : Set X)).X 2))
      (Φ₃ : (T.Simplex 3 → k) ≃ₗ[k]
        Module.Dual k ((cellularChainComplexB k (id : X → X) (univ : Set X)).X 3)),
      Φ₂.toLinearMap ∘ₗ simplicialCoboundaryOne k T =
          ((cellularChainComplexB k (id : X → X) (univ : Set X)).d 2 1).hom.dualMap ∘ₗ
            Φ₁.toLinearMap ∧
        Φ₃.toLinearMap ∘ₗ simplicialCoboundaryTwo k T =
          ((cellularChainComplexB k (id : X → X) (univ : Set X)).d 3 2).hom.dualMap ∘ₗ
            Φ₂.toLinearMap := by
  let _ := T.cwComplex
  obtain ⟨b, hb⟩ := T.exists_bases_cellularChainComplexB_d k
  refine ⟨(b 1).constr k, (b 2).constr k, (b 3).constr k, ?_, ?_⟩
  · refine LinearMap.ext fun a => (b 2).ext fun s => ?_
    simp [hb, simplicialCoboundaryOne_apply]
  · refine LinearMap.ext fun a => (b 3).ext fun s => ?_
    simp [hb, simplicialCoboundaryTwo_apply]

/-- A coboundary is a cocycle. -/
theorem simplicialCoboundaryTwo_comp_one (T : TriangulationB X) (m : T.Simplex 1 → k) :
    simplicialCoboundaryTwo k T (simplicialCoboundaryOne k T m) = 0 := by
  have : T2Space X := T.toHomeomorph.t2Space
  let _ := T.cwComplex
  obtain ⟨Φ₁, Φ₂, Φ₃, h₁, h₂⟩ := exists_dual_coboundaries k T
  refine Φ₃.injective ?_
  rw [map_zero]
  refine (LinearMap.congr_fun h₂ _).trans ?_
  refine LinearMap.ext fun x => ?_
  have h := LinearMap.congr_fun h₁ m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h ⊢
  rw [h]
  have hdd := congrArg (fun f => f.hom x)
    ((cellularChainComplexB k (id : X → X) (univ : Set X)).d_comp_d 3 2 1)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hdd
  simp [LinearMap.dualMap_apply, hdd]

/-- **The second simplicial cohomology.** The 2-cocycles exceed the coboundaries by the
dimension of the second singular homology. -/
theorem finrank_simplicialCocycles_two_eq (T : TriangulationB X) :
    finrank k (LinearMap.ker (simplicialCoboundaryTwo k T)) =
      finrank k (LinearMap.range (simplicialCoboundaryOne k T)) +
        finrank k (((singularHomologyFunctor (ModuleCat.{0} k) 2).obj (ModuleCat.of k k)).obj
          (TopCat.of X)) := by
  have : T2Space X := T.toHomeomorph.t2Space
  let _ := T.cwComplex
  have := T.finite_cwComplex
  obtain ⟨b, -⟩ := T.exists_bases_cellularChainComplexB_d k
  let K := cellularChainComplexB k (id : X → X) (univ : Set X)
  have hfin : ∀ n, Module.Finite k (K.X n) := fun n => Module.Finite.of_basis (b n)
  obtain ⟨e, -⟩ := exists_linearEquiv_isCellularRepresentative_id k (X := X) 2
  have hH : finrank k (K.homology 2) = finrank k
      (((singularHomologyFunctor (ModuleCat.{0} k) 2).obj (ModuleCat.of k k)).obj
        (TopCat.of X)) :=
    ((singularHomologyLinearEquivOfCoefficients (A := ModuleCat.of k k)
      (B := ModuleCat.of k (ULift.{0} k)) ULift.moduleEquiv.symm 2 X).trans e.symm).finrank_eq.symm
  obtain ⟨Φ₁, Φ₂, Φ₃, h₁, h₂⟩ := exists_dual_coboundaries k T
  have hker : finrank k (LinearMap.ker (simplicialCoboundaryTwo k T)) =
      finrank k (LinearMap.ker (K.d 3 2).hom.dualMap) := by
    have e : LinearMap.ker (K.d 3 2).hom.dualMap =
        (LinearMap.ker (simplicialCoboundaryTwo k T)).map Φ₂.toLinearMap := by
      rw [Submodule.map_equiv_eq_comap_symm, ← LinearMap.ker_comp]
      have : (K.d 3 2).hom.dualMap =
          (Φ₃.toLinearMap ∘ₗ simplicialCoboundaryTwo k T) ∘ₗ Φ₂.symm.toLinearMap := by
        rw [h₂]
        ext
        simp [K]
      conv_lhs => rw [this, LinearMap.comp_assoc, LinearEquiv.ker_comp]
    rw [e]
    exact (LinearEquiv.finrank_map_eq Φ₂ _).symm
  have hrange : finrank k (LinearMap.range (simplicialCoboundaryOne k T)) =
      finrank k (LinearMap.range (K.d 2 1).hom.dualMap) := by
    rw [← LinearEquiv.finrank_map_eq Φ₂ (LinearMap.range (simplicialCoboundaryOne k T)),
      ← LinearMap.range_comp, h₁, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have hrank := LinearMap.finrank_range_add_finrank_ker (K.d 3 2).hom.dualMap
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at hrank
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range] at hrange
  have h2 := K.finrank_homology_succ_add 1
  simp only [Nat.reduceAdd] at h2
  omega

/-- **Cocycles kill what bounds.** A simplicial cochain with vanishing coboundary annihilates a
simplicial chain whose singular chain is a boundary. -/
theorem sum_mul_eq_zero_of_singular_boundary (T : TriangulationB X) {n : ℕ} {κ : Type*}
    [Fintype κ] (q : κ → T.Simplex n) (c : κ → k)
    (w : (singularChainComplexB k X).X (n + 1))
    (hw : ((singularChainComplexB k X).d (n + 1) n).hom w =
      ∑ j, c j • singularChainComplexB.ofSimplex k n (q j).toSingular)
    (a : T.Simplex n → k)
    (ha : ∀ s : T.Simplex (n + 1), ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • a (s.face i) = 0) :
    ∑ j, c j * a (q j) = 0 := by
  have : T2Space X := T.toHomeomorph.t2Space
  let _ := T.cwComplex
  have := T.finite_cwComplex
  have hz : IsCycle k (singularChainComplexB k X) n
      (∑ j, c j • singularChainComplexB.ofSimplex k n (q j).toSingular) := by
    rw [← hw]
    exact isCycle_d k n w
  set z := ∑ j, c j • cellClass k (id : X → X) (univ : Set X) n (ballLift (q j).toSingular) with hz'
  have hrep := T.isCellularRepresentative_sum k q c hz
  rw [← hz', ← hw, cycleClass_d k n w] at hrep
  obtain ⟨e, he⟩ := exists_linearEquiv_isCellularRepresentative_id k (X := X) n
  have h0 := e.injective (((he _ _).1 hrep).trans e.map_zero.symm)
  have hzc : IsCycle k (cellularChainComplexB k (id : X → X) (univ : Set X)) n z := by
    set A := liftedSkeletonLT (id : X → X) (univ : Set X) (n + 1)
    set B := liftedSkeletonLT (id : X → X) (univ : Set X) n
    have hBA : B ⊆ A := liftedSkeletonLT_subset_succ _ _ n
    have hmem : ∀ j x, (q j).toSingular x ∈ A := fun j x =>
      Simplex.toSingular_mem_skeletonLT T (q j) x
    have hxc := isCycle_sum_corestrict k A (fun j => (q j).toSingular) hmem c hz
    have hP : ∀ j, IsCycle k (relativeChainComplex k A B hBA) n
        (((toRelativeChainComplex k A B hBA).f n).hom
          (singularChainComplexB.ofSimplex k n (corestrict (q j).toSingular A (hmem j)))) := by
      intro j
      cases n with
      | zero => exact isCycle_zero k _
      | succ m =>
        refine isCycle_toRelativeChainComplex_ofSimplex k A B hBA m _ (hmem j) fun i x => ?_
        have h := Simplex.toSingular_mem_skeletonLT T ((q j).face i) x
        rwa [← (q j).toSingular_stdFace i x] at h
    have hy : (relativeHomology.fromAbsolute k A B hBA n).hom
        (cycleClass k (singularChainComplexB k A) n
          (∑ j, c j • singularChainComplexB.ofSimplex k n
            (corestrict (q j).toSingular A (hmem j)))) = z := by
      rw [relativeHomology.fromAbsolute_cycleClass k _ _ _ _ _ hxc, map_sum]
      simp only [map_smul]
      rw [cycleClass_sum k n Finset.univ _ fun j _ => (hP j).smul k n (c j), hz']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cycleClass_smul k n (c j) _ (hP j)]
      congr 1
      unfold cellClass
      rw [ballLift_comp_toClosedBall, relativeHomology.ofSimplex_of_mem k _ _ _ _ _ (hmem j)]
    rw [← hy]
    exact isCycle_fromAbsolute k (id : X → X) n _
  obtain ⟨w', hw'⟩ := (cycleClass_eq_zero_iff k n z hzc).1 h0
  obtain ⟨c₁, h₁⟩ := exists_basis_cellularChainComplex_id k (univ : Set X) (n + 1)
  obtain ⟨c₀, h₀⟩ := exists_basis_cellularChainComplex_id k (univ : Set X) n
  set b₁ := c₁.reindex Equiv.ulift with hb₁'
  set b₀ := c₀.reindex Equiv.ulift with hb₀'
  have hb₁ : ∀ s : T.Simplex (n + 1), b₁ s =
      cellClass k (id : X → X) (univ : Set X) (n + 1) (ballLift s.toSingular) := fun s => by
    rw [hb₁', Module.Basis.reindex_apply]
    exact h₁ _ _ fun x => (s.cellFun_coe x).symm
  have hb₀ : ∀ s : T.Simplex n, b₀ s =
      cellClass k (id : X → X) (univ : Set X) n (ballLift s.toSingular) := fun s => by
    rw [hb₀', Module.Basis.reindex_apply]
    exact h₀ _ _ fun x => (s.cellFun_coe x).symm
  let Φ := b₀.constr k a
  have hΦ : Φ ∘ₗ ((cellularChainComplexB k (id : X → X) (univ : Set X)).d (n + 1) n).hom = 0 := by
    refine b₁.ext fun s => ?_
    rw [LinearMap.comp_apply, hb₁, T.cellularChainComplexB_d_cellClass_ballLift k (id : X → X) s
      s.toSingular fun _ => rfl, map_sum, LinearMap.zero_apply]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (ha s)
    have hf : s.toSingular.comp (stdFace i) = (s.face i).toSingular :=
      ContinuousMap.ext fun x => s.toSingular_stdFace i x
    rw [map_zsmul, hf, ← hb₀, Module.Basis.constr_basis]
  have h := LinearMap.congr_fun hΦ w'
  rw [LinearMap.comp_apply, LinearMap.zero_apply, hw', hz', map_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ← hb₀, Module.Basis.constr_basis, smul_eq_mul]

/-- A simplicial 2-chain that pairs to zero with the coboundaries is a singular cycle. -/
theorem isCycle_sum_of_forall_coboundary (T : TriangulationB X) (c : T.Simplex 2 → k)
    (hc : ∀ m, ∑ q, c q * simplicialCoboundaryOne k T m q = 0) :
    IsCycle k (singularChainComplexB k X) 2
      (∑ q, c q • singularChainComplexB.ofSimplex k 2 q.toSingular) := by
  rw [isCycle_succ_iff k 1]
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ => ?_
  rw [map_sum, map_sum,
    ← hc fun e => ψ (singularChainComplexB.ofSimplex k 1 e.toSingular)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, map_smul, singularChainComplexB.d_ofSimplex, map_sum, smul_eq_mul,
    simplicialCoboundaryOne_apply]
  refine congrArg (c q * ·) (Finset.sum_congr rfl fun i _ => ?_)
  have hf : q.toSingular.comp (stdFace i) = (q.face i).toSingular :=
    ContinuousMap.ext fun x => q.toSingular_stdFace i x
  rw [map_zsmul, hf]

/-- The face of the image of a simplex is the image of the face. -/
theorem Simplex.map_face {Y : Type*} [TopologicalSpace Y] {T : TriangulationB X}
    {W : TriangulationB Y} (φ : Fin T.numVertices ↪o Fin W.numVertices)
    (hφ : ∀ s ∈ T.faces, s.map φ.toEmbedding ∈ W.faces) {d : ℕ} (s : T.Simplex (d + 1))
    (i : Fin (d + 2)) : (s.map φ hφ).face i = (s.face i).map φ hφ := by
  refine Subtype.ext ?_
  change (s.1.map φ.toEmbedding).erase ((s.map φ hφ).vertex i) =
    (s.1.erase (s.vertex i)).map φ.toEmbedding
  rw [Simplex.map_vertex, Finset.map_erase]
  rfl

namespace Cylinder

variable {k} {T : TriangulationB X} (Z : T.Cylinder)

/-- The restriction of cochains to the bottom end. -/
def bottomCochain (n : ℕ) : (Z.toTriangulationB.Simplex n → k) →ₗ[k] (T.Simplex n → k) :=
  LinearMap.funLeft k k fun q => q.map Z.bottom Z.bottom_mem

/-- The restriction of cochains to the top end. -/
def topCochain (n : ℕ) : (Z.toTriangulationB.Simplex n → k) →ₗ[k] (T.Simplex n → k) :=
  LinearMap.funLeft k k fun q => q.map Z.top Z.top_mem

/-- The bottom end as a map of `X`. -/
def bottomMap : C(X, X × unitInterval) := ⟨fun x => (x, 0), by fun_prop⟩

/-- The top end as a map of `X`. -/
def topMap : C(X, X × unitInterval) := ⟨fun x => (x, 1), by fun_prop⟩

/-- The two ends are homotopic. -/
theorem topMap_homotopic_bottomMap :
    (topMap (X := X)).Homotopic (bottomMap (X := X)) :=
  ContinuousMap.Homotopic.symm ⟨{
    toFun := fun p => (p.2, p.1)
    continuous_toFun := by fun_prop
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }⟩

/-- **The two ends of a cocycle are cohomologous.** -/
theorem sub_mem_range_simplicialCoboundaryOne {l : Z.toTriangulationB.Simplex 2 → k}
    (hl : simplicialCoboundaryTwo k Z.toTriangulationB l = 0) :
    Z.topCochain 2 l - Z.bottomCochain 2 l ∈ LinearMap.range (simplicialCoboundaryOne k T) := by
  classical
  by_contra hnot
  obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  let c : T.Simplex 2 → k := fun q => φ (Pi.single q 1)
  have hφc : ∀ v : T.Simplex 2 → k, φ v = ∑ q, c q * v q := fun v => by
    conv_lhs => rw [pi_eq_sum_univ v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    refine congrArg (· * v q) (congrArg φ ?_)
    funext q'
    rw [Pi.single_apply]
    simp only [eq_comm]
  have hx := isCycle_sum_of_forall_coboundary k T c fun m => by
    rw [← hφc]
    exact LinearMap.mem_ker.1 (LinearMap.le_ker_iff_map.2 hφ0 ⟨m, rfl⟩)
  set x := ∑ q, c q • singularChainComplexB.ofSimplex k 2 q.toSingular
  have himg : ∀ (i : C(X, X × unitInterval)) (σ : T.Simplex 2 → Z.toTriangulationB.Simplex 2),
      (∀ q p, (σ q).toSingular p = i (q.toSingular p)) →
      ((singularChainMap k i).f 2).hom x =
        ∑ q, c q • singularChainComplexB.ofSimplex k 2 (σ q).toSingular := by
    intro i σ h
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, singularChainComplexB.map_ofSimplex]
    congr 2
    exact ContinuousMap.ext fun p => (h q p).symm
  have htop := himg topMap (fun q => q.map Z.top Z.top_mem) Z.toSingular_top
  have hbot := himg bottomMap (fun q => q.map Z.bottom Z.bottom_mem) Z.toSingular_bottom
  have hcl : cycleClass k (singularChainComplexB k (X × unitInterval)) 2
        (((singularChainMap k (topMap (X := X))).f 2).hom x) =
      cycleClass k (singularChainComplexB k (X × unitInterval)) 2
        (((singularChainMap k (bottomMap (X := X))).f 2).hom x) := by
    rw [← homologyMap_cycleClass k _ 2 x hx, ← homologyMap_cycleClass k _ 2 x hx]
    exact congrArg (fun f => f.hom (cycleClass k (singularChainComplexB k X) 2 x))
      (singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of k (ULift.{0} k)) 2
        (f := TopCat.ofHom topMap) (g := TopCat.ofHom bottomMap) topMap_homotopic_bottomMap)
  obtain ⟨w, hw⟩ := (cycleClass_eq_cycleClass_iff k 2 _ _ (isCycle_map k _ 2 x hx)
    (isCycle_map k _ 2 x hx)).1 hcl
  have h0 := sum_mul_eq_zero_of_singular_boundary k Z.toTriangulationB
    (Sum.elim (fun q : T.Simplex 2 => q.map Z.top Z.top_mem)
      fun q : T.Simplex 2 => q.map Z.bottom Z.bottom_mem)
    (Sum.elim c fun q => -c q) w (by
      rw [hw, htop, hbot, Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      simp [neg_smul]) l fun s => by
        rw [← simplicialCoboundaryTwo_apply]
        exact congrFun hl s
  refine hφ ?_
  rw [map_sub, hφc, hφc, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simpa [topCochain, bottomCochain, Fintype.sum_sum_type] using h0

/-- **Every cocycle of `T` extends from the bottom end.** -/
theorem exists_cocycle_bottomCochain {β : T.Simplex 2 → k}
    (hβ : simplicialCoboundaryTwo k T β = 0) :
    ∃ l, simplicialCoboundaryTwo k Z.toTriangulationB l = 0 ∧ Z.bottomCochain 2 l = β := by
  classical
  suffices h : β ∈ (LinearMap.ker (simplicialCoboundaryTwo k Z.toTriangulationB)).map
      (Z.bottomCochain 2) by
    obtain ⟨l, hl, hlβ⟩ := h
    exact ⟨l, hl, hlβ⟩
  by_contra hnot
  obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  let c : T.Simplex 2 → k := fun q => φ (Pi.single q 1)
  have hφc : ∀ v : T.Simplex 2 → k, φ v = ∑ q, c q * v q := fun v => by
    conv_lhs => rw [pi_eq_sum_univ v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    refine congrArg (· * v q) (congrArg φ ?_)
    funext q'
    rw [Pi.single_apply]
    simp only [eq_comm]
  have hann : φ ∘ₗ Z.bottomCochain 2 ∈
      (LinearMap.ker (simplicialCoboundaryTwo k Z.toTriangulationB)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro l hl
    exact LinearMap.mem_ker.1 (LinearMap.le_ker_iff_map.2 hφ0 ⟨l, hl, rfl⟩)
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hann
  obtain ⟨μ, hμ⟩ := hann
  let d : Z.toTriangulationB.Simplex 3 → k := fun s => μ (Pi.single s 1)
  have hμd : ∀ v : Z.toTriangulationB.Simplex 3 → k, μ v = ∑ s, d s * v s := fun v => by
    conv_lhs => rw [pi_eq_sum_univ v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    refine congrArg (· * v q) (congrArg μ ?_)
    funext q'
    rw [Pi.single_apply]
    simp only [eq_comm]
  let pr : C(X × unitInterval, X) := ⟨Prod.fst, continuous_fst⟩
  let W := ∑ s, d s • singularChainComplexB.ofSimplex k 3 s.toSingular
  have hW : ((singularChainComplexB k (X × unitInterval)).d 3 2).hom W =
      ∑ q : T.Simplex 2,
        c q • singularChainComplexB.ofSimplex k 2 (q.map Z.bottom Z.bottom_mem).toSingular := by
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ => ?_)
    rw [map_sub, sub_eq_zero]
    let a : Z.toTriangulationB.Simplex 2 → k :=
      fun q => ψ (singularChainComplexB.ofSimplex k 2 q.toSingular)
    have h := LinearMap.congr_fun hμ a
    rw [LinearMap.dualMap_apply, LinearMap.comp_apply, hμd, hφc] at h
    simp only [W, map_sum, map_smul, smul_eq_mul]
    refine ((Finset.sum_congr rfl fun s _ => ?_).trans h).trans
      (Finset.sum_congr rfl fun q _ => rfl)
    rw [singularChainComplexB.d_ofSimplex, map_sum, simplicialCoboundaryTwo_apply]
    refine congrArg (d s * ·) (Finset.sum_congr rfl fun i _ => ?_)
    have hf : s.toSingular.comp (stdFace i) = (s.face i).toSingular :=
      ContinuousMap.ext fun x => s.toSingular_stdFace i x
    rw [map_zsmul, hf]
  have hcomm := congrArg (fun f => f.hom W) ((singularChainMap k pr).comm 3 2)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm
  have h0 := sum_mul_eq_zero_of_singular_boundary k T (fun q => q) c
    (((singularChainMap k pr).f 3).hom W) (by
      rw [hcomm, hW, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, singularChainComplexB.map_ofSimplex]
      congr 2
      refine ContinuousMap.ext fun p => ?_
      exact congrArg Prod.fst (Z.toSingular_bottom q p)) β fun s => by
        rw [← simplicialCoboundaryTwo_apply]
        exact congrFun hβ s
  exact hφ ((hφc β).trans h0)

/-- **Cohomologous cocycles are the ends of a cocycle of the cylinder.** -/
theorem exists_cocycle_of_ends {γ β : T.Simplex 2 → k}
    (hβ : simplicialCoboundaryTwo k T β = 0)
    (h : γ - β ∈ LinearMap.range (simplicialCoboundaryOne k T)) :
    ∃ l, simplicialCoboundaryTwo k Z.toTriangulationB l = 0 ∧ Z.topCochain 2 l = γ ∧
      Z.bottomCochain 2 l = β := by
  classical
  obtain ⟨l, hl, hlb⟩ := Z.exists_cocycle_bottomCochain hβ
  obtain ⟨m₁, hm₁⟩ := Z.sub_mem_range_simplicialCoboundaryOne hl
  obtain ⟨m, hm⟩ := h
  let j : T.Simplex 1 → Z.toTriangulationB.Simplex 1 := fun e => e.map Z.top Z.top_mem
  have hj : Function.Injective j := fun e e' he =>
    Subtype.ext (Finset.map_injective _ (congrArg Subtype.val he))
  let M := Function.extend j (m - m₁) 0
  refine ⟨l + simplicialCoboundaryOne k Z.toTriangulationB M,
    by rw [map_add, hl, simplicialCoboundaryTwo_comp_one, add_zero], ?_, ?_⟩
  · have hc : Z.topCochain 2 (simplicialCoboundaryOne k Z.toTriangulationB M) =
        simplicialCoboundaryOne k T (m - m₁) := funext fun q => by
      simp only [topCochain, LinearMap.funLeft_apply, simplicialCoboundaryOne_apply,
        Simplex.map_face]
      exact Finset.sum_congr rfl fun i _ => congrArg _ (hj.extend_apply _ _ _)
    rw [map_add, hc, map_sub, hm, hm₁, hlb]
    abel
  · have hc : Z.bottomCochain 2 (simplicialCoboundaryOne k Z.toTriangulationB M) = 0 :=
      funext fun q => by
        simp only [bottomCochain, LinearMap.funLeft_apply, simplicialCoboundaryOne_apply,
          Simplex.map_face]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hnone : ¬ ∃ e, j e = (q.face i).map Z.bottom Z.bottom_mem := by
          rintro ⟨e, he⟩
          have := Z.toSingular_top e stdSimplex.barycenter
          rw [show e.map Z.top Z.top_mem = _ from he, Z.toSingular_bottom] at this
          exact zero_ne_one (congrArg Prod.snd this)
        simp only [M]
        rw [Function.extend_apply' _ _ _ hnone, Pi.zero_apply, smul_zero]
    rw [map_add, hc, hlb, add_zero]

end Cylinder

end TriangulationB
