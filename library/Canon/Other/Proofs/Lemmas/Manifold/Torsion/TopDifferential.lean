import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CellGenerator
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoverAtlas
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LinkingVector
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.ManifoldDimension

/-!
# The image of the dual of the top cellular differential of an oriented 3-manifold

In the maximal abelian covering the degree at a point over an open 3-cell is a function on the
cellular 3-chains, and nearby points have degrees differing by a linking vector paired with the
boundary. As the covering is connected, the transposed differential has the kernel of an oriented
coefficient sum in its image, and is onto when the boundary is not empty.

## Main results

* `CellularChainComplex.range_differential_two`: the image, in both cases.
-/

noncomputable section

open Set Topology Matrix MonoidAlgebra Filter

namespace Canon

open MaximalAbelianCover (deckMap)

/-- On a preconnected space a transitive relation on a dense set that relates the points near
each point relates all of them. -/
theorem rel_of_forall_nhds {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] {U : Set T}
    (hU : Dense U) {R : T → T → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hloc : ∀ p, ∃ A ∈ 𝓝 p, ∀ a ∈ A ∩ U, ∀ b ∈ A ∩ U, R a b) {a b : T} (ha : a ∈ U) (hb : b ∈ U) :
    R a b := by
  let S : Set T := {p | ∃ A ∈ 𝓝 p, ∀ q ∈ A ∩ U, R a q}
  have hopen : IsOpen S := isOpen_iff_mem_nhds.2 fun p ⟨A, hA, hq⟩ ↦
    mem_of_superset (interior_mem_nhds.2 hA) fun q hq' ↦ ⟨A, mem_interior_iff_mem_nhds.1 hq', hq⟩
  have hclosed : IsClosed S := isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun p hp ↦ by
    obtain ⟨A, hA, hAR⟩ := hloc p
    refine mem_of_superset (interior_mem_nhds.2 hA) fun q hq ↦ ?_
    rintro ⟨B, hB, hBR⟩
    obtain ⟨r, ⟨hrA, hrB⟩, hrU⟩ := hU.exists_mem_open (isOpen_interior.inter isOpen_interior)
      ⟨q, hq, mem_interior_iff_mem_nhds.2 hB⟩ |>.imp fun r h ↦ (⟨h.2, h.1⟩ : _ ∧ _)
    exact hp ⟨A, hA, fun s hs ↦ htrans a r s (hBR r ⟨interior_subset hrB, hrU⟩)
      (hAR r ⟨interior_subset hrA, hrU⟩ s hs)⟩
  obtain ⟨A, hA, hAR⟩ := hloc a
  have hself : a ∈ A ∩ U := ⟨mem_of_mem_nhds hA, ha⟩
  have huniv : S = univ := IsClopen.eq_univ (⟨hclosed, hopen⟩ : IsClopen S)
    ⟨a, A, hA, fun q hq ↦ hAR a hself q hq⟩
  obtain ⟨B, hB, hBR⟩ := (huniv ▸ mem_univ b : b ∈ S)
  exact hBR b ⟨mem_of_mem_nhds hB, hb⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] {x : X} {P : MaximalAbelianCover X x}

namespace CellularChainComplex

variable (K : CellularChainComplex P)

omit [RelCWComplex.Finite (univ : Set X)] in
/-- The chain of a cellular chain is a cycle away from the preimage of the open cells. -/
theorem isCycleAway_liftedChain {n : ℕ} {Y : Set P.Total}
    (hY : Disjoint Y (P.skeletonPreimage (n + 1))) (v : K.complex.Chains (n + 1)) :
    IsCycleAway Y (K.liftedChain (n + 1) v) := by
  obtain ⟨w, hw, hd⟩ := K.exists_d_liftedChain_sub_mem v
  refine isCycleAway_succ.2 (chainsWithin_mono (disjoint_left.1 hY.symm) ?_)
  have := add_mem (add_mem (chainsWithin_mono (preimage_mono (RelCWComplex.skeletonLT_mono
    (Nat.cast_le.2 n.le_succ))) hd) (K.liftedChain_mem (K.complex.d n v)))
    (singularBoundary_mem_chainsWithin hw)
  rwa [sub_right_comm, sub_add_cancel, sub_add_cancel] at this

omit [RelCWComplex.Finite (univ : Set X)] in
/-- The chain of a translated cellular chain is the translated chain. -/
theorem liftedChain_of_smul {n : ℕ} (g : Abelianization (FundamentalGroup X x))
    (v : K.complex.Chains n) : K.liftedChain n (MonoidAlgebra.of ℤ _ g • v) =
      pushChain (deckMap P g) n (K.liftedChain n v) := by
  rw [K.liftedChain_eq_combinedChain, K.combinedChain_smul, MonoidAlgebra.of_apply,
    P.chainAction_single, one_zsmul, ← K.liftedChain_eq_combinedChain]

variable {𝒜 : Set (OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))}
  (h𝒜 : ∀ e ∈ 𝒜, ∀ e' ∈ 𝒜, ∀ y ∈ e.source ∩ e'.source,
    IsOrientationPreservingAt (e' ∘ e.symm) (e y))

/-- Two points of the covering are related when the difference of their degrees on cellular
chains is the pairing of a vector with the boundary. -/
def IsLinked (D : P.Total → K.complex.Chains 3 → ℤ) (y y' : P.Total) : Prop :=
  ∃ u : Fin (K.complex.rank 2) → MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)),
    ∀ v : K.complex.Chains 3, (u ⬝ᵥ (K.complex.differential 2 *ᵥ v)).coeff 1 = D y v - D y' v

/-- The degree on cellular chains at a point of the covering, in the lifted charts. -/
def cellDegree (𝒜 : Set (OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))) (y : P.Total)
    (v : K.complex.Chains 3) : ℤ :=
  atlasDegree (P.liftedCharts 𝒜) y (K.liftedChain 3 v)

include h𝒜

omit [RelCWComplex.Finite (univ : Set X)] in
/-- The degree on cellular chains is additive at points over open cells in charts. -/
theorem cellDegree_add {y : P.Total} (hy : y ∉ P.skeletonPreimage 3)
    {e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3))} (he : e ∈ 𝒜)
    (hye : P.proj y ∈ e.source) (v v' : K.complex.Chains 3) :
    K.cellDegree 𝒜 y (v + v') = K.cellDegree 𝒜 y v + K.cellDegree 𝒜 y v' := by
  have := P.t2Space_total
  obtain ⟨e', he', hye'⟩ := P.exists_mem_liftedCharts he hye
  have hd : Disjoint ({y} : Set P.Total) (P.skeletonPreimage (2 + 1)) :=
    disjoint_singleton_left.2 hy
  rw [cellDegree, map_add]
  exact atlasDegree_add (P.changesPreserveOrientation_liftedCharts h𝒜) he' hye'
    (K.isCycleAway_liftedChain hd v) (K.isCycleAway_liftedChain hd v')

/-- At the centre of a lifted 3-cell the degree reads one coefficient up to a sign. -/
theorem exists_cellDegree_center
    (htop : (RelCWComplex.skeletonLT (univ : Set X) (3 + 1 : ℕ) : Set X) = univ)
    (j : Fin (K.complex.rank 3)) {e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ 𝒜) (hje : cellCenter 3 (K.order 3 j) ∈ e.source) :
    ∃ ε : ℤˣ, ∀ v : K.complex.Chains 3,
      K.cellDegree 𝒜 (K.lift 3 j).center v = ε * (v j).coeff 1 := by
  classical
  have := P.t2Space_total
  have hA := P.changesPreserveOrientation_liftedCharts h𝒜
  set c := (K.lift 3 j).center
  have hpc : P.proj c = cellCenter 3 (K.order 3 j) := (K.lift 3 j).proj_map _
  have hc : c ∉ P.skeletonPreimage 3 := fun h ↦
    cellCenter_notMem_skeletonLT (K.order 3 j) (hpc ▸ h)
  have hd : Disjoint ({c} : Set P.Total) (P.skeletonPreimage (2 + 1)) :=
    disjoint_singleton_left.2 hc
  obtain ⟨e', he', hce⟩ := P.exists_mem_liftedCharts he (hpc ▸ hje)
  let σ : singularChains P.Total 3 := SingularSimplex.toChain (K.lift 3 j).simplex
  have hbase : ∀ k (g : Abelianization (FundamentalGroup X x)) (m : ℤ),
      K.liftedChain 3 (Pi.single k (MonoidAlgebra.single g m)) = (m * (K.orientation 3 k : ℤ)) •
        pushChain (deckMap P g) 3 (SingularSimplex.toChain (K.lift 3 k).simplex) := fun k g m ↦ by
    rw [K.liftedChain_eq_combinedChain, combinedChain_apply,
      Finset.sum_eq_single k (fun l _ hl ↦ by rw [Pi.single_eq_of_ne hl, map_zero]; rfl) (by simp),
      Pi.single_eq_same, P.chainAction_single, map_zsmul, smul_smul]
  have hσ : IsCycleAway {c} σ := by
    have h1 := K.isCycleAway_liftedChain hd (Pi.single j (MonoidAlgebra.single 1
      (K.orientation 3 j : ℤ)))
    rw [hbase, Int.units_coe_mul_self, one_zsmul,
      show deckMap P 1 = ContinuousMap.id _ from ContinuousMap.ext fun p ↦ one_smul _ p,
      pushChain_id] at h1
    exact h1
  have hunit := natAbs_atlasDegree_eq_one hA he' hce hσ
    fun z hz ↦ (K.lift 3 j).exists_isNullAway_sub_zsmul htop hz
  refine ⟨K.orientation 3 j * (Int.isUnit_iff_natAbs_eq.2 hunit).unit, fun v ↦ ?_⟩
  have hsingle : ∀ k g m, K.cellDegree 𝒜 c (Pi.single k (MonoidAlgebra.single g m)) =
      ((K.orientation 3 j * (Int.isUnit_iff_natAbs_eq.2 hunit).unit : ℤˣ) : ℤ) *
        ((Pi.single k (MonoidAlgebra.single g m) : K.complex.Chains 3) j).coeff 1 := by
    intro k g m
    rw [cellDegree, hbase]
    by_cases hkg : k = j ∧ g = 1
    · obtain ⟨rfl, rfl⟩ := hkg
      rw [show deckMap P 1 = ContinuousMap.id _ from ContinuousMap.ext fun p ↦ one_smul _ p,
        pushChain_id, atlasDegree_zsmul hA he' hce hσ, Pi.single_eq_same,
        MonoidAlgebra.coeff_single, Finsupp.single_eq_same, Units.val_mul, IsUnit.unit_spec]
      ring
    · have hnull : IsNullAway {c} ((m * (K.orientation 3 k : ℤ)) •
          pushChain (deckMap P g) 3 (SingularSimplex.toChain (K.lift 3 k).simplex)) := by
        refine isNullAway_of_mem (zsmul_mem ?_ _)
        rw [pushChain_toChain]
        refine toChain_mem_chainsOf ?_
        rintro _ ⟨t, rfl⟩ (ht : g • (K.lift 3 k).map (simplexToCube 3 t) = c)
        exact hkg (P.eq_of_smul_map_eq_center (K.order 3).injective (fun i ↦ K.lift 3 i)
          (h₀ := 1) (ht.trans (one_smul _ c).symm))
      rw [atlasDegree_eq_zero_of_isNullAway hA he' hce hnull]
      by_cases hk : k = j
      · subst hk
        rw [Pi.single_eq_same, MonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne (fun h ↦ hkg ⟨rfl, h.symm⟩), mul_zero]
      · rw [Pi.single_eq_of_ne (Ne.symm hk)]
        simp
  let D : K.complex.Chains 3 →+ ℤ :=
    AddMonoidHom.mk' (K.cellDegree 𝒜 c) (K.cellDegree_add h𝒜 hc he (hpc ▸ hje))
  let R : K.complex.Chains 3 →+ ℤ := AddMonoidHom.mk' (fun v ↦
      ((K.orientation 3 j * (Int.isUnit_iff_natAbs_eq.2 hunit).unit : ℤˣ) : ℤ) * (v j).coeff 1)
    fun v w ↦ by simp [mul_add]
  show D v = R v
  rw [← Finset.univ_sum_single v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  induction v k using MonoidAlgebra.induction_linear with
  | zero => rw [Pi.single_zero, map_zero, map_zero]
  | add a b ha hb => rw [Pi.single_add, map_add, map_add, ha, hb]
  | single g m => exact hsingle k g m

omit [RelCWComplex.Finite (univ : Set X)] in
/-- The degree at a translate reads the translated chain. -/
theorem cellDegree_smul {y : P.Total} (hy : y ∉ P.skeletonPreimage 3)
    {e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3))} (he : e ∈ 𝒜)
    (hye : P.proj y ∈ e.source) (g : Abelianization (FundamentalGroup X x))
    (v : K.complex.Chains 3) :
    K.cellDegree 𝒜 (g • y) v = K.cellDegree 𝒜 y (MonoidAlgebra.of ℤ _ g⁻¹ • v) := by
  have := P.t2Space_total
  obtain ⟨e', he', hye'⟩ := P.exists_mem_liftedCharts he hye
  have h := atlasDegree_pushChain (P.changesPreserveOrientation_liftedCharts h𝒜) he' hye'
    (P.deckHomeomorph g) (fun f hf ↦ P.symm_trans_mem_liftedCharts g hf)
    (K.isCycleAway_liftedChain (n := 2) (disjoint_singleton_left.2 hy)
      (MonoidAlgebra.of ℤ _ g⁻¹ • v))
  rw [show ((P.deckHomeomorph g : P.Total ≃ₜ P.Total) : C(P.Total, P.Total)) = deckMap P g from rfl,
    ← K.liftedChain_of_smul, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at h
  exact h

/-- Near every point of the covering the points over open cells are linked. -/
theorem exists_nhds_isLinked
    (hcov : ∀ p ∈ manifoldInterior 3 X, ∃ e ∈ 𝒜, p ∈ e.source)
    (hM : IsTopologicalManifoldWithBoundary 3 X) (p : P.Total) :
    ∃ A ∈ 𝓝 p, (∀ y ∈ A ∩ (P.skeletonPreimage 3)ᶜ, ∀ y' ∈ A ∩ (P.skeletonPreimage 3)ᶜ,
        K.IsLinked (K.cellDegree 𝒜) y y') ∧
      (P.proj p ∈ manifoldBoundary 3 X → ∀ y ∈ A ∩ (P.skeletonPreimage 3)ᶜ,
        ∃ u : Fin (K.complex.rank 2) → MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)),
          ∀ v : K.complex.Chains 3,
            (u ⬝ᵥ (K.complex.differential 2 *ᵥ v)).coeff 1 = K.cellDegree 𝒜 y v) := by
  have := P.t2Space_total
  have hA := P.changesPreserveOrientation_liftedCharts h𝒜
  have hchart : ∀ y : P.Total, y ∉ P.skeletonPreimage 3 →
      ∃ e' ∈ P.liftedCharts 𝒜, y ∈ e'.source := fun y hy ↦ by
    obtain ⟨e, he, hye⟩ := hcov _ (compl_skeletonLT_subset_manifoldInterior hM
      (show P.proj y ∈ (RelCWComplex.skeletonLT (univ : Set X) (3 : ℕ) : Set X)ᶜ from hy))
    exact P.exists_mem_liftedCharts he hye
  by_cases hp : P.proj p ∈ manifoldInterior 3 X
  · obtain ⟨e, he, hpe⟩ := hcov _ hp
    obtain ⟨e', he', hpe'⟩ := P.exists_mem_liftedCharts he hpe
    obtain ⟨A, hAc, hAn, hAs, -, hex, hconst⟩ :=
      exists_nhds_atlasDegree_eq hA he' hpe' Filter.univ_mem
    refine ⟨A, hAn, fun y hy y' hy' ↦ ?_, fun hb ↦ absurd hp hb⟩
    obtain ⟨u, hu⟩ := K.exists_dotProduct_coeff_eq (Y := {y, y'}) hAc
      (insert_subset_iff.2 ⟨hy.1, singleton_subset_iff.2 hy'.1⟩)
      (disjoint_insert_left.2 ⟨hy.2, disjoint_singleton_left.2 hy'.2⟩)
      (fun s hs ↦ hex 1 (by norm_num) s hs)
      (fun z ↦ atlasDegree (P.liftedCharts 𝒜) y z - atlasDegree (P.liftedCharts 𝒜) y' z)
      (fun z z' hz hz' ↦ by
        have hs : ({y} : Set P.Total) ⊆ {y, y'} := singleton_subset_iff.2 (mem_insert _ _)
        have hs' : ({y'} : Set P.Total) ⊆ {y, y'} := subset_insert _ _
        rw [atlasDegree_add hA he' (hAs hy.1) (hz.mono hs) (hz'.mono hs),
          atlasDegree_add hA he' (hAs hy'.1) (hz.mono hs') (hz'.mono hs')]
        ring)
      (fun z hz ↦ sub_eq_zero.2 (hconst z hz y hy.1 y' hy'.1))
      (fun z hz ↦ by
        rw [atlasDegree_eq_zero_of_isNullAway hA he' (hAs hy.1) (isNullAway_of_mem
            (chainsWithin_mono (compl_subset_compl.2
              (singleton_subset_iff.2 (mem_insert _ _))) hz)),
          atlasDegree_eq_zero_of_isNullAway hA he' (hAs hy'.1) (isNullAway_of_mem
            (chainsWithin_mono (compl_subset_compl.2 (subset_insert _ _)) hz)), sub_self])
    exact ⟨u, hu⟩
  · obtain ⟨h, hph⟩ := hM.exists_chart (P.proj p)
    obtain ⟨s, hps, hs⟩ := P.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph p
    obtain ⟨A, hAc, hAn, hex⟩ := exists_nhds_isNullAway_of_mem_manifoldBoundary (m := 2)
      (s.trans h) ⟨hps, show s p ∈ h.source from hs ▸ hph⟩
      (fun hi ↦ hp (P.mem_manifoldInterior_iff.1 hi))
    have key : ∀ y ∈ A ∩ (P.skeletonPreimage 3)ᶜ,
        ∃ u : Fin (K.complex.rank 2) → MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)),
          ∀ v : K.complex.Chains 3,
            (u ⬝ᵥ (K.complex.differential 2 *ᵥ v)).coeff 1 = K.cellDegree 𝒜 y v := by
      intro y hy
      obtain ⟨e', he', hye'⟩ := hchart y hy.2
      exact K.exists_dotProduct_coeff_eq (Y := {y}) hAc (singleton_subset_iff.2 hy.1)
        (disjoint_singleton_left.2 hy.2) (fun s hs ↦ hex 1 s hs)
        (fun z ↦ atlasDegree (P.liftedCharts 𝒜) y z)
        (fun z z' hz hz' ↦ atlasDegree_add hA he' hye' hz hz')
        (fun z hz ↦ atlasDegree_eq_zero_of_isNullAway hA he' hye'
          ((hex 2 z hz).mono (singleton_subset_iff.2 hy.1)))
        (fun z hz ↦ atlasDegree_eq_zero_of_isNullAway hA he' hye' (isNullAway_of_mem hz))
    refine ⟨A, hAn, fun y hy y' hy' ↦ ?_, fun _ ↦ key⟩
    obtain ⟨u, hu⟩ := key y hy
    obtain ⟨u', hu'⟩ := key y' hy'
    exact ⟨u - u', fun v ↦ by simp [sub_dotProduct, hu, hu']⟩

/-- All points over open cells are linked, and if the boundary is not empty the degree at each is
itself the pairing of a vector with the boundary. -/
theorem isLinked_of_notMem
    (hcov : ∀ p ∈ manifoldInterior 3 X, ∃ e ∈ 𝒜, p ∈ e.source)
    (hM : IsTopologicalManifoldWithBoundary 3 X) {y y' : P.Total}
    (hy : y ∉ P.skeletonPreimage 3) (hy' : y' ∉ P.skeletonPreimage 3) :
    K.IsLinked (K.cellDegree 𝒜) y y' ∧ ((manifoldBoundary 3 X).Nonempty →
      ∃ u : Fin (K.complex.rank 2) → MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)),
        ∀ v : K.complex.Chains 3,
          (u ⬝ᵥ (K.complex.differential 2 *ᵥ v)).coeff 1 = K.cellDegree 𝒜 y v) := by
  have := P.pathConnected
  have hU : Dense (P.skeletonPreimage 3)ᶜ := (dense_compl_skeletonLT (n := 3) hM).preimage
    P.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph.isOpenMap
  have hall : ∀ {a b : P.Total}, a ∉ P.skeletonPreimage 3 → b ∉ P.skeletonPreimage 3 →
      K.IsLinked (K.cellDegree 𝒜) a b := fun {a b} ha hb ↦ by
    refine rel_of_forall_nhds hU (R := K.IsLinked (K.cellDegree 𝒜)) ?_
      (fun p ↦ (K.exists_nhds_isLinked h𝒜 hcov hM p).imp fun A h ↦ ⟨h.1, h.2.1⟩) ha hb
    rintro a b c ⟨u, hu⟩ ⟨u', hu'⟩
    exact ⟨u + u', fun v ↦ by simp [add_dotProduct, hu v, hu' v]⟩
  refine ⟨hall hy hy', fun ⟨b, hb⟩ ↦ ?_⟩
  obtain ⟨p, rfl⟩ := P.isQuotientCoveringMap.surjective b
  obtain ⟨A, hA, -, hzero⟩ := K.exists_nhds_isLinked h𝒜 hcov hM p
  obtain ⟨q, hq⟩ := hU.inter_nhds_nonempty hA |>.imp fun q h ↦
    (⟨h.2, h.1⟩ : q ∈ A ∧ q ∈ (P.skeletonPreimage 3)ᶜ)
  obtain ⟨u, hu⟩ := hzero hb q hq
  obtain ⟨u', hu'⟩ := hall hy hq.2
  exact ⟨u + u', fun v ↦ by simp [add_dotProduct, hu v, hu' v]⟩

omit h𝒜

omit [RelCWComplex.Finite (univ : Set X)] in
/-- The coefficient at one of a pairing determines the vector. -/
theorem mem_range_of_forall_coeff {w : Fin (K.complex.rank 3) →
      MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))}
    (h : ∃ u : Fin (K.complex.rank 2) → MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)),
      ∀ v : K.complex.Chains 3,
        (u ⬝ᵥ (K.complex.differential 2 *ᵥ v)).coeff 1 = (w ⬝ᵥ v).coeff 1) :
    w ∈ LinearMap.range (K.complex.differential 2)ᵀ.mulVecLin := by
  classical
  obtain ⟨u, hu⟩ := h
  refine ⟨u, funext fun k ↦ MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)⟩
  have := hu (Pi.single k (MonoidAlgebra.single g⁻¹ 1))
  rw [dotProduct_mulVec, dotProduct_single, dotProduct_single,
    MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_mul_single_apply] at this
  simpa [mulVec_transpose] using this

/-- For a closed oriented 3-manifold the transposed top differential reaches every vector whose
oriented coefficient sum vanishes, and with boundary it is onto. -/
theorem range_differential_two (hM : IsTopologicalManifoldWithBoundary 3 X)
    (ho : IsOrientableManifold 3 X) :
    (∃ w : Fin (K.complex.rank 3) → ℤˣ, ∀ v : Fin (K.complex.rank 3) →
        MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)),
      ∑ i, (w i : ℤ) * MonoidAlgebra.lift ℤ ℤ (Abelianization (FundamentalGroup X x)) 1 (v i) = 0 →
        v ∈ range (K.complex.differential 2)ᵀ.mulVecLin) ∧
    ((manifoldBoundary 3 X).Nonempty →
      Function.Surjective (K.complex.differential 2)ᵀ.mulVecLin) := by
  classical
  obtain ⟨-, 𝒜, hcov, h𝒜⟩ := ho
  have htop := skeletonLT_succ_eq_univ (n := 3) hM
  have hpc : ∀ j, P.proj (K.lift 3 j).center = cellCenter 3 (K.order 3 j) := fun j ↦
    (K.lift 3 j).proj_map _
  have hc : ∀ j, (K.lift 3 j).center ∉ P.skeletonPreimage 3 := fun j h ↦
    cellCenter_notMem_skeletonLT (K.order 3 j) (hpc j ▸ h)
  choose e he hje using fun j ↦ hcov (cellCenter 3 (K.order 3 j))
    (compl_skeletonLT_subset_manifoldInterior hM (cellCenter_notMem_skeletonLT (K.order 3 j)))
  choose ε hε using fun j ↦ K.exists_cellDegree_center h𝒜 htop j (he j) (hje j)
  set V := LinearMap.range (K.complex.differential 2)ᵀ.mulVecLin
  let b : Fin (K.complex.rank 3) → Fin (K.complex.rank 3) →
      MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) := fun j ↦
    Pi.single j (MonoidAlgebra.single 1 (ε j : ℤ))
  have hb : ∀ j (v : K.complex.Chains 3),
      (b j ⬝ᵥ v).coeff 1 = K.cellDegree 𝒜 (K.lift 3 j).center v := fun j v ↦ by
    simp [b, single_dotProduct, hε, MonoidAlgebra.coeff_single_mul_apply]
  refine ⟨⟨ε, fun v hv ↦ ?_⟩, fun hbd ↦ ?_⟩
  · -- differences of the centres
    have hdiff : ∀ i j, b i - b j ∈ V := fun i j ↦ K.mem_range_of_forall_coeff <| by
      obtain ⟨u, hu⟩ := (K.isLinked_of_notMem h𝒜 hcov hM (hc i) (hc j)).1
      exact ⟨u, fun v ↦ by rw [hu v, sub_dotProduct]; simp [hb]⟩
    -- the translates of one centre
    have haug : ∀ j (a : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))),
        (a - MonoidAlgebra.single 1 (MonoidAlgebra.lift ℤ ℤ
          (Abelianization (FundamentalGroup X x)) 1 a)) • b j ∈ V := by
      intro j a
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a a' ha ha' =>
        rw [map_add, MonoidAlgebra.single_add, add_sub_add_comm, add_smul]
        exact V.add_mem ha ha'
      | single g m =>
        have hg : (MonoidAlgebra.of ℤ _ g - 1) • b j ∈ V := K.mem_range_of_forall_coeff <| by
          have hsk : (g⁻¹ • (K.lift 3 j).center) ∉ P.skeletonPreimage 3 := fun h ↦ hc j (by
            simpa [MaximalAbelianCover.skeletonPreimage, P.isQuotientCoveringMap.map_smul] using h)
          obtain ⟨u, hu⟩ := (K.isLinked_of_notMem h𝒜 hcov hM hsk (hc j)).1
          refine ⟨u, fun v ↦ ?_⟩
          rw [hu v, K.cellDegree_smul h𝒜 (hc j) (he j) (hpc j ▸ hje j), ← hb, ← hb, inv_inv,
            sub_smul, one_smul, sub_dotProduct, smul_dotProduct, dotProduct_smul]
          simp
        have := V.smul_mem (MonoidAlgebra.single 1 m) hg
        rw [smul_smul, mul_sub, mul_one, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single,
          one_mul, mul_one] at this
        rwa [MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]
    show v ∈ V
    set a : Fin (K.complex.rank 3) → ℤ := fun i ↦
      MonoidAlgebra.lift ℤ ℤ (Abelianization (FundamentalGroup X x)) 1 (v i)
    have hvb : ∀ i, Pi.single i (v i) = ((v i - MonoidAlgebra.single 1 (a i)) *
        MonoidAlgebra.single 1 (ε i : ℤ)) • b i + ((ε i : ℤ) * a i) • b i := fun i ↦ by
      refine funext fun k ↦ ?_
      rcases eq_or_ne k i with rfl | hk
      · simp [b, sub_mul, mul_assoc, MonoidAlgebra.single_mul_single, Int.units_coe_mul_self,
          mul_comm (ε k : ℤ), ← MonoidAlgebra.one_def,
          MonoidAlgebra.intCast_def]
      · simp [b, hk]
    rw [← Finset.univ_sum_single v, Finset.sum_congr rfl fun i _ ↦ hvb i, Finset.sum_add_distrib]
    refine V.add_mem (V.sum_mem fun i _ ↦ ?_) ?_
    · rw [mul_comm, mul_smul]
      exact V.smul_mem _ (haug i (v i))
    · rcases isEmpty_or_nonempty (Fin (K.complex.rank 3)) with h | ⟨⟨j⟩⟩
      · simp
      have : ∑ i, ((ε i : ℤ) * a i) • b i = ∑ i, ((ε i : ℤ) * a i) • (b i - b j) := by
        rw [Finset.sum_congr rfl fun i _ ↦ smul_sub ((ε i : ℤ) * a i) (b i) (b j),
          Finset.sum_sub_distrib, ← Finset.sum_smul, hv, zero_smul, sub_zero]
      rw [this]
      exact V.sum_mem fun i _ ↦ zsmul_mem (hdiff i j) _
  · have hmem : ∀ j, b j ∈ V := fun j ↦ K.mem_range_of_forall_coeff <| by
      obtain ⟨u, hu⟩ := (K.isLinked_of_notMem h𝒜 hcov hM (hc j) (hc j)).2 hbd
      exact ⟨u, fun v ↦ by rw [hu v, hb]⟩
    intro v
    show v ∈ V
    rw [← Finset.univ_sum_single v]
    refine V.sum_mem fun i _ ↦ ?_
    have := V.smul_mem (v i * MonoidAlgebra.single 1 (ε i : ℤ)) (hmem i)
    rwa [← Pi.single_smul, smul_eq_mul, mul_assoc, MonoidAlgebra.single_mul_single,
      Int.units_coe_mul_self, one_mul, ← MonoidAlgebra.one_def, mul_one] at this

end CellularChainComplex

end Canon

end
