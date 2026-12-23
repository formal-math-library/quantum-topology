/-
Finite generation for infinite cyclic coverings of complements in compact manifolds with boundary.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.FiniteGenerationCover
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.CyclicBound
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# Infinite cyclic coverings of complements in compact manifolds with boundary

Let `Z` be a proper submanifold of a compact manifold `M` with boundary and let `Z'` be the union
of `Z` with the boundary.  The homology of an infinite cyclic covering of a finite covering of
`Z'ᶜ` is shift finitely generated: in a chart with values in the half-space the complement of `Z'`
is a union of finitely many convex open sets.

## Main results

* `FarTopology.CG.isShiftFG_top_of_isProperSubmanifold_boundary`: the complement of `Z` in the
  interior.
-/

open CategoryTheory AlgebraicTopology CyclicCovering Set Topology TopManifold CassonGordon

noncomputable section

namespace FarTopology.CG

variable {E Y' M : Type} [TopologicalSpace E] [TopologicalSpace Y'] [TopologicalSpace M]
  [AddAction ℤ E] {n m : ℕ}

/-- A finite generation criterion in Euclidean and half-space charts. -/
theorem isShiftFG_top_of_chartData [NeZero n] [T2Space M] [CompactSpace M]
    [LocallyPathConnectedSpace M] {Z : Set M} (hZ : IsClosed Z) {r : Y' → ↥Zᶜ}
    (hr : IsCoveringMap r) (hfin : ∀ y, (r ⁻¹' {y}).Finite) {p : E → Y'}
    (hp : IsAddQuotientCoveringMap p ℤ)
    (h : ∀ x : M, (∃ (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
        (𝒪 : Finset (Set (EuclideanSpace ℝ (Fin n)))), x ∈ Φ.source ∧
        (∀ O ∈ 𝒪, IsOpen O ∧ Convex ℝ O) ∧
        Φ '' (Φ.source ∩ Z) = Φ.target \ ⋃₀ (𝒪 : Set (Set (EuclideanSpace ℝ (Fin n))))) ∨
      ∃ (Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n))
        (𝒪 : Finset (Set (EuclideanSpace ℝ (Fin n)))), x ∈ Φ.source ∧
        (∀ O ∈ 𝒪, IsOpen O ∧ Convex ℝ O) ∧
        Φ '' (Φ.source ∩ Z) = Φ.target \
          Subtype.val ⁻¹' ⋃₀ (𝒪 : Set (Set (EuclideanSpace ℝ (Fin n))))) (k : ℕ) :
    (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))).IsShiftFG (shiftHom (deck hp 1) k) := by
  have := hZ.isOpen_compl.locallyPathConnectedSpace
  have hj : Continuous fun y => ((r y : ↥Zᶜ) : M) := continuous_subtype_val.comp hr.continuous
  have hnear : IsShiftFiniteNear hp (fun y => ((r y : ↥Zᶜ) : M)) univ := by
    refine isShiftFiniteNear_of_forall_exists_isOpen hp hj isCompact_univ fun x _ => ?_
    rcases h x with ⟨Φ, 𝒪, hx, h𝒪, hΦ⟩ | ⟨Φ, 𝒪, hx, h𝒪, hΦ⟩
    · exact ⟨Φ.source, Φ.open_source, hx, fun L hL _ hLc => isShiftFiniteNear_of_chart hp hr hfin Φ
        (ι := id) IsEmbedding.id (by rw [range_id]; exact convex_univ) 𝒪 h𝒪
        (by rw [preimage_id]; exact hΦ) hLc hL⟩
    · refine ⟨Φ.source, Φ.open_source, hx, fun L hL _ hLc => isShiftFiniteNear_of_chart hp hr hfin Φ
        (ι := Subtype.val) IsEmbedding.subtypeVal ?_ 𝒪 h𝒪 hΦ hLc hL⟩
      rw [Subtype.range_coe_subtype]
      exact convex_halfSpace_ge
        ((EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).isLinear) 0
  refine isShiftFG_top_of_isShiftFinite_univ hp (fun k => ?_) k
  obtain ⟨N', -, hN', hsub, hfg⟩ := hnear univ isOpen_univ subset_rfl
  obtain rfl : N' = univ := univ_subset_iff.1 hN'
  exact (hfg k).mono fun x _ => ⟨x, preimageHomologyMap_self _ k x⟩

/-- Away from a closed set every chart avoids it. -/
theorem image_source_inter_eq_of_disjoint {H : Type*} [TopologicalSpace H] {Z : Set M}
    (Φ : OpenPartialHomeomorph M H) {S : Set H} (hS : ∀ y ∈ Φ.target, y ∈ S)
    (hd : Disjoint Φ.source Z) : Φ '' (Φ.source ∩ Z) = Φ.target \ S := by
  rw [disjoint_iff_inter_eq_empty.1 hd, image_empty, eq_comm]
  exact sdiff_eq_empty.2 hS

/-- **Finite generation over the complement in the interior.** -/
theorem isShiftFG_top_of_isProperSubmanifold_boundary [NeZero n] [CompactSpace M]
    (hM : IsTopologicalManifold n M) {Z : Set M} (hZ : IsProperSubmanifold n m Z)
    (hbd : IsClosed (boundary n M)) {r : Y' → ↥(Z ∪ boundary n M)ᶜ} (hr : IsCoveringMap r)
    (hfin : ∀ y, (r ⁻¹' {y}).Finite) {p : E → Y'} (hp : IsAddQuotientCoveringMap p ℤ) (k : ℕ) :
    (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))).IsShiftFG (shiftHom (deck hp 1) k) := by
  classical
  have := hM.2.1
  have := hM.locallyPathConnectedSpace
  obtain ⟨𝒪, h𝒪, e⟩ := exists_finset_compl_coordPlane n m
  let P : Set (EuclideanSpace ℝ (Fin n)) := {y | 0 < y 0}
  have hP : IsOpen P ∧ Convex ℝ P := ⟨isOpen_lt continuous_const
      ((EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous),
    convex_halfSpace_gt
      ((EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).isLinear) 0⟩
  refine isShiftFG_top_of_chartData (n := n) (hZ.2.1.union hbd) hr hfin hp (fun x => ?_) k
  have hE : ∀ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
      Φ.source ∩ (Z ∪ boundary n M) = Φ.source ∩ Z := fun Φ => by
    ext y
    exact ⟨fun h => ⟨h.1, h.2.resolve_right (notMem_boundary_of_mem_source Φ h.1)⟩,
      fun h => ⟨h.1, Or.inl h.2⟩⟩
  have hH : ∀ (Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n))
      (S : Set (EuclideanSpace ℝ (Fin n))),
      Φ '' (Φ.source ∩ Z) = Φ.target \ Subtype.val ⁻¹' S →
      Φ '' (Φ.source ∩ (Z ∪ boundary n M)) = Φ.target \ Subtype.val ⁻¹' (S ∩ P) := by
    intro Φ S hΦ
    rw [inter_union_distrib_left, image_union, hΦ]
    ext y
    constructor
    · rintro (⟨hyt, hyS⟩ | ⟨z, ⟨hz, hzb⟩, rfl⟩)
      · exact ⟨hyt, fun h => hyS h.1⟩
      · exact ⟨Φ.map_source hz, fun h =>
          (h.2 : (0 : ℝ) < (Φ z).1 0).ne' ((mem_boundary_iff_of_mem_source Φ hz).1 hzb)⟩
    · rintro ⟨hyt, hy⟩
      by_cases h0 : y.1 0 = 0
      · exact Or.inr ⟨Φ.symm y, ⟨Φ.map_target hyt,
          (mem_boundary_iff_of_mem_source Φ (Φ.map_target hyt)).2 (by rwa [Φ.right_inv hyt])⟩,
          Φ.right_inv hyt⟩
      · exact Or.inl ⟨hyt, fun h => hy ⟨h, lt_of_le_of_ne y.2 (Ne.symm h0)⟩⟩
  by_cases hx : x ∈ Z
  · rcases hZ.2.2 x hx with ⟨Φ, hxΦ, hΦ⟩ | ⟨-, Φ, hxΦ, -, hΦ⟩
    · exact Or.inl ⟨Φ, 𝒪, hxΦ, h𝒪, by rw [hE, hΦ, ← e, sdiff_compl]⟩
    · refine Or.inr ⟨Φ, 𝒪.image (· ∩ P), hxΦ, fun O hO => ?_, ?_⟩
      · obtain ⟨O', hO', rfl⟩ := Finset.mem_image.1 hO
        exact ⟨(h𝒪 O' hO').1.inter hP.1, (h𝒪 O' hO').2.inter hP.2⟩
      · rw [Finset.coe_image, sUnion_image, ← iUnion₂_inter, ← sUnion_eq_biUnion, ← e]
        exact hH Φ _ (by rw [hΦ, preimage_compl, sdiff_compl]; rfl)
  · rcases hM.2.2 x with ⟨Φ, hxΦ⟩ | ⟨_, Φ, hxΦ, _⟩
    · refine Or.inl ⟨Φ.restrOpen Zᶜ hZ.2.1.isOpen_compl, {univ}, ⟨hxΦ, hx⟩,
        fun O hO => by rw [Finset.mem_singleton.1 hO]; exact ⟨isOpen_univ, convex_univ⟩, ?_⟩
      rw [hE]
      exact image_source_inter_eq_of_disjoint _ (fun y _ => by simp)
        (disjoint_left.2 fun y hy hyZ => hy.2 hyZ)
    · refine Or.inr ⟨Φ.restrOpen Zᶜ hZ.2.1.isOpen_compl, {P}, ⟨hxΦ, hx⟩,
        fun O hO => by rw [Finset.mem_singleton.1 hO]; exact hP, ?_⟩
      have h := hH (Φ.restrOpen Zᶜ hZ.2.1.isOpen_compl) univ
        (image_source_inter_eq_of_disjoint _ (fun y _ => by simp)
          (disjoint_left.2 fun y hy hyZ => hy.2 hyZ))
      rwa [univ_inter, ← sUnion_singleton P, ← Finset.coe_singleton] at h

end FarTopology.CG

end
