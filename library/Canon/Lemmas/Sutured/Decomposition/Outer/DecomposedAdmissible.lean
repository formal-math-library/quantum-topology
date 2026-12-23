/-
The decomposed diagram of an admissible diagram is admissible.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.Sutured.CappedDiagram.Counts
import Canon.Lemmas.Sutured.Decomposition.OuterGenerators
import Canon.Lemmas.Sutured.Decomposition.SplitFibreSum
import Canon.Lemmas.Sutured.FloerDataExists
import Canon.Lemmas.Sutured.Orientations.FramedTori

/-!
# Admissibility of the decomposed diagram

A non-negative periodic domain of a diagram whose surface projects, with finite fibres and as a
local homeomorphism, to that of an admissible one, circles over circles, sums to a periodic
domain: a region over a region that reaches the boundary has closure that is not compact, so
reaches the boundary too.  So the sum and with it the domain is zero.

## Main results

* `Sutured.BalancedDiagram.isAdmissible_of_isLocalHomeomorph`: diagrams over an admissible one.
* `Sutured.BalancedDiagram.isAdmissible_of_decomposed`: the decomposed diagram.
-/

open scoped Manifold ContDiff Topology
open Set Filter FloerAnalysis
open Manifold3 (circleSet)

noncomputable section

namespace Sutured

/-- The projection of a doubled surface has finite fibres. -/
theorem SurfaceCut.finite_proj_preimage {S : Type} [TopologicalSpace S] (C : SurfaceCut S)
    (p : S) : (C.proj ⁻¹' {p}).Finite := by
  have hA : (C.liftA '' (Subtype.val ⁻¹' {p})).Finite :=
    ((finite_singleton p).preimage Subtype.val_injective.injOn).image _
  have hB : (C.liftB '' (Subtype.val ⁻¹' {p})).Finite :=
    ((finite_singleton p).preimage Subtype.val_injective.injOn).image _
  refine (hA.union hB).subset fun z hz => ?_
  rcases C.exists_lift z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [mem_preimage, C.proj_liftA] at hz
    exact Or.inl ⟨x, hz, rfl⟩
  · rw [mem_preimage, C.proj_liftB] at hz
    exact Or.inr ⟨y, hz, rfl⟩

namespace BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'} {D' : BalancedDiagram γ'}

/-- **Diagrams over an admissible one.**  A diagram whose surface projects to that of an admissible
diagram as a local homeomorphism with finite fibres, circles into circles, is admissible. -/
theorem isAdmissible_of_isLocalHomeomorph [Nonempty D'.Surface] (hD : D.IsAdmissible)
    {π : D'.Surface → D.Surface} (hπ : IsLocalHomeomorph π) (hfib : ∀ q, (π ⁻¹' {q}).Finite)
    (hlower : circleSet D'.lower ⊆ π ⁻¹' circleSet D.lower)
    (hupper : circleSet D'.upper ⊆ π ⁻¹' circleSet D.upper) : D'.IsAdmissible := by
  classical
  intro φ hφ hpos z₀ hz₀
  have := D.t2Space_surface
  have := D'.t2Space_surface
  have : LocallyConnectedSpace D'.Surface := ChartedSpace.locallyConnectedSpace ℂ D'.Surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set X := circleSet D.lower ∪ circleSet D.upper
  set X' := circleSet D'.lower ∪ circleSet D'.upper
  have hclosed : ∀ {M₀ : Type _} [TopologicalSpace M₀] [T2Space M₀] {n : ℕ}
      {a : Fin n → Circle → M₀}, (∀ k, Continuous (a k)) → IsClosed (circleSet a) := fun ha =>
    isClosed_iUnion_of_finite fun k => (isCompact_range (ha k)).isClosed
  have hoff : ∀ z, π z ∉ X → z ∉ X' := fun z hz h =>
    hz (h.imp (fun h' => hlower h') fun h' => hupper h')
  have hX' : IsClosed X' :=
    (hclosed D'.isCurveFamily_lower.continuous).union (hclosed D'.isCurveFamily_upper.continuous)
  -- outside a compact set the domain vanishes
  obtain ⟨T⟩ := D'.nonempty_surfaceFloerData
  obtain ⟨K, hK, -, hKout⟩ := exists_compact_inner T
  have hsupp : ∀ z, z ∉ K → π z ∉ X → φ z = 0 := fun z hzK hz =>
    hφ.2.1 z (hKout z hzK (hoff z hz))
  -- a point over a region that reaches the boundary is in one
  have hout : ∀ z, π z ∈ D.outerRegions → z ∈ D'.outerRegions := by
    intro z ⟨hzX, hz⟩
    by_contra hzo
    set R' := connectedComponentIn X'ᶜ z with hR'
    have hR'K : R' ⊆ K := fun w hw => by
      by_contra hwK
      have hwX : w ∉ X' := connectedComponentIn_subset _ _ hw
      refine hzo ⟨hoff z hzX, ?_⟩
      have h := (hKout w hwK hwX).2
      rwa [← connectedComponentIn_eq hw] at h
    set R := connectedComponentIn Xᶜ (π z)
    have hRX : R ⊆ Xᶜ := connectedComponentIn_subset _ _
    have hRo : IsOpen R := ((hclosed D.isCurveFamily_lower.continuous).union
      (hclosed D.isCurveFamily_upper.continuous)).isOpen_compl.connectedComponentIn
    have hR'o : IsOpen R' := hX'.isOpen_compl.connectedComponentIn
    have hzR' : z ∈ R' := mem_connectedComponentIn (hoff z hzX)
    have hsub : R ⊆ π '' R' := by
      have h : R ⊆ π '' (R' ∩ π ⁻¹' R) := by
        refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
          (hπ.isOpenMap _ (hR'o.inter (hRo.preimage hπ.continuous)))
          ⟨π z, mem_connectedComponentIn hzX, z, ⟨hzR', mem_connectedComponentIn hzX⟩, rfl⟩ ?_
        rintro q ⟨hq, hqR⟩
        have hcl : IsCompact (closure (R' ∩ π ⁻¹' R)) := hK.of_isClosed_subset isClosed_closure
          (closure_minimal (inter_subset_left.trans hR'K) hK.isClosed)
        obtain ⟨w, hw, rfl⟩ :=
          closure_minimal (image_mono subset_closure) (hcl.image hπ.continuous).isClosed hq
        refine ⟨w, ⟨?_, hqR⟩, rfl⟩
        have hwX : w ∈ X'ᶜ := hoff w (hRX hqR)
        obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 (closure_mono inter_subset_left hw) _
          hX'.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hwX)
        rw [hR', connectedComponentIn_eq hv', ← connectedComponentIn_eq hv]
        exact mem_connectedComponentIn hwX
      exact h.trans (image_mono inter_subset_left)
    obtain ⟨q, hq, hqb⟩ := hz
    have hclo : IsClosed (D.inclusion '' (π '' K)) :=
      ((hK.image hπ.continuous).image D.isEmbedding.continuous).isClosed
    obtain ⟨y, -, rfl⟩ := closure_minimal (image_mono (hsub.trans (image_mono hR'K))) hclo hq
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (D.range_inclusion.subset (mem_range_self y)).1 hqb
  -- the sum over the fibres is periodic, so zero
  have hsplit : IsSplit (circleSet D'.lower) (circleSet D'.upper) φ :=
    isSplit_of_isPeriodicDomain (hclosed D'.isCurveFamily_lower.continuous)
      (hclosed D'.isCurveFamily_upper.continuous)
      (fun _ hp => MOV.exists_isCrossingChart_of_crosses D'.isCurveFamily_lower
        D'.isCurveFamily_upper D'.crosses hp) hφ
  have hper := isPeriodicDomain_of_isSplit (b := D.outerRegions)
    (hsplit.fibreSum hπ hfib hlower hupper hK hsupp) fun y hy =>
      Sheet.fibreSum_eq_zero fun z hz => hφ.2.1 z (hout z (hz ▸ hy))
  have hnn : ∀ z, π z ∉ X → 0 ≤ φ z := fun z hz => hpos z ⟨mem_univ z, hoff z hz⟩
  have hzero : ∀ z, π z ∉ X → φ z = 0 := fun z hz => by
    have h := hD _ hper (fun y hy => Sheet.fibreSum_nonneg fun w hw => hnn w (hw ▸ hy.2)) (π z)
      ⟨mem_univ _, hz⟩
    rw [Sheet.fibreSum_eq_sum (hfib (π z))] at h
    refine (Finset.sum_eq_zero_iff_of_nonneg fun w hw => ?_).1 h z
      ((hfib (π z)).mem_toFinset.2 rfl)
    exact hnn w (by rw [(hfib (π z)).mem_toFinset.1 hw]; exact hz)
  -- every region has a point over the regions
  have hd : Dense Xᶜ := by
    show Dense ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ
    rw [compl_union]
    exact (dense_compl_iUnion_range D.isCurveFamily_lower).inter_of_isOpen_left
      (dense_compl_iUnion_range D.isCurveFamily_upper)
      (hclosed D.isCurveFamily_lower.continuous).isOpen_compl
  have hz₀' : z₀ ∈ X'ᶜ := hz₀.2
  have hR₀ : IsOpen (connectedComponentIn X'ᶜ z₀) := hX'.isOpen_compl.connectedComponentIn
  obtain ⟨_, ⟨w, hw, rfl⟩, hwX⟩ := hd.inter_open_nonempty _ (hπ.isOpenMap _ hR₀)
    ⟨π z₀, z₀, mem_connectedComponentIn hz₀', rfl⟩
  rw [← hφ.1 z₀ hz₀ w (by rwa [← compl_eq_univ_sdiff])]
  exact hzero w hwX

/-- **The decomposed diagram.**  A diagram whose surface is the surface of an admissible diagram
with a region doubled, and whose circles are the lifted circles, is admissible. -/
theorem isAdmissible_of_decomposed {C : SurfaceCut D.Surface} (hD : D.IsAdmissible)
    (hd : D'.size = D.size) (e : D'.Surface ≃ₜ C.Decomposed)
    (hlower : ∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k))
    (hupper : ∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k)) :
    D'.IsAdmissible := by
  have : Nonempty D'.Surface := e.toEquiv.nonempty
  refine isAdmissible_of_isLocalHomeomorph hD (π := C.proj ∘ e)
    (C.isLocalHomeomorph_proj.comp e.isLocalHomeomorph) (fun q => ?_) (fun z hz => ?_)
    fun z hz => ?_
  · rw [preimage_comp]
    exact (C.finite_proj_preimage q).preimage e.injective.injOn
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hz
    obtain ⟨x, hx, he⟩ := (hlower k).subset (mem_image_of_mem e hk)
    refine mem_iUnion.2 ⟨Fin.cast hd k, ?_⟩
    show C.proj (e z) ∈ _
    rw [← he, C.proj_liftA]
    exact hx
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hz
    obtain ⟨x, hx, he⟩ := (hupper k).subset (mem_image_of_mem e hk)
    refine mem_iUnion.2 ⟨Fin.cast hd k, ?_⟩
    show C.proj (e z) ∈ _
    rw [← he, C.proj_liftB]
    exact hx

end BalancedDiagram

end Sutured
