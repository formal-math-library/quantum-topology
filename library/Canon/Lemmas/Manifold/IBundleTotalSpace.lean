/-
The total space of a smooth bundle of intervals with zero section.
-/
import Canon.Manifold.IBundle
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Connected.Clopen

/-!
# The total space of a bundle of intervals

Let `p : M → F` and `s : F → M` form a smooth bundle of intervals with zero section
(`Manifold.IsIBundleWithZeroSection`).  The total space `M` inherits from the base `F` what the
fibre `[0, 1]` allows: it is Hausdorff when `F` is, connected when `F` is, compact when `F` is
compact and Hausdorff, and its dimension is that of `F` plus one.

## Main results

* `Manifold.IsIBundleWithZeroSection.t2Space`: the total space over a Hausdorff base is
  Hausdorff.
* `Manifold.IsIBundleWithZeroSection.connectedSpace`: the total space over a connected base is
  connected.
* `Manifold.IsIBundleWithZeroSection.compactSpace`: the total space over a compact Hausdorff base
  is compact.
* `Manifold.IsIBundleWithZeroSection.finrank_eq`: the dimension of the total space.
-/

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace Manifold.IsIBundleWithZeroSection

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {p : M → F} {s : F → M}

/-- Every point of the total space lies in the source of a local trivialisation which is smooth
in both directions. -/
theorem exists_trivialization_mem_source (h : IsIBundleWithZeroSection I J p s) (x : M) :
    ∃ e : Trivialization unitInterval p, x ∈ e.source ∧
      ContMDiffOn I (J.prod (𝓡∂ 1)) ∞ e e.source ∧
      ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ e.toOpenPartialHomeomorph.symm e.target := by
  obtain ⟨e, hb, h1, h2, -⟩ := h (p x)
  exact ⟨e, e.mem_source.2 hb, h1, h2⟩

/-- The projection of a bundle of intervals is continuous. -/
theorem continuous_proj (h : IsIBundleWithZeroSection I J p s) : Continuous p := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨e, hx, -⟩ := h.exists_trivialization_mem_source x
  exact e.continuousAt_proj hx

/-- The projection of a bundle of intervals is an open map. -/
theorem isOpenMap_proj (h : IsIBundleWithZeroSection I J p s) : IsOpenMap p := by
  refine isOpenMap_iff_nhds_le.2 fun x => ?_
  obtain ⟨e, hx, -⟩ := h.exists_trivialization_mem_source x
  exact (e.map_proj_nhds hx).ge

/-- The projection of a bundle of intervals with zero section is onto. -/
theorem surjective_proj (h : IsIBundleWithZeroSection I J p s) : Function.Surjective p := by
  intro y
  obtain ⟨e, hb, -, -, hs⟩ := h y
  exact ⟨s y, (hs y hb).1⟩

/-- The fibres of a bundle of intervals are connected. -/
theorem isConnected_fibre (h : IsIBundleWithZeroSection I J p s) (y : F) :
    IsConnected (p ⁻¹' {y}) := by
  obtain ⟨e, hb, -⟩ := h y
  have himg : p ⁻¹' {y} =
      e.toOpenPartialHomeomorph.symm '' ({y} ×ˢ (univ : Set unitInterval)) := by
    ext x
    constructor
    · intro hx
      have hx' : p x = y := hx
      have hxs : x ∈ e.source := e.mem_source.2 (hx' ▸ hb)
      refine ⟨e x, ⟨?_, mem_univ _⟩, e.toOpenPartialHomeomorph.left_inv hxs⟩
      rw [mem_singleton_iff, e.coe_fst hxs, hx']
    · rintro ⟨q, ⟨hq, -⟩, rfl⟩
      have hq' : q.1 = y := hq
      have hqt : q ∈ e.target := e.mem_target.2 (hq' ▸ hb)
      rw [mem_preimage, mem_singleton_iff, e.proj_symm_apply hqt, hq']
  rw [himg]
  refine (isConnected_singleton.prod isConnected_univ).image _ ?_
  refine e.toOpenPartialHomeomorph.continuousOn_symm.mono ?_
  rintro q ⟨hq, -⟩
  have hq' : q.1 = y := hq
  exact e.mem_target.2 (hq' ▸ hb)

/-- The total space of a bundle of intervals over a connected space is connected. -/
theorem connectedSpace (h : IsIBundleWithZeroSection I J p s) [ConnectedSpace F] :
    ConnectedSpace M := by
  have hq : Topology.IsQuotientMap p :=
    h.isOpenMap_proj.isQuotientMap h.continuous_proj h.surjective_proj
  exact connectedSpace_iff_univ.2
    (hq.isCoinducing.isConnected_preimage_of_isClosed h.isConnected_fibre isClosed_univ
      isConnected_univ)

/-- The total space of a bundle of intervals over a Hausdorff space is Hausdorff. -/
theorem t2Space (h : IsIBundleWithZeroSection I J p s) [T2Space F] : T2Space M := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases hp : p x = p y
  · obtain ⟨e, hx, -⟩ := h.exists_trivialization_mem_source x
    have hy : y ∈ e.source := e.mem_source.2 (hp ▸ e.mem_source.1 hx)
    have hne : e x ≠ e y := fun he => hxy (e.injOn hx hy he)
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
    refine ⟨e.source ∩ e ⁻¹' U, e.source ∩ e ⁻¹' V,
      e.toOpenPartialHomeomorph.isOpen_inter_preimage hU,
      e.toOpenPartialHomeomorph.isOpen_inter_preimage hV, ⟨hx, hxU⟩, ⟨hy, hyV⟩, ?_⟩
    exact disjoint_left.2 fun z hz hz' => disjoint_left.1 hUV hz.2 hz'.2
  · obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hp
    exact ⟨p ⁻¹' U, p ⁻¹' V, hU.preimage h.continuous_proj, hV.preimage h.continuous_proj,
      hxU, hyV, hUV.preimage p⟩

/-- The total space of a bundle of intervals over a compact Hausdorff space is compact: the base
is covered by finitely many compact sets over each of which the bundle is a product. -/
theorem compactSpace (h : IsIBundleWithZeroSection I J p s) [T2Space F] [CompactSpace F] :
    CompactSpace M := by
  choose e he using fun b : F => h b
  have hK : ∀ b : F, ∃ K : Set F, IsCompact K ∧ b ∈ interior K ∧ K ⊆ (e b).baseSet := fun b =>
    exists_compact_subset (e b).open_baseSet (he b).1
  choose K hKc hKi hKs using hK
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun b : F => interior (K b))
    (fun _ => isOpen_interior) fun b _ => mem_iUnion.2 ⟨b, hKi b⟩
  have hcomp : ∀ b : F, IsCompact (p ⁻¹' K b) := fun b => by
    have himg : p ⁻¹' K b =
        (e b).toOpenPartialHomeomorph.symm '' (K b ×ˢ (univ : Set unitInterval)) := by
      ext x
      constructor
      · intro hx
        have hxs : x ∈ (e b).source := (e b).mem_source.2 (hKs b hx)
        refine ⟨e b x, ⟨?_, mem_univ _⟩, (e b).toOpenPartialHomeomorph.left_inv hxs⟩
        rw [(e b).coe_fst hxs]
        exact hx
      · rintro ⟨q, ⟨hq, -⟩, rfl⟩
        have hqt : q ∈ (e b).target := (e b).mem_target.2 (hKs b hq)
        rw [mem_preimage, (e b).proj_symm_apply hqt]
        exact hq
    rw [himg]
    refine ((hKc b).prod isCompact_univ).image_of_continuousOn ?_
    refine (e b).toOpenPartialHomeomorph.continuousOn_symm.mono ?_
    rintro q ⟨hq, -⟩
    exact (e b).mem_target.2 (hKs b hq)
  refine isCompact_univ_iff.1 ?_
  have huniv : (univ : Set M) = ⋃ b ∈ t, p ⁻¹' K b := by
    refine (eq_univ_of_forall fun x => ?_).symm
    obtain ⟨b, hb, hx⟩ := mem_iUnion₂.1 (ht (mem_univ (p x)))
    exact mem_iUnion₂.2 ⟨b, hb, (interior_subset hx : p x ∈ K b)⟩
  rw [huniv]
  exact t.finite_toSet.isCompact_biUnion fun b _ => hcomp b

/-- The total space of a bundle of intervals over a non-empty manifold of finite dimension has
one dimension more than the base. -/
theorem finrank_eq [IsManifold I ∞ M] [IsManifold J ∞ F] [FiniteDimensional ℝ E'] [Nonempty F]
    (h : IsIBundleWithZeroSection I J p s) :
    Module.finrank ℝ E = Module.finrank ℝ E' + 1 := by
  obtain ⟨y⟩ := ‹Nonempty F›
  obtain ⟨e, hb, h1, h2, hs⟩ := h y
  have hx : s y ∈ e.source := e.mem_source.2 ((hs y hb).1.symm ▸ hb)
  let Φ : PartialDiffeomorph I (J.prod (𝓡∂ 1)) M (F × unitInterval) ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := h1
      contMDiffOn_invFun := h2 }
  have hf : IsLocalDiffeomorphAt I (J.prod (𝓡∂ 1)) ∞ e (s y) := ⟨Φ, hx, eqOn_refl _ _⟩
  have L : E ≃L[ℝ] E' × EuclideanSpace ℝ (Fin 1) := hf.mfderivToContinuousLinearEquiv (by simp)
  rw [L.toLinearEquiv.finrank_eq, Module.finrank_prod, finrank_euclideanSpace_fin]

end Manifold.IsIBundleWithZeroSection
