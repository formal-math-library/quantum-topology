import Canon.Other.Proofs.Knot.Manifold.ProperLink
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The complement of a link with arcs in the interior

In a connected three-manifold the interior stays connected when a link with arcs and finitely many
more curves are removed. The boundary, the link and the curves form a closed set that is nowhere
dense and, in a small convex piece of any chart, disconnects nothing.
-/

noncomputable section

open Set Filter Function Module Metric
open scoped Manifold ContDiff Topology

namespace Canon.ProperLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}

omit [T2Space M] in
/-- Small pieces of charts stay connected and are not used up when the boundary and countably
many curves are removed. -/
private theorem exists_nhds_diff_curves (hE : 2 < finrank ℝ E) {ι : Type*} [Countable ι]
    {δ : ι → ℝ → M} (hδ : ∀ j t, ContMDiffAt 𝓘(ℝ, ℝ) J 1 (δ j) t) (x : M) {V : Set M}
    (hV : V ∈ 𝓝 x) : ∃ N ∈ 𝓝 x, N ⊆ V ∧ (N ∩ (J.interior M \ ⋃ j, range (δ j))).Nonempty ∧
      IsPreconnected (N ∩ (J.interior M \ ⋃ j, range (δ j))) := by
  set φ := extChartAt J x
  obtain ⟨r, hr, hball⟩ := mem_nhdsWithin_iff.1 (inter_mem (extChartAt_target_mem_nhdsWithin x)
    (by simpa using
      extChartAt_preimage_mem_nhdsWithin (s := univ) (I := J) (by rwa [nhdsWithin_univ])))
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ x) r ∩ V, inter_mem (inter_mem (extChartAt_source_mem_nhds x)
    ((continuousAt_extChartAt x).preimage_mem_nhds (ball_mem_nhds _ hr))) hV,
    inter_subset_right, ?_⟩
  set B := ball (φ x) r ∩ interior (range J)
  set C := ⋃ j, (φ ∘ δ j) '' (δ j ⁻¹' φ.source)
  have hδ' : ∀ j, ∀ t ∈ δ j ⁻¹' φ.source, ContDiffAt ℝ 1 (φ ∘ δ j) t := fun j t ht =>
    contMDiffAt_iff_contDiffAt.1
      (((contMDiffAt_extChartAt' (n := 1) (by simpa [φ] using ht))).comp t (hδ j t))
  have hBsub : B ⊆ φ.target ∩ φ.symm ⁻¹' V := fun y hy => hball ⟨hy.1, interior_subset hy.2⟩
  have hint : ∀ y ∈ φ.source, y ∈ J.interior M ↔ φ y ∈ interior (range J) := fun y hy => by
    have hys : y ∈ (chartAt H x).source := by simpa [φ] using hy
    exact (J.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x) hys).trans
      ⟨fun h => (chartAt H x).interior_extend_target_subset_interior_range h, fun h =>
        (chartAt H x).mem_interior_extend_target ((chartAt H x).map_source hys) h⟩
  have himage : φ.source ∩ φ ⁻¹' ball (φ x) r ∩ V ∩ (J.interior M \ ⋃ j, range (δ j)) =
      φ.symm '' (B \ C) := by
    ext y
    constructor
    · rintro ⟨⟨⟨hys, hyb⟩, -⟩, hyi, hyδ⟩
      refine ⟨φ y, ⟨⟨hyb, (hint y hys).1 hyi⟩, fun hC => hyδ ?_⟩, φ.left_inv hys⟩
      obtain ⟨j, t, ht, he⟩ := mem_iUnion.1 hC
      exact mem_iUnion.2 ⟨j, t, φ.injOn ht hys he⟩
    · rintro ⟨z, ⟨hzB, hzC⟩, rfl⟩
      have hz := hBsub hzB
      have hzs := φ.map_target hz.1
      refine ⟨⟨⟨hzs, ?_⟩, hz.2⟩, (hint _ hzs).2 (by rw [φ.right_inv hz.1]; exact hzB.2),
        fun h => hzC ?_⟩
      · rw [mem_preimage, φ.right_inv hz.1]; exact hzB.1
      · obtain ⟨j, t, ht⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨j, t, show δ j t ∈ φ.source from ht.symm ▸ hzs,
          show φ (δ j t) = z by rw [ht, φ.right_inv hz.1]⟩
  rw [himage]
  have hBne : B.Nonempty := by
    obtain ⟨y, hy, hyb⟩ := mem_closure_iff_nhds.1 (J.range_subset_closure_interior
      (extChartAt_target_subset_range x (mem_extChartAt_target x))) _ (ball_mem_nhds (φ x) hr)
    exact ⟨y, hy, hyb⟩
  have hBo : IsOpen B := isOpen_ball.inter isOpen_interior
  have hdim : dimH C < finrank ℝ E := by
    refine lt_of_le_of_lt ?_ (Nat.cast_lt.2 (show 1 < finrank ℝ E by omega))
    rw [dimH_iUnion]
    exact iSup_le fun j => (dimH_image_le_of_contDiffAt (hδ' j)).trans (by simp)
  obtain ⟨z, hzB, hzC⟩ := (dense_compl_of_dimH_lt_finrank hdim).inter_open_nonempty B hBo hBne
  exact ⟨⟨_, mem_image_of_mem _ ⟨hzB, hzC⟩⟩,
    (Convex.isPreconnected_diff_curves hE ((convex_ball _ r).inter J.convex_range.interior) hBo
      hδ' inter_subset_left).image _ ((continuousOn_extChartAt_symm x).mono fun z hz =>
        (hBsub hz.1).1)⟩

/-- In the interior a link lies on finitely many smooth curves, and they meet the interior in it
alone. -/
private theorem exists_curves (L : ProperLink J M c a) :
    ∃ δ : Fin c ⊕ Fin a → ℝ → M, (∀ j t, ContMDiffAt 𝓘(ℝ, ℝ) J 1 (δ j) t) ∧
      ∀ x ∈ J.interior M, x ∈ L.image ↔ x ∈ ⋃ j, range (δ j) := by
  obtain ⟨hcs, -, -, -, has, -, hab, -⟩ := L.isProperLinkFamily.toIsProperImmersionFamily
  have hsig : ∀ t, Real.sigmoid t ∈ Ioo (0 : ℝ) 1 := fun t =>
    Real.range_sigmoid ▸ mem_range_self t
  refine ⟨Sum.elim L.circle fun i t => L.arc i (Real.sigmoid t), ?_, fun x hx => ?_⟩
  · rintro (i | i) t
    · exact (hcs i t).of_le (by simp)
    · exact (((has i).contMDiffAt (Icc_mem_nhds (hsig t).1 (hsig t).2)).comp t
        (contDiff_sigmoid.of_le le_top : ContDiff ℝ ∞ Real.sigmoid).contMDiff.contMDiffAt).of_le
          (by simp)
  simp only [mem_union, mem_iUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr, ProperLink.image]
  refine or_congr Iff.rfl (exists_congr fun i => ⟨?_, ?_⟩)
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨u, rfl⟩ : t ∈ range Real.sigmoid := by
      rw [Real.range_sigmoid]
      have hb : ¬(t = 0 ∨ t = 1) := fun h =>
        (J.isBoundaryPoint_iff_not_isInteriorPoint _).1 ((hab i t ht).2 h) hx
      exact ⟨lt_of_le_of_ne ht.1 fun h => hb (Or.inl h.symm),
        lt_of_le_of_ne ht.2 fun h => hb (Or.inr h)⟩
    exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, Ioo_subset_Icc_self (hsig u), rfl⟩

/-- Arbitrarily close to each point are interior points that a link misses. -/
theorem exists_mem_interior_notMem_image (hE : finrank ℝ E = 3) (L : ProperLink J M c a) {x : M}
    {V : Set M} (hV : V ∈ 𝓝 x) : ∃ y ∈ V, J.IsInteriorPoint y ∧ y ∉ L.image := by
  obtain ⟨δ, hδ, him⟩ := exists_curves L
  obtain ⟨N, -, hNV, ⟨y, hy, hyi, hyδ⟩, -⟩ := exists_nhds_diff_curves (by omega) hδ x hV
  exact ⟨y, hNV hy, hyi, fun h => hyδ ((him y hyi).1 h)⟩

/-- The interior of a connected manifold of dimension three stays connected when a link and
finitely many curves are removed. -/
theorem isPreconnected_interior_diff [ConnectedSpace M] (hE : finrank ℝ E = 3)
    (L : ProperLink J M c a) {ι : Type*} [Finite ι] {γ : ι → ℝ → M}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) J ∞ (γ i)) (hγc : ∀ i, IsClosed (range (γ i))) :
    IsPreconnected (J.interior M \ (L.image ∪ ⋃ i, range (γ i))) := by
  obtain ⟨hcs, hper, -, -, has, -⟩ := L.isProperLinkFamily.toIsProperImmersionFamily
  obtain ⟨δ₀, hδ₀, him⟩ := exists_curves L
  set δ : (Fin c ⊕ Fin a) ⊕ ι → ℝ → M := Sum.elim δ₀ γ
  have hδ : ∀ j t, ContMDiffAt 𝓘(ℝ, ℝ) J 1 (δ j) t := by
    rintro (j | i) t
    exacts [hδ₀ j t, (hγ i t).of_le (by simp)]
  have hclosed : IsClosed (J.boundary M ∪ (L.image ∪ ⋃ i, range (γ i))) :=
    (J.isClosed_boundary (n := ∞) (by simp)).union ((((isClosed_iUnion_of_finite fun i =>
      (Function.Periodic.compact_of_continuous (hper i)
        one_ne_zero (hcs i).continuous).isClosed)).union (isClosed_iUnion_of_finite fun i =>
      (isCompact_Icc.image_of_continuousOn (has i).continuousOn).isClosed)).union
        (isClosed_iUnion_of_finite hγc))
  have heq : J.interior M \ (L.image ∪ ⋃ i, range (γ i)) =
      J.interior M \ ⋃ j, range (δ j) := by
    ext x
    rw [show (⋃ j, range (δ j)) = (⋃ j, range (δ₀ j)) ∪ ⋃ i, range (γ i) from iUnion_sum]
    simp only [Set.mem_sdiff, mem_union]
    exact and_congr_right fun hx => not_congr (or_congr (him x hx) Iff.rfl)
  have hcompl : (J.boundary M ∪ (L.image ∪ ⋃ i, range (γ i)))ᶜ =
      J.interior M \ ⋃ j, range (δ j) := by
    rw [← heq, compl_union, J.compl_boundary]
    rfl
  rw [heq, ← hcompl]
  refine isPreconnected_compl_of_locally hclosed
    (eq_empty_of_forall_notMem fun x hx => ?_) fun x _ => ?_
  · obtain ⟨N, -, hNV, ⟨y, hy, hy'⟩, -⟩ :=
      exists_nhds_diff_curves (by omega) hδ x (mem_interior_iff_mem_nhds.1 hx)
    exact (hcompl.symm.subset hy') (hNV hy)
  · obtain ⟨N, hN, -, -, hc⟩ := exists_nhds_diff_curves (by omega) hδ x (univ_mem (f := 𝓝 x))
    exact ⟨N, hN, by rwa [Set.sdiff_eq, hcompl]⟩

end Canon.ProperLink
