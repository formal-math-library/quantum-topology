/-
Punctures are the points under cusps with a nontrivial stabiliser.
-/
import Canon.Lemmas.FareySet.PunctureFan
import Canon.Lemmas.MarkedSurface.ArcCurve.Charts
import Canon.Lemmas.MarkedSurface.TaggedArc.ArcEnds
import Canon.Topology.Surface.MarkedSurface.Puncture

/-!
# Punctures and cusps

A marked point lies on the boundary exactly when it is an end of a boundary segment, that is,
when a cusp over it ends a lift of an edge with cusps on one side only. So the punctures are the
points under the cusps that some deck transformation other than the identity fixes.

## Main results

* `MarkedSurface.closure_edgeSet_inter`: the marked points on a closed edge.
* `MarkedSurface.isPuncture_markedPoint_iff`: punctures and orbits of cusps.
-/

open Filter Topology Set
open scoped Manifold unitInterval

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) 1 S]
  {M : Finset S} {G C E ι : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
  (T : FareySet.IdealTriangulation G p cusp ι) {n : ℕ}
  {T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin n) ι}
  {π : C × C × C → Fin n × Fin 3}

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] in
/-- The marked points on a closed edge lie under the ends of its lifts. -/
theorem closure_edgeSet_inter (hπ : FareySet.IdealTriangulation.IsCornerMap G T.label T₀.side π)
    (hL : FareySet.HasFaceLifts p cusp T.label T₀ π) {i : ι} {x y : C}
    (hs : T.label s(x, y) = some i) :
    closure (Subtype.val '' T₀.edgeSet i) ∩ ↑M =
      {T.cuspPoint M.finite_toSet x, T.cuspPoint M.finite_toSet y} := by
  obtain ⟨f, k, rfl⟩ := T₀.side_surjective i
  obtain ⟨v, w, z, hc, hvw⟩ := hπ.surj (f, k)
  obtain ⟨γ, hγ, hr, h0, h1, -, hγu⟩ := T₀.exists_path_closure_edgeArc M.finite_toSet f k
  obtain ⟨L, hLc, hLp, hL0, hL1⟩ := T.exists_lift_edgeArc hL hc
  rw [hvw] at hLp
  have hu : FareySet.IsLiftedArc p cusp γ L v w :=
    ⟨hLc, fun t => by
      rw [hLp, hγu _ (FareySet.toUnitInterval_ne_zero t) (FareySet.toUnitInterval_ne_one t)]
      rfl, hL0, hL1⟩
  obtain ⟨e0, e1⟩ := T.cuspPoint_eq_of_isLiftedArc M.finite_toSet hγ hu
  have hint : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ (↑M : Set S) := fun t n0 n1 => by
    rw [hγu t n0 n1]
    exact (FareySet.edgeArc T₀ f k _).2
  have hM : range γ ∩ ↑M = {γ 0, γ 1} := by
    ext m
    constructor
    · rintro ⟨⟨t, rfl⟩, hm⟩
      by_contra hne
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
      exact hint t (fun e => hne.1 (e ▸ rfl)) (fun e => hne.2 (e ▸ rfl)) hm
    · rintro (rfl | rfl)
      exacts [⟨mem_range_self _, h0⟩, ⟨mem_range_self _, h1⟩]
  obtain ⟨g, hg⟩ := T.exists_smul_eq s(v, w) s(x, y) _
    (by rw [hπ.label_eq v w z hc, hvw]) hs
  rw [← hr, hM, ← e0, ← e1]
  rw [Sym2.map_mk] at hg
  rcases Sym2.eq_iff.1 hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [T.cuspPoint_smul, T.cuspPoint_smul]
  exact pair_comm _ _

omit [CompactSpace S] [IsManifold (𝓡∂ 2) 1 S] in
/-- A boundary point is a limit of other boundary points. -/
theorem mem_closure_boundary_diff {m : S} (hm : m ∈ (𝓡∂ 2).boundary S) :
    m ∈ closure ((𝓡∂ 2).boundary S \ ↑M) := by
  obtain ⟨e, he, he0⟩ := exists_halfPlanarChart_of_mem_boundary hm
  let c : ℝ → halfPlane := fun t => ⟨(t : ℂ), by show 0 ≤ (t : ℂ).im; simp⟩
  have hc : Continuous c := Complex.continuous_ofReal.subtype_mk _
  have hc0 : c 0 = e m := Subtype.ext (by simp [c, he0])
  have ht : ∀ᶠ t in 𝓝[≠] (0 : ℝ), c t ∈ e.target :=
    nhdsWithin_le_nhds ((hc.tendsto 0).eventually
      (e.open_target.mem_nhds (hc0 ▸ e.map_source he)))
  have htend : Tendsto (fun t => e.symm (c t)) (𝓝[≠] 0) (𝓝 m) := by
    have h1 := (e.continuousAt_symm (hc0 ▸ e.map_source he)).tendsto.comp (hc.tendsto 0)
    rw [hc0, e.left_inv he] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hM : ∀ᶠ t in 𝓝[≠] (0 : ℝ), e.symm (c t) ∉ (↑M : Set S) := by
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), e.symm (c t) ∈ ((↑M : Set S) \ {m})ᶜ :=
      htend.eventually ((M.finite_toSet.sdiff).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
    filter_upwards [h1, ht, self_mem_nhdsWithin] with t ht1 ht2 ht3 hmem
    refine ht1 ⟨hmem, fun h => ht3 ?_⟩
    have h2 := congrArg Subtype.val (e.right_inv ht2)
    rw [mem_singleton_iff.1 h, ← hc0] at h2
    exact Complex.ofReal_injective h2.symm
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [ht, hM] with t ht1 ht2
  refine ⟨by_contra fun hb => ?_, ht2⟩
  have := im_pos_of_notMem_boundary e (e.map_target ht1) hb
  rw [e.right_inv ht1] at this
  simp [c] at this

omit [CompactSpace S] in
/-- A marked point is on the boundary exactly when it is on a closed boundary edge. -/
theorem mem_boundary_iff_exists_isBoundaryEdge {m : S} :
    m ∈ (𝓡∂ 2).boundary S ↔
      ∃ i, T₀.IsBoundaryEdge i ∧ m ∈ closure (Subtype.val '' T₀.edgeSet i) := by
  have : Finite ι := Finite.of_surjective (fun q : Fin n × Fin 3 => T₀.side q.1 q.2)
    fun i => by obtain ⟨f, k, rfl⟩ := T₀.side_surjective i; exact ⟨(f, k), rfl⟩
  let U : TopologicalSpace.Opens S := ⟨(↑M : Set S)ᶜ, M.finite_toSet.isClosed.isOpen_compl⟩
  constructor
  · intro h
    have hsub : (𝓡∂ 2).boundary S \ ↑M ⊆
        ⋃ i ∈ {i | T₀.IsBoundaryEdge i}, Subtype.val '' T₀.edgeSet i := by
      rintro x ⟨hx, hxM⟩
      obtain ⟨i, hi, hxi⟩ :=
        (Surface.IdealTriangulation.coe_mem_boundary_iff (U := U) T₀ ⟨x, hxM⟩).1 hx
      exact mem_biUnion hi ⟨_, hxi, rfl⟩
    have h1 := closure_mono hsub (mem_closure_boundary_diff (M := M) h)
    rw [(toFinite _).closure_biUnion, mem_iUnion₂] at h1
    obtain ⟨i, hi, hx⟩ := h1
    exact ⟨i, hi, hx⟩
  · rintro ⟨i, hi, hx⟩
    refine closure_minimal ?_ (ModelWithCorners.isClosed_boundary (n := 1) one_ne_zero) hx
    rintro _ ⟨y, hy, rfl⟩
    exact (Surface.IdealTriangulation.coe_mem_boundary_iff (U := U) T₀ y).2 ⟨i, hi, hy⟩

/-- **The marked point under a cusp is a puncture exactly when some deck transformation other
than the identity fixes the cusp.** -/
theorem isPuncture_cuspPoint_iff (c : C) :
    IsPuncture (𝓡∂ 2) M (T.cuspPoint M.finite_toSet c) ↔ FareySet.IsPunctureCusp G c := by
  have := T.isFareyAction
  obtain ⟨n, T₀, π, hπ, hL⟩ := exists_surface_hasFaceLifts T
  have hm : T.cuspPoint M.finite_toSet c ∈ M := T.cuspPoint_mem M.finite_toSet c
  rw [IsPuncture, and_iff_right hm, T.isPunctureCusp_iff,
    (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
  change T.cuspPoint M.finite_toSet c ∉ (𝓡∂ 2).boundary S ↔ _
  rw [mem_boundary_iff_exists_isBoundaryEdge (T₀ := T₀)]
  constructor
  · intro h x i hi
    by_contra hni
    refine h ⟨i, (isBoundaryEdge_iff_not_isInnerEdge T hπ i).2 hni, ?_⟩
    exact ((closure_edgeSet_inter T hπ hL hi).ge (mem_insert _ _)).1
  · rintro h ⟨i, hi, hc⟩
    obtain ⟨s, hs⟩ := T.exists_label_eq i
    induction s using Sym2.ind with
    | _ x y =>
      have hmem := (closure_edgeSet_inter T hπ hL hs).le ⟨hc, hm⟩
      refine (isBoundaryEdge_iff_not_isInnerEdge T hπ i).1 hi ?_
      rcases hmem with e | e
      · obtain ⟨g, hg⟩ := T.exists_smul_eq_of_cuspPoint_eq M.finite_toSet hπ hL e
        refine h (g • y) i ?_
        rw [← hg, T.label_smul_mk]
        exact hs
      · obtain ⟨g, hg⟩ := T.exists_smul_eq_of_cuspPoint_eq M.finite_toSet hπ hL e
        refine h (g • x) i ?_
        rw [← hg, T.label_smul_mk, Sym2.eq_swap]
        exact hs

/-- The punctures are the marked points under the orbits of cusps that are punctures. -/
theorem isPuncture_markedPoint_iff (q : FareySet.CuspOrbit C G) :
    IsPuncture (𝓡∂ 2) M (markedPoint T q) ↔ q.IsPuncture := by
  have := T.isFareyAction
  induction q using Quotient.inductionOn with
  | _ c =>
    refine (isPuncture_cuspPoint_iff T c).trans ⟨fun h => ⟨c, rfl, h⟩, fun h => ?_⟩
    exact FareySet.CuspOrbit.isPunctureCusp_of_isPuncture h

end MarkedSurface
