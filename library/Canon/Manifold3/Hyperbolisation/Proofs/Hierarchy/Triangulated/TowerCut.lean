/-
The level after a polyhedral cut.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.MarkedCutSides
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.RimGraph
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerLevel

/-!
# The level after a cut

A polyhedral cut of a level along a surface whose rim meets the frontier of the cusp part only on
sides gives a level, whose frontier of the cusp part lies over the old one and over the rim.

## Main results

* `Manifold3.Hyperbolisation.IsBandCut.mem_setBoundary_iff`: the boundary after a cut.
* `Manifold3.Hyperbolisation.IsBandCut.mem_outerBoundary`: the outer boundary after a cut.
* `Manifold3.Hyperbolisation.isTowerLevel_cut`: the level after a cut.
-/

open Set Function Topology Filter Geometry Geometry.SimplicialComplex TopManifold Canon

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A S C L P : Set E}
  {A' : Set (E × ℝ)}

/-- A proper surface is the closure of what is off the boundary. -/
theorem mem_closure_surface_diff {X : Type*} [TopologicalSpace X] {F₀ : Set X}
    (h : IsProperSubmanifold 3 2 F₀) {x : X} (hx : x ∈ F₀) : x ∈ closure (F₀ \ boundary 3 X) := by
  by_cases hxb : x ∈ boundary 3 X
  swap
  · exact subset_closure ⟨hx, hxb⟩
  obtain ⟨-, Φ, hxΦ, h0, himg⟩ := (h.hasBoundaryChartAt_iff_mem_boundary hx).2 hxb
  have hplane : (Φ x).1 ∈ coordPlane 3 2 :=
    (himg.subset (mem_image_of_mem Φ ⟨hxΦ, hx⟩)).2
  let v : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    (Φ x).1 + max t 0 • EuclideanSpace.single 0 1
  have hv0 : ∀ t, v t 0 = max t 0 := fun t => by simp [v, h0]
  let g : ℝ → EuclideanHalfSpace 3 := fun t => ⟨v t, (hv0 t).symm ▸ le_max_right t 0⟩
  have hg : Continuous g :=
    (continuous_const.add ((continuous_id.max continuous_const).smul continuous_const)).subtype_mk _
  have hg0 : g 0 = Φ x := Subtype.ext (by simp [g, v])
  have htend : Tendsto (fun t => Φ.symm (g t)) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have h1 : ContinuousAt Φ.symm (g 0) := Φ.continuousAt_symm (hg0 ▸ Φ.map_source hxΦ)
    have h2 := h1.comp hg.continuousAt
    rw [ContinuousAt, Function.comp_apply, hg0, Φ.left_inv hxΦ] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ Φ.target :=
    eventually_nhdsWithin_of_eventually_nhds
      (hg.continuousAt.eventually_mem (Φ.open_target.mem_nhds (hg0 ▸ Φ.map_source hxΦ)))
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [hev, eventually_mem_nhdsWithin] with t ht ht0
  have ht0' : 0 < t := ht0
  have hmem : g t ∈ Φ.target ∩ {y | y.1 ∈ coordPlane 3 2} := by
    refine ⟨ht, fun i hi => ?_⟩
    have hi0 : i ≠ 0 := by rintro rfl; simp at hi
    simp [g, v, hplane i hi, hi0]
  obtain ⟨z, ⟨hz, hzS⟩, hzt⟩ := himg.symm.subset hmem
  rw [show Φ.symm (g t) = z by rw [← hzt, Φ.left_inv hz]]
  refine ⟨hzS, fun hzb => ?_⟩
  have h1 := (mem_boundary_iff_of_mem_source Φ hz).1 hzb
  rw [hzt] at h1
  have : max t 0 = 0 := (hv0 t).symm.trans h1
  linarith [le_max_left t (0 : ℝ)]

namespace IsBandCut

variable (h : IsBandCut A S A')
include h

/-- The projection restricted to the cut space is continuous and onto. -/
theorem exists_preimage {x : E} (hx : x ∈ A) : ∃ y ∈ A', y.1 = x := by
  obtain ⟨y, hy⟩ := h.isSplitting.surjective ⟨x, hx⟩
  exact ⟨y, y.2, congrArg Subtype.val hy⟩

/-- Off the surface the projection is injective. -/
theorem eq_of_fst_eq {y z : E × ℝ} (hy : y ∈ A') (hz : z ∈ A') (hyS : y.1 ∉ S)
    (he : y.1 = z.1) : y = z :=
  congrArg Subtype.val (h.isSplitting.injOn_compl (x₁ := ⟨y, hy⟩) (x₂ := ⟨z, hz⟩) hyS
    (show z.1 ∉ S from he ▸ hyS) (Subtype.ext he))

/-- A point of the cut space over the surface is in one of the copies. -/
theorem snd_eq {y : E × ℝ} (hy : y ∈ A') (hyS : y.1 ∈ S) : y.2 = 0 ∨ y.2 = 1 := by
  have := h.isSplitting.preimage_eq.subset (show (⟨y, hy⟩ : A') ∈ _ from hyS)
  exact this.imp (fun hl => hl.2) fun hr => hr.2

/-- The boundary after the cut. -/
theorem mem_setBoundary_iff {y : E × ℝ} (hy : y ∈ A') :
    y ∈ setBoundary A' ↔ y.1 ∈ setBoundary A ∨ y.1 ∈ S := by
  have hb := Set.ext_iff.1 h.isSplitting.boundary_eq ⟨y, hy⟩
  have hs := Set.ext_iff.1 h.isSplitting.preimage_eq ⟨y, hy⟩
  simp only [mem_union, mem_preimage] at hb hs
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases hb.1 hz with (h' | h') | h'
    · exact .inl ⟨_, h', rfl⟩
    · exact .inr (hs.2 (.inl h'))
    · exact .inr (hs.2 (.inr h'))
  · rintro (⟨z, hz, hzy⟩ | h')
    · have : z = (⟨y.1, h.mapsTo hy⟩ : A) := Subtype.ext hzy
      subst this; exact ⟨⟨y, hy⟩, hb.2 (.inl (.inl hz)), rfl⟩
    · rcases hs.1 h' with h' | h'
      exacts [⟨⟨y, hy⟩, hb.2 (.inl (.inr h')), rfl⟩, ⟨⟨y, hy⟩, hb.2 (.inr h'), rfl⟩]

/-- Off the surface, closures lift. -/
theorem mem_closure_preimage {M : Set E} (hM : M ⊆ A) {y : E × ℝ} (hy : y ∈ A') (hyS : y.1 ∉ S)
    (hS : IsClosed S) (hyM : y.1 ∈ closure M) :
    y ∈ closure (A' ∩ Prod.fst ⁻¹' (M \ S)) := by
  have hA' : IsCompact A' := GluingSpines.isCompact_of_isCompactPolyhedron h.isCompactPolyhedron
  have hc : IsCompact (closure (A' ∩ Prod.fst ⁻¹' (M \ S))) :=
    hA'.of_isClosed_subset isClosed_closure (closure_minimal inter_subset_left hA'.isClosed)
  have hsub : M \ S ⊆ Prod.fst '' closure (A' ∩ Prod.fst ⁻¹' (M \ S)) := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := h.exists_preimage (hM hx.1)
    exact ⟨z, subset_closure ⟨hz, hx⟩, rfl⟩
  have hmem : y.1 ∈ closure (M \ S) := by
    rw [sdiff_eq, inter_comm]
    exact hS.isOpen_compl.inter_closure ⟨hyS, hyM⟩
  obtain ⟨z, hz, hzy⟩ := closure_minimal hsub (hc.image continuous_fst).isClosed hmem
  rwa [h.eq_of_fst_eq hy (closure_minimal inter_subset_left hA'.isClosed hz) hyS hzy.symm]

/-- The outer boundary after the cut contains everything over the old one off the surface, and the
copies of a surface that is proper. -/
theorem mem_outerBoundary (hC : C ⊆ setBoundary A) (hSc : IsClosed S)
    (hp : IsProperSubmanifold 3 2 (Subtype.val ⁻¹' S : Set A)) {y : E × ℝ} (hy : y ∈ A')
    (hyS : y.1 ∈ S ∨ y.1 ∈ outerBoundary A C) :
    y ∈ outerBoundary A' (A' ∩ Prod.fst ⁻¹' C) := by
  by_cases hS : y.1 ∈ S
  swap
  · refine closure_mono ?_ (h.mem_closure_preimage
      (sdiff_subset.trans (setBoundary_subset A)) hy hS hSc (hyS.resolve_left hS))
    exact fun z hz => ⟨(h.mem_setBoundary_iff hz.1).2 (.inl hz.2.1.1), fun hc => hz.2.1.2 hc.2⟩
  have hA' : IsCompact A' := GluingSpines.isCompact_of_isCompactPolyhedron h.isCompactPolyhedron
  have hr := h.snd_eq hy hS
  set r := y.2 with hyr
  let F := A' ∩ {z | z.1 ∈ S ∧ z.2 = r}
  have hF : IsCompact F := hA'.inter_right
    ((hSc.preimage continuous_fst).inter (isClosed_eq continuous_snd continuous_const))
  have hc : IsCompact (closure (F \ Prod.fst ⁻¹' setBoundary A)) :=
    hF.of_isClosed_subset isClosed_closure (closure_minimal sdiff_subset hF.isClosed)
  have hinj : ∀ z ∈ F, ∀ w ∈ F, z.1 = w.1 → z = w := fun z hz w hw he =>
    Prod.ext he (hz.2.2.trans hw.2.2.symm)
  have honto : ∀ x ∈ S, ∃ z ∈ F, z.1 = x := by
    intro x hx
    rcases hr with h0 | h1
    · obtain ⟨z, hz, hzx⟩ := h.isSplitting.image_left.symm.subset
        (show (⟨x, h.surface_subset hx⟩ : A) ∈ _ from hx)
      exact ⟨z, ⟨z.2, hz.1, hz.2.trans h0.symm⟩, congrArg Subtype.val hzx⟩
    · obtain ⟨z, hz, hzx⟩ := h.isSplitting.image_right.symm.subset
        (show (⟨x, h.surface_subset hx⟩ : A) ∈ _ from hx)
      exact ⟨z, ⟨z.2, hz.1, hz.2.trans h1.symm⟩, congrArg Subtype.val hzx⟩
  have hsub : S \ setBoundary A ⊆ Prod.fst '' closure (F \ Prod.fst ⁻¹' setBoundary A) :=
    fun x hx => by
      obtain ⟨z, hz, rfl⟩ := honto x hx.1
      exact ⟨z, subset_closure ⟨hz, hx.2⟩, rfl⟩
  have hdense : y.1 ∈ closure (S \ setBoundary A) := by
    refine closure_mono ?_ (_root_.mem_closure_image (f := (Subtype.val : A → E)) (x := ⟨y.1, h.mapsTo hy⟩) continuous_subtype_val.continuousAt
      (mem_closure_surface_diff hp (x := (⟨y.1, h.mapsTo hy⟩ : A)) hS))
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hz.1, fun ⟨w, hw, hwz⟩ => hz.2 (Subtype.ext hwz ▸ hw)⟩
  obtain ⟨z, hz, hzy⟩ := closure_minimal hsub (hc.image continuous_fst).isClosed hdense
  obtain rfl : z = y := hinj z (closure_minimal sdiff_subset hF.isClosed hz) y ⟨hy, hS, hyr.symm⟩ hzy
  refine closure_mono ?_ hz
  exact fun w hw => ⟨(h.mem_setBoundary_iff hw.1.1).2 (.inr hw.1.2.1), fun hc' => hw.2 (hC hc'.2)⟩

/-- Off the surface, the outer boundary after the cut lies over the old one. -/
theorem fst_mem_outerBoundary {y : E × ℝ} (hy : y ∈ outerBoundary A' (A' ∩ Prod.fst ⁻¹' C))
    (hS : IsClosed S) (hyS : y.1 ∉ S) : y.1 ∈ outerBoundary A C := by
  have hopen : IsOpen (Prod.fst ⁻¹' Sᶜ : Set (E × ℝ)) := hS.isOpen_compl.preimage continuous_fst
  refine closure_mono ?_ (_root_.mem_closure_image continuous_fst.continuousAt
    (hopen.inter_closure ⟨hyS, hy⟩))
  rintro _ ⟨z, ⟨hzS, hzb, hzC⟩, rfl⟩
  have hz := setBoundary_subset _ hzb
  exact ⟨((h.mem_setBoundary_iff hz).1 hzb).resolve_right hzS, fun hc => hzC ⟨hz, hc⟩⟩

end IsBandCut

variable [FiniteDimensional ℝ E]

/-- The pieces of a polyhedron that miss a set form a polyhedron. -/
theorem isCompactPolyhedron_pieces_missing {X : Set E} (hX : IsCompactPolyhedron X) (L : Set E) :
    IsCompactPolyhedron {x ∈ X | Disjoint (connectedComponentIn X x) L} := by
  obtain ⟨K, hK, rfl⟩ := hX
  have : LocallyConnectedSpace K.space :=
    Pattern.locallyConnectedSpace_biUnion_convexHull hK
  set U : Set K.space := {x | Disjoint (Subtype.val '' connectedComponent x) L}
  have hU : IsClopen U := by
    have hconst : ∀ x y : K.space, y ∈ connectedComponent x → (y ∈ U ↔ x ∈ U) := fun x y hy => by
      show Disjoint _ L ↔ Disjoint _ L
      rw [connectedComponent_eq hy]
    refine ⟨⟨isOpen_iff_forall_mem_open.2 fun x hx => ⟨connectedComponent x,
      fun y hy h => hx ((hconst x y hy).1 h), isOpen_connectedComponent, mem_connectedComponent⟩⟩,
      isOpen_iff_forall_mem_open.2 fun x hx => ⟨connectedComponent x,
        fun y hy => (hconst x y hy).2 hx, isOpen_connectedComponent, mem_connectedComponent⟩⟩
  convert isCompactPolyhedron_of_isClopen ⟨K, hK, rfl⟩ hU using 1
  ext x
  constructor
  · rintro ⟨hx, hd⟩
    exact ⟨⟨x, hx⟩, by rwa [connectedComponentIn_eq_image hx] at hd, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, by rwa [connectedComponentIn_eq_image x.2]⟩

/-- **The level after a cut.** -/
theorem isTowerLevel_cut {H : Set E} (h : IsTowerLevel A C L P) (hb : IsPolyhedralBand A S H)
    (hA' : IsBandCut A S A') :
    IsTowerLevel A' (A' ∩ Prod.fst ⁻¹' C) (A' ∩ Prod.fst ⁻¹' newSides C L S)
      (A' ∩ Prod.fst ⁻¹' (P ∪ S ∩ setBoundary A)) := by
  have hSA : S ⊆ A := hb.surface_subset.trans hb.subset
  have hSc : IsClosed S :=
    (GluingSpines.isCompact_of_isCompactPolyhedron hb.surface_isCompactPolyhedron).isClosed
  obtain ⟨hR, 𝒯, h𝒯, h2, hR𝒯⟩ := exists_rim_graph h.isCompactPolyhedron
    hb.surface_isCompactPolyhedron hSA h.isManifold hb.witness.1
  have hRg : IsPolyhedralGraph (S ∩ setBoundary A) := ⟨hR, 𝒯, h𝒯, h2, hR𝒯.subset⟩
  have hnew : IsCompactPolyhedron (newSides C L S) :=
    GluingSpines.isCompactPolyhedron_union h.sides (isCompactPolyhedron_pieces_missing
      (CommonTriangulation.isCompactPolyhedron_inter hb.surface_isCompactPolyhedron h.cusp) L)
  have hnewC : newSides C L S ⊆ C := union_subset h.sides_subset fun x hx => hx.1.2
  have hnewP : newSides C L S ⊆ P ∪ S ∩ setBoundary A :=
    union_subset_union h.sides_subset_graph fun x hx => ⟨hx.1.1, h.cusp_subset hx.1.2⟩
  exact
    { isCompactPolyhedron := hA'.isCompactPolyhedron
      isManifold := hA'.isManifold
      cusp := hA'.preimage_polyhedron C h.cusp
      cusp_subset := fun y hy => (hA'.mem_setBoundary_iff hy.1).2 (.inl (h.cusp_subset hy.2))
      sides := hA'.preimage_polyhedron _ hnew
      sides_subset := inter_subset_inter_right _ (preimage_mono hnewC)
      graph := hA'.preimage_graph _ (h.graph.union hRg)
      graph_subset := fun y hy => (hA'.mem_setBoundary_iff hy.1).2
        (hy.2.elim (fun hp => .inl (h.graph_subset hp)) fun hr => .inl hr.2)
      sides_subset_graph := inter_subset_inter_right _ (preimage_mono hnewP)
      frontier_subset := fun y ⟨⟨hy, hyC⟩, hyo⟩ => ⟨hy, by
        by_cases hyS : y.1 ∈ S
        · exact .inr ⟨hyS, h.cusp_subset hyC⟩
        · exact .inl (h.frontier_subset ⟨hyC, hA'.fst_mem_outerBoundary hyo hSc hyS⟩)⟩ }

end Manifold3.Hyperbolisation
