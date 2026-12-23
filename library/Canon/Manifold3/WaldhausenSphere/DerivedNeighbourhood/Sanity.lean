import Canon.Lemmas.PiecewiseLinear.WeakTopology
import Canon.Lemmas.RegularNeighbourhood.Collapse
import Canon.Lemmas.RegularNeighbourhood.Coordinates
import Canon.Lemmas.RegularNeighbourhood.Existence
import Canon.Lemmas.RegularNeighbourhood.LineExamples
import Canon.Manifold3.WaldhausenSphere.DerivedNeighbourhood
import Canon.Published2.DerivedSubdivision.Sanity
import Canon.Published2.SimplicialNeighbourhood
import Canon.Topology.PiecewiseLinear.LocallyFinite.Sanity
import Mathlib.Topology.Separation.Connected

/-!
# Tests for derived neighbourhoods

The sets with derived neighbourhoods are the compact polyhedra.  A derived neighbourhood of `X` is
compact and has `X` in its interior.  It is the polyhedron of the simplicial neighbourhood of a full
subcomplex, and it collapses onto `X`.  There is a retraction onto `X`, and the neighbourhood is
connected exactly when `X` is.

On the line the derived neighbourhoods of a segment are the larger segments, and those of two points
are the unions of two disjoint segments around them.  In three-space an octahedron is a derived
neighbourhood of its centre.  All derived neighbourhoods of a point are star-shaped about it.

No nonempty polyhedron is a derived neighbourhood of itself, no segment is one of two points, and no
round ball is one of anything.
-/

namespace ComparisonTheorems.DerivedNeighbourhoodTests

open Geometry Set Topology Published2 Published2.DerivedSubdivision
  ComparisonTheorems.RegularNeighbourhood Geometry.SimplicialComplex.LocallyFiniteSanity

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X R : Set E}
  {K L : SimplicialComplex ℝ E} {c : Finset E → E} {σ : Finset E}

/-- Derived neighbourhoods are compact. -/
theorem isCompact (h : IsDerivedNeighbourhood X R) : IsCompact R := by
  obtain ⟨K, L, c, hc, hK, -, -, -, -, rfl⟩ := h
  exact ((finite_derivedSubdivision hK hc).subset fun s hs => hs.1).isCompact_biUnion fun s _ =>
    s.finite_toSet.isCompact_convexHull ℝ

/-- A derived neighbourhood of `X` is a neighbourhood of `X`. -/
theorem mem_nhdsSet (h : IsDerivedNeighbourhood X R) : R ∈ 𝓝ˢ X := by
  obtain ⟨K, L, c, hc, hK, hX, -, -, -, rfl⟩ := h
  set F := {s ∈ (derivedSubdivision K c hc).faces | ¬ (convexHull ℝ (s : Set E) ∩ X).Nonempty}
  have hF : F.Finite := (finite_derivedSubdivision hK hc).subset fun s hs => hs.1
  have hcl : IsClosed (⋃ s ∈ F, convexHull ℝ (s : Set E)) :=
    hF.isClosed_biUnion fun s _ => (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hX' : (⋃ s ∈ F, convexHull ℝ (s : Set E))ᶜ ∈ 𝓝ˢ X := by
    refine hcl.isOpen_compl.mem_nhdsSet.2 fun x hx h => ?_
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 h
    exact hs.2 ⟨x, hxs, hx⟩
  filter_upwards [hX, hX'] with x hx hx'
  rw [← space_derivedSubdivision hc, SimplicialComplex.mem_space_iff] at hx
  obtain ⟨s, hs, hxs⟩ := hx
  refine mem_iUnion₂.2 ⟨s, ⟨hs, ?_⟩, hxs⟩
  by_contra h
  exact hx' (mem_iUnion₂.2 ⟨s, ⟨hs, h⟩, hxs⟩)

/-- A point of a derived neighbourhood lies inside a simplex of the complex that has a vertex in the
subcomplex. -/
theorem exists_vertex_of_mem (hc : IsCentreMap K c) (hL : L ≤ K)
    (hσ : σ ∈ (derivedSubdivision K c hc).faces) {s : Finset E} (hs : s ∈ L.faces) (hsσ : c s ∈ σ)
    {x : E} (hx : x ∈ convexHull ℝ (σ : Set E)) : ∃ v ∈ L.vertices, coord K x v ≠ 0 := by
  classical
  by_contra! h
  have hxK : x ∈ K.space := by
    rw [← space_derivedSubdivision hc]
    exact SimplicialComplex.convexHull_subset_space hσ hx
  have hu := (coord_spec hxK).1
  -- the simplices with a face in the subcomplex
  have key {t : Finset E} (ht : t ∈ K.faces) (hst : s ⊆ t ∨ t ⊆ s) : ∃ v ∈ t, v ∈ L.vertices := by
    have hv {t : Finset E} (hts : t ⊆ s) (ht : t.Nonempty) : ∃ v ∈ t, v ∈ L.vertices := by
      obtain ⟨v, hv⟩ := ht
      exact ⟨v, hv, L.down_closed hs (Finset.singleton_subset_iff.2 (hts hv))
        (Finset.singleton_nonempty v)⟩
    rcases hst with hst | hts
    · obtain ⟨v, hvs, hvL⟩ := hv subset_rfl (L.nonempty_of_mem_faces hs)
      exact ⟨v, hst hvs, hvL⟩
    · exact hv hts (K.nonempty_of_mem_faces ht)
  obtain ⟨C, hne, hC, hch, hCu, hxC⟩ :=
    exists_chain_mem_convexHull hc hu (mem_convexHull_support_coord hxK)
  have hτ : C.image c ∈ (derivedSubdivision K c hc).faces :=
    ⟨C, hne, hC, hch, Finset.coe_image⟩
  obtain ⟨z, hzσ, hz⟩ := convexHull_nonempty_iff.1 ⟨x, (derivedSubdivision K c hc)
    |>.inter_subset_convexHull hσ hτ ⟨hx, by rwa [Finset.coe_image]⟩⟩
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
  obtain ⟨v, hvt, hv⟩ := key (hC ht) (((mem_faces_derivedSubdivision_iff hc).1 hσ).2.2 s (hL hs) t
    (hC ht) hsσ hzσ)
  exact Finsupp.mem_support_iff.1 (hCu t ht hvt) (h v hv)

/-- A polyhedron is a retract of its derived neighbourhoods. -/
theorem exists_retraction [FiniteDimensional ℝ E] (h : IsDerivedNeighbourhood X R) :
    ∃ r : E → E, ContinuousOn r R ∧ MapsTo r R X ∧ ∀ x ∈ X, r x = x := by
  classical
  obtain ⟨K, L, c, hc, hK, -, hL, rfl, hfull, rfl⟩ := h
  have hV : L.vertices.Finite := by
    refine ((hK.preimage Finset.singleton_injective.injOn)).subset fun v hv => hL hv
  set V := hV.toFinset with hVdef
  have hmem {v : E} : v ∈ V ↔ v ∈ L.vertices := hV.mem_toFinset
  set m : E → ℝ := fun x => ∑ v ∈ V, coord K x v
  have hR {x : E} (hx : x ∈ ⋃ s ∈ {s ∈ (derivedSubdivision K c hc).faces |
      (convexHull ℝ (s : Set E) ∩ L.space).Nonempty}, convexHull ℝ (s : Set E)) :
      x ∈ K.space ∧ ∃ v ∈ V, coord K x v ≠ 0 := by
    obtain ⟨σ, ⟨hσ, hσL⟩, hxσ⟩ := mem_iUnion₂.1 hx
    obtain ⟨s, hs, hsσ⟩ := (convexHull_inter_space_nonempty_iff hc hL hσ).1 hσL
    obtain ⟨v, hv, hvx⟩ := exists_vertex_of_mem hc hL hσ hs hsσ hxσ
    exact ⟨space_derivedSubdivision hc ▸ SimplicialComplex.convexHull_subset_space hσ hxσ, v,
      hmem.2 hv, hvx⟩
  have hm {x : E} (h : ∃ v ∈ V, coord K x v ≠ 0) : 0 < m x := by
    obtain ⟨v, hv, hvx⟩ := h
    exact Finset.sum_pos' (fun v _ => coord_nonneg K x v)
      ⟨v, hv, (coord_nonneg K x v).lt_of_ne' hvx⟩
  refine ⟨fun x => (m x)⁻¹ • ∑ v ∈ V, coord K x v • v, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hw (v : E) : ContinuousOn (fun x => coord K x v) K.space :=
      (continuousOn_coord hK fun w => if w = v then (1 : ℝ) else 0).congr fun x _ => by
        simp [Finsupp.linearCombination_apply, Finsupp.sum]
    have hw' (v : E) := (hw v).mono fun x hx => (hR hx).1
    exact ((continuousOn_finsetSum V fun v _ => hw' v).inv₀ fun x hx =>
      (hm (hR hx).2).ne').smul (continuousOn_finsetSum V fun v _ =>
        (hw' v).smul continuousOn_const)
  · obtain ⟨hxK, hx⟩ := hR hx
    have hpos := hm hx
    obtain ⟨v, hv, hvx⟩ := hx
    set u := V.filter fun v => coord K x v ≠ 0
    have huL : u ∈ L.faces := by
      refine hfull u (K.down_closed (coord_spec hxK).1 (fun v hv => ?_)
        ⟨v, Finset.mem_filter.2 ⟨hv, hvx⟩⟩) fun v hv => hmem.1 (Finset.mem_filter.1 hv).1
      exact Finsupp.mem_support_iff.2 (Finset.mem_filter.1 hv).2
    refine SimplicialComplex.mem_space_iff.2 ⟨u, huL, ?_⟩
    have h1 : ∑ v ∈ V, coord K x v • v = ∑ v ∈ u, coord K x v • v :=
      (Finset.sum_filter_of_ne (p := fun v => coord K x v ≠ 0) fun v _ h h0 =>
        h (by rw [h0, zero_smul])).symm
    have h2 : m x = ∑ v ∈ u, coord K x v := (Finset.sum_filter_of_ne fun v _ h => h).symm
    dsimp only
    rw [h1, Finset.smul_sum]
    simp_rw [smul_smul]
    refine (convex_convexHull ℝ _).sum_mem (fun v _ => mul_nonneg (inv_nonneg.2 hpos.le)
      (coord_nonneg K x v)) ?_ fun v hv => subset_convexHull ℝ _ hv
    rw [← Finset.mul_sum, ← h2, inv_mul_cancel₀ hpos.ne']
  · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨-, h1, hw⟩ := coord_spec (SimplicialComplex.convexHull_subset_space (hL hs) hxs)
    have hz (v : E) (hv : v ∉ V) : coord K x v = 0 := by
      refine Finsupp.notMem_support_iff.1 fun h => hv (hmem.2 ?_)
      exact L.down_closed hs (Finset.singleton_subset_iff.2
        (support_coord_subset (hL hs) hxs h)) (Finset.singleton_nonempty v)
    have hm1 : m x = 1 := (SimplicialComplex.coordSum_eq_sum hz).symm.trans h1
    dsimp only
    rw [hm1, inv_one, one_smul, ← SimplicialComplex.weightedSum_eq_sum hz, hw]

/-- A derived neighbourhood is connected exactly when the polyhedron is. -/
theorem isConnected_iff [FiniteDimensional ℝ E] (h : IsDerivedNeighbourhood X R) :
    IsConnected R ↔ IsConnected X := by
  have hX := subset_of_mem_nhdsSet (mem_nhdsSet h)
  constructor
  · intro hR
    obtain ⟨r, hr, hrX, hrx⟩ := exists_retraction h
    convert hR.image r hr using 1
    exact Subset.antisymm (fun x hx => ⟨x, hX hx, hrx x hx⟩) hrX.image_subset
  · rintro ⟨⟨x, hx⟩, hXc⟩
    refine ⟨⟨x, hX hx⟩, isPreconnected_of_forall x fun y hy => ?_⟩
    obtain ⟨K, L, c, hc, -, -, -, -, -, rfl⟩ := h
    obtain ⟨s, ⟨hs, z, hzs, hzX⟩, hys⟩ := mem_iUnion₂.1 hy
    refine ⟨X ∪ convexHull ℝ (s : Set E), union_subset hX
      (subset_biUnion_of_mem (u := fun s : Finset E => convexHull ℝ (s : Set E)) ?_), .inl hx,
      .inr hys, hXc.union z hzX hzs (convex_convexHull ℝ _).isPreconnected⟩
    exact ⟨hs, z, hzs, hzX⟩

/-- The derived neighbourhoods of a point are star-shaped about it. -/
theorem starConvex {p : E} (h : IsDerivedNeighbourhood {p} R) : StarConvex ℝ p R := by
  obtain ⟨K, L, c, hc, -, -, -, -, -, rfl⟩ := h
  refine starConvex_iUnion₂ fun s hs => ?_
  obtain ⟨q, hqs, rfl⟩ := hs.2
  exact (convex_convexHull ℝ _).starConvex hqs

/-- A derived neighbourhood collapses onto the polyhedron. -/
theorem polyhedronCollapses (h : IsDerivedNeighbourhood X R) :
    SimplicialComplex.PolyhedronCollapses R X := by
  obtain ⟨K, L, c, hc, hK, -, hL, rfl, hfull, rfl⟩ := h
  exact polyhedronCollapses_of_full hc hK hL hfull

/-- The sets with derived neighbourhoods are the compact polyhedra. -/
theorem exists_iff [FiniteDimensional ℝ E] : (∃ R, IsDerivedNeighbourhood X R) ↔
    ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = X := by
  constructor
  · rintro ⟨R, K, L, c, hc, hK, -, hL, hX, -⟩
    exact ⟨L, hK.subset hL, hX⟩
  · intro hX
    obtain ⟨K, L, hK, hX, hL, hLX, hfull⟩ := exists_full_subcomplex hX
    exact ⟨_, K, L, _, isCentreMap_barycentre K, hK, subset_interior_iff_mem_nhdsSet.1 hX, hL, hLX,
      hfull, rfl⟩

/-- A derived neighbourhood is the polyhedron of the simplicial neighbourhood `N(L', K')` of a full
subcomplex `L'` with polyhedron `X`. -/
theorem exists_eq_neighbourhood (h : IsDerivedNeighbourhood X R) :
    ∃ K' L' : SimplicialComplex ℝ E, K'.faces.Finite ∧ K'.space ∈ 𝓝ˢ X ∧ L' ≤ K' ∧ L'.space = X ∧
      (∀ s ∈ K'.faces, (∀ v ∈ s, v ∈ L'.vertices) → s ∈ L'.faces) ∧
      R = ⋃ s ∈ (SimplicialNeighbourhood.neighbourhood K'.toPreAbstractSimplicialComplex
        L'.toPreAbstractSimplicialComplex).faces, convexHull ℝ (s : Set E) := by
  obtain ⟨K, L, c, hc, hK, hKX, hL, rfl, hfull, rfl⟩ := h
  have hcL := isCentreMap_of_subset hc hL
  refine ⟨derivedSubdivision K c hc, derivedSubdivision L c hcL, finite_derivedSubdivision hK hc,
    by rwa [space_derivedSubdivision], ?_, space_derivedSubdivision hcL,
    fun s => mem_faces_derivedSubdivision_of_subcomplex hc hcL hL, ?_⟩
  · rintro s ⟨C, hne, hC, h⟩
    exact ⟨C, hne, hC.trans hL, h⟩
  · have key {t : Finset E} (ht : t ∈ (derivedSubdivision K c hc).faces) :
        (convexHull ℝ (t : Set E) ∩ L.space).Nonempty ↔
          ∃ v ∈ t, {v} ∈ (derivedSubdivision L c hcL).faces := by
      rw [convexHull_inter_space_nonempty_iff hc hL ht]
      constructor
      · rintro ⟨s, hs, hst⟩
        exact ⟨c s, hst, (DerivedSubdivisionTests.singleton_mem_faces_iff hcL).2 ⟨s, hs, rfl⟩⟩
      · rintro ⟨v, hv, h⟩
        obtain ⟨s, hs, rfl⟩ := (DerivedSubdivisionTests.singleton_mem_faces_iff hcL).1 h
        exact ⟨s, hs, hv⟩
    refine Subset.antisymm (iUnion₂_subset fun s hs => ?_) (iUnion₂_subset fun s hs => ?_)
    · exact subset_biUnion_of_mem (u := fun s : Finset E => convexHull ℝ (s : Set E))
        ⟨(derivedSubdivision K c hc).nonempty_of_mem_faces hs.1, s, hs.1, subset_rfl,
          (key hs.1).1 hs.2⟩
    · obtain ⟨-, t, ht, hst, hv⟩ := hs
      exact (convexHull_mono (Finset.coe_subset.2 hst)).trans
        (subset_biUnion_of_mem (u := fun s : Finset E => convexHull ℝ (s : Set E))
          ⟨ht, (key ht).2 hv⟩)

/-- A nonempty polyhedron is no derived neighbourhood of itself. -/
theorem not_self [Nontrivial E] (hX : X.Nonempty) : ¬ IsDerivedNeighbourhood X X := fun h => by
  have ho : IsOpen X :=
    isOpen_iff_mem_nhds.2 fun x hx => mem_nhdsSet_iff_forall.1 (mem_nhdsSet h) x hx
  have hu : X = univ := IsClopen.eq_univ ⟨(isCompact h).isClosed, ho⟩ hX
  have := NormedSpace.noncompactSpace ℝ E
  exact noncompact_univ E (hu ▸ isCompact h)

end General

/-! ### The line -/

/-- The inner points of a segment of the line. -/
theorem mem_simplexInterior_pair {p m q : ℝ} (hpm : p < m) (hmq : m < q) :
    m ∈ OpenStar.simplexInterior {p, q} := by
  refine ⟨(SimplicialComplex.convexHull_coe_pair (hpm.trans hmq).le).ge ⟨hpm.le, hmq.le⟩,
    fun h => ?_⟩
  obtain ⟨t, ht, hm⟩ := mem_iUnion₂.1 h
  obtain ⟨z, hz, hzt⟩ := Finset.exists_of_ssubset ht
  rcases Finset.mem_insert.1 hz with rfl | hz
  · have h : (t : Set ℝ) ⊆ {q} := fun y hy => (Finset.mem_insert.1 (ht.1 hy)).elim
      (fun e => absurd hy (e ▸ hzt)) Finset.mem_singleton.1
    exact hmq.ne (convexHull_min h (convex_singleton q) hm)
  · have h : (t : Set ℝ) ⊆ {p} := fun y hy => (Finset.mem_insert.1 (ht.1 hy)).elim id
      (fun e => absurd hy ((Finset.mem_singleton.1 e).trans (Finset.mem_singleton.1 hz).symm ▸ hzt))
    exact hpm.ne' (convexHull_min h (convex_singleton p) hm)

/-- Larger segments are derived neighbourhoods of a segment of the line. -/
theorem isDerivedNeighbourhood_Icc {a b c d : ℝ} (hca : c < a) (hab : a ≤ b) (hbd : b < d) :
    IsDerivedNeighbourhood (Icc a b) (Icc c d) := by
  classical
  set V : Finset ℝ := {c - 1, a, b, d + 1} with hVdef
  have hV {v : ℝ} : v ∈ V ↔ v = c - 1 ∨ v = a ∨ v = b ∨ v = d + 1 := by simp [hVdef]
  have hab' {v : ℝ} : v ∈ ({a, b} : Finset ℝ) ↔ v = a ∨ v = b := by simp
  have hLV {v : ℝ} (hv : v ∈ ({a, b} : Finset ℝ)) : v ∈ V ∧ a ≤ v ∧ v ≤ b := by
    rcases hab'.1 hv with rfl | rfl
    exacts [⟨hV.2 (.inr (.inl rfl)), le_rfl, hab⟩, ⟨hV.2 (.inr (.inr (.inl rfl))), hab, le_rfl⟩]
  have hL : lineComplex {a, b} ≤ lineComplex V := by
    rintro s ⟨hs, hsV, h⟩
    refine ⟨hs, fun v hv => (hLV (hsV hv)).1, fun x hx y hy v hv hxv => ?_⟩
    have hx' := (hLV (hsV hx)).2
    have hy' := (hLV (hsV hy)).2
    rcases hV.1 hv with rfl | rfl | rfl | rfl
    · linarith
    · exact h x hx y hy _ (hab'.2 (.inl rfl)) hxv
    · exact h x hx y hy _ (hab'.2 (.inr rfl)) hxv
    · linarith
  have hspace : (lineComplex {a, b}).space = Icc a b := by
    have h : ({a, b} : Finset ℝ).Nonempty := Finset.insert_nonempty _ _
    rw [space_lineComplex h]
    congr 1
    · exact (Finset.min'_le _ _ (hab'.2 (.inl rfl))).antisymm (hLV (Finset.min'_mem _ h)).2.1
    · exact (hLV (Finset.max'_mem _ h)).2.2.antisymm (Finset.le_max' _ _ (hab'.2 (.inr rfl)))
  -- the centres of the two outer edges are the end points of the neighbourhood
  let cen : Finset ℝ → ℝ := fun s =>
    if s = {c - 1, a} then c else if s = {b, d + 1} then d else s.centroid ℝ id
  have hcen : IsCentreMap (lineComplex V) cen := fun s hs => by
    dsimp only [cen]
    split_ifs with h₁ h₂
    · exact h₁ ▸ mem_simplexInterior_pair (by linarith) hca
    · exact h₂ ▸ mem_simplexInterior_pair hbd (by linarith)
    · exact DerivedSubdivisionTests.isCentreMap_centroid _ s hs
  have h : IsDerivedNeighbourhood (Icc a b) (⋃ s ∈ {s ∈ (derivedSubdivision (lineComplex V) cen
      hcen).faces | (convexHull ℝ (s : Set ℝ) ∩ Icc a b).Nonempty}, convexHull ℝ (s : Set ℝ)) := by
    refine ⟨lineComplex V, lineComplex {a, b}, cen, hcen, finite_faces_lineComplex V, ?_, hL,
      hspace, fun s hs h => ⟨hs.1, fun v hv => mem_vertices_lineComplex.1 (h v hv),
        fun x hx y hy v hv => hs.2.2 x hx y hy v (hLV hv).1⟩, rfl⟩
    have hne : V.Nonempty := ⟨a, hV.2 (.inr (.inl rfl))⟩
    have hI : Ioo (c - 1) (d + 1) ∈ 𝓝ˢ (Icc a b) := isOpen_Ioo.mem_nhdsSet.2 fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine Filter.mem_of_superset hI fun x hx => ?_
    rw [space_lineComplex hne]
    exact ⟨(V.min'_le _ (hV.2 (.inl rfl))).trans hx.1.le,
      hx.2.le.trans (V.le_max' _ (hV.2 (.inr (.inr (.inr rfl)))))⟩
  have hA : ({c - 1, a} : Finset ℝ) ∈ (lineComplex V).faces := by
    refine pair_mem_faces_lineComplex (hV.2 (.inl rfl)) (hV.2 (.inr (.inl rfl))) (by linarith)
      fun v hv hlt => ?_
    rcases hV.1 hv with rfl | rfl | rfl | rfl <;> linarith
  have hB : ({b, d + 1} : Finset ℝ) ∈ (lineComplex V).faces := by
    refine pair_mem_faces_lineComplex (hV.2 (.inr (.inr (.inl rfl))))
      (hV.2 (.inr (.inr (.inr rfl)))) (by linarith) fun v hv hlt => ?_
    rcases hV.1 hv with rfl | rfl | rfl | rfl <;> linarith
  have hcA : cen {c - 1, a} = c := if_pos rfl
  have hcB : cen {b, d + 1} = d := by
    refine (if_neg fun h => ?_).trans (if_pos rfl)
    have : d + 1 ∈ ({c - 1, a} : Finset ℝ) := h ▸ by simp
    rcases Finset.mem_insert.1 this with h | h
    · linarith
    · linarith [Finset.mem_singleton.1 h]
  have hva : a ∈ (lineComplex V).vertices := mem_vertices_lineComplex.2 (hV.2 (.inr (.inl rfl)))
  have hvb : b ∈ (lineComplex V).vertices :=
    mem_vertices_lineComplex.2 (hV.2 (.inr (.inr (.inl rfl))))
  convert h using 1
  refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun σ hσ => ?_)
  · rcases lt_or_ge x a with hxa | hxa
    · have hσ := (DerivedSubdivisionTests.pair_mem_faces_iff hcen hA hva).2
        (.inr (by simp))
      rw [hcA, DerivedSubdivisionTests.apply_singleton hcen hva] at hσ
      rw [mem_iUnion₂]
      refine ⟨_, ⟨hσ, a, subset_convexHull ℝ _ (by simp), le_rfl, hab⟩, ?_⟩
      rw [SimplicialComplex.convexHull_coe_pair hca.le]
      exact ⟨hx.1, hxa.le⟩
    rcases lt_or_ge b x with hxb | hxb
    · have hσ := (DerivedSubdivisionTests.pair_mem_faces_iff hcen hvb hB).2
        (.inl (by simp))
      rw [hcB, DerivedSubdivisionTests.apply_singleton hcen hvb] at hσ
      rw [mem_iUnion₂]
      refine ⟨_, ⟨hσ, b, subset_convexHull ℝ _ (by simp), hab, le_rfl⟩, ?_⟩
      rw [SimplicialComplex.convexHull_coe_pair hbd.le]
      exact ⟨hxb.le, hx.2⟩
    · exact subset_of_mem_nhdsSet (mem_nhdsSet h) ⟨hxa, hxb⟩
  · refine convexHull_min (fun z hz => ?_) (convex_Icc c d)
    obtain ⟨hσ, hσL⟩ := hσ
    rw [← hspace] at hσL
    obtain ⟨s, hs, hsσ⟩ := (convexHull_inter_space_nonempty_iff hcen hL hσ).1 hσL
    obtain ⟨-, h₁, h₂⟩ := (mem_faces_derivedSubdivision_iff hcen).1 hσ
    obtain ⟨u, hu, rfl⟩ := h₁ z hz
    obtain ⟨v, hvu, hv⟩ : ∃ v ∈ u, v ∈ ({a, b} : Finset ℝ) := by
      rcases h₂ s (hL hs) u hu hsσ hz with hsu | hus
      · obtain ⟨v, hv⟩ := hs.1
        exact ⟨v, hsu hv, hs.2.1 hv⟩
      · obtain ⟨v, hv⟩ := hu.1
        exact ⟨v, hv, hs.2.1 (hus hv)⟩
    have hv' := (hLV hv).2
    dsimp only [cen]
    split_ifs with hu₁ hu₂
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩
    refine convexHull_min (fun y hy => ?_) (convex_Icc c d)
      (DerivedSubdivisionTests.isCentreMap_centroid _ u hu).1
    rcases hV.1 (hu.2.1 hy) with rfl | rfl | rfl | rfl
    · refine absurd (Finset.Subset.antisymm (fun w hw => ?_) ?_) hu₁
      · have hwa := hu.2.2 _ hy w hw a (hV.2 (.inr (.inl rfl))) (by linarith)
        rcases hV.1 (hu.2.1 hw) with rfl | rfl | rfl | rfl
        · simp
        · simp
        · simp [hwa.antisymm hab]
        · linarith
      · have hva' := hu.2.2 _ hy v hvu a (hV.2 (.inr (.inl rfl))) (by linarith)
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hy, hva'.antisymm hv'.1 ▸ hvu⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · refine absurd (Finset.Subset.antisymm (fun w hw => ?_) ?_) hu₂
      · have hbw : b ≤ w := by
          by_contra! h
          linarith [hu.2.2 _ hw _ hy b (hV.2 (.inr (.inr (.inl rfl)))) h]
        rcases hV.1 (hu.2.1 hw) with rfl | rfl | rfl | rfl
        · linarith
        · simp [hbw.antisymm hab]
        · simp
        · simp
      · have hbv : b ≤ v := by
          by_contra! h
          linarith [hu.2.2 _ hvu _ hy b (hV.2 (.inr (.inr (.inl rfl)))) h]
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hv'.2.antisymm hbv ▸ hvu, hy⟩

/-- On the line the derived neighbourhoods of a segment, or of a point, are the larger segments. -/
theorem isDerivedNeighbourhood_Icc_iff {a b : ℝ} (hab : a ≤ b) {R : Set ℝ} :
    IsDerivedNeighbourhood (Icc a b) R ↔ ∃ c d, c < a ∧ b < d ∧ R = Icc c d := by
  refine ⟨fun h => ?_, fun ⟨c, d, hca, hbd, hR⟩ => hR ▸ isDerivedNeighbourhood_Icc hca hab hbd⟩
  have hR := eq_Icc_of_connected_compact ((isConnected_iff h).2 (isConnected_Icc hab)) (isCompact h)
  have hn (x : ℝ) (hx : x ∈ Icc a b) : x ∈ interior R :=
    subset_interior_iff_mem_nhdsSet.2 (mem_nhdsSet h) hx
  rw [hR, interior_Icc] at hn
  exact ⟨_, _, (hn a ⟨le_rfl, hab⟩).1, (hn b ⟨hab, le_rfl⟩).2, hR⟩

/-- A segment around two points of the line is no derived neighbourhood of them: the subcomplex has
to be full. -/
theorem not_isDerivedNeighbourhood_pair (c d : ℝ) :
    ¬ IsDerivedNeighbourhood ({0, 1} : Set ℝ) (Icc c d) := fun h => by
  have h0 : (0 : ℝ) ∈ Icc c d := subset_of_mem_nhdsSet (mem_nhdsSet h) (.inl rfl)
  have hc := (isConnected_iff h).1 (isConnected_Icc (h0.1.trans h0.2))
  have : (1 / 2 : ℝ) ∈ ({0, 1} : Set ℝ) :=
    hc.isPreconnected.Icc_subset (.inl rfl) (.inr rfl) ⟨by norm_num, by norm_num⟩
  norm_num at this

/-- Two disjoint segments around two points of the line form a derived neighbourhood of them. -/
theorem isDerivedNeighbourhood_pair {a b c d : ℝ} (ha : a < 0) (hb : 0 < b) (hbc : b < c)
    (hc : c < 1) (hd : 1 < d) : IsDerivedNeighbourhood ({0, 1} : Set ℝ) (Icc a b ∪ Icc c d) := by
  classical
  obtain ⟨m, hbm, hmc⟩ := exists_between hbc
  set V : Finset ℝ := {a - 1, 0, m, 1, d + 1} with hVdef
  have hV {v : ℝ} : v ∈ V ↔ v = a - 1 ∨ v = 0 ∨ v = m ∨ v = 1 ∨ v = d + 1 := by simp [hVdef]
  -- the centres of the four edges are the end points of the two segments
  let cen : Finset ℝ → ℝ := fun s => if s = {a - 1, 0} then a else if s = {0, m} then b else
    if s = {m, 1} then c else if s = {1, d + 1} then d else s.centroid ℝ id
  have hcen : IsCentreMap (lineComplex V) cen := fun s hs => by
    dsimp only [cen]
    split_ifs with h₁ h₂ h₃ h₄
    · exact h₁ ▸ mem_simplexInterior_pair (by linarith) ha
    · exact h₂ ▸ mem_simplexInterior_pair hb hbm
    · exact h₃ ▸ mem_simplexInterior_pair hmc hc
    · exact h₄ ▸ mem_simplexInterior_pair hd (by linarith)
    · exact DerivedSubdivisionTests.isCentreMap_centroid _ s hs
  have hpair {x y x' y' : ℝ} (h : x < y) (h' : x' < y') (he : ({x, y} : Finset ℝ) = {x', y'}) :
      x = x' := by
    have hx : x ∈ ({x', y'} : Finset ℝ) := he ▸ Finset.mem_insert_self x {y}
    have hy : y ∈ ({x', y'} : Finset ℝ) := he ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> linarith
  have hE {x y : ℝ} (hx : x ∈ V) (hy : y ∈ V) (hxy : x < y) (h : ∀ v ∈ V, v ≤ x ∨ y ≤ v) :
      {x, y} ∈ (lineComplex V).faces :=
    pair_mem_faces_lineComplex hx hy hxy.le fun v hv hxv => (h v hv).resolve_left hxv.not_ge
  have h0 : {0} ∈ (lineComplex V).faces := mem_vertices_lineComplex.2 (by simp [hVdef])
  have h1 : {1} ∈ (lineComplex V).faces := mem_vertices_lineComplex.2 (by simp [hVdef])
  have hE₁ : {a - 1, 0} ∈ (lineComplex V).faces := hE (by simp [hVdef]) (by simp [hVdef])
    (by linarith) fun v hv => by
      rcases hV.1 hv with rfl | rfl | rfl | rfl | rfl
      exacts [.inl le_rfl, .inr le_rfl, .inr (by linarith), .inr (by linarith), .inr (by linarith)]
  have hE₂ : {0, m} ∈ (lineComplex V).faces := hE (by simp [hVdef]) (by simp [hVdef])
    (by linarith) fun v hv => by
      rcases hV.1 hv with rfl | rfl | rfl | rfl | rfl
      exacts [.inl (by linarith), .inl le_rfl, .inr le_rfl, .inr (by linarith), .inr (by linarith)]
  have hE₃ : {m, 1} ∈ (lineComplex V).faces := hE (by simp [hVdef]) (by simp [hVdef])
    (by linarith) fun v hv => by
      rcases hV.1 hv with rfl | rfl | rfl | rfl | rfl
      exacts [.inl (by linarith), .inl (by linarith), .inl le_rfl, .inr le_rfl, .inr (by linarith)]
  have hE₄ : {1, d + 1} ∈ (lineComplex V).faces := hE (by simp [hVdef]) (by simp [hVdef])
    (by linarith) fun v hv => by
      rcases hV.1 hv with rfl | rfl | rfl | rfl | rfl
      exacts [.inl (by linarith), .inl (by linarith), .inl (by linarith), .inl le_rfl, .inr le_rfl]
  have hc0 := DerivedSubdivisionTests.apply_singleton hcen h0
  have hc1 := DerivedSubdivisionTests.apply_singleton hcen h1
  have hc₁ : cen {a - 1, 0} = a := if_pos rfl
  have hc₂ : cen {0, m} = b := by
    refine (if_neg fun h => ?_).trans (if_pos rfl)
    linarith [hpair (by linarith) (by linarith) h]
  have hc₃ : cen {m, 1} = c := by
    refine (if_neg fun h => ?_).trans ((if_neg fun h => ?_).trans (if_pos rfl))
    all_goals linarith [hpair (by linarith) (by linarith) h]
  have hc₄ : cen {1, d + 1} = d := by
    refine (if_neg fun h => ?_).trans ((if_neg fun h => ?_).trans ((if_neg fun h => ?_).trans
      (if_pos rfl)))
    all_goals linarith [hpair (by linarith) (by linarith) h]
  have hN0 {s : Finset ℝ} (hs : s ∈ (lineComplex V).faces) (h : 0 ∈ s) :
      s = {0} ∨ s = {a - 1, 0} ∨ s = {0, m} :=
    eq_of_mem_faces_lineComplex hs h (by simp [hVdef]) (by simp [hVdef]) (by linarith) (by linarith)
      fun v hv => by
        rcases hV.1 hv with rfl | rfl | rfl | rfl | rfl
        exacts [.inl le_rfl, .inr (.inl rfl), .inr (.inr le_rfl), .inr (.inr (by linarith)),
          .inr (.inr (by linarith))]
  have hN1 {s : Finset ℝ} (hs : s ∈ (lineComplex V).faces) (h : 1 ∈ s) :
      s = {1} ∨ s = {m, 1} ∨ s = {1, d + 1} :=
    eq_of_mem_faces_lineComplex hs h (by simp [hVdef]) (by simp [hVdef]) (by linarith) (by linarith)
      fun v hv => by
        rcases hV.1 hv with rfl | rfl | rfl | rfl | rfl
        exacts [.inl (by linarith), .inl (by linarith), .inl le_rfl, .inr (.inl rfl),
          .inr (.inr le_rfl)]
  have hL : SimplicialComplex.realPoints {0, 1} ≤ lineComplex V := by
    rintro _ ⟨x, rfl | rfl, rfl⟩
    exacts [h0, h1]
  refine ⟨lineComplex V, SimplicialComplex.realPoints {0, 1}, cen, hcen, finite_faces_lineComplex V,
    space_lineComplex_mem_nhdsSet (a := a - 1) (b := d + 1) (by simp [hVdef]) (by simp [hVdef]) ?_,
    hL, SimplicialComplex.space_realPoints _, fun s hs hsL => ?_, Subset.antisymm ?_ ?_⟩
  · rintro x (rfl | rfl) <;> constructor <;> linarith
  · -- no edge joins the two points
    have hv {v : ℝ} (hv : v ∈ s) : v = 0 ∨ v = 1 := by
      obtain ⟨y, hy, hyv⟩ := hsL v hv
      rw [Finset.singleton_inj.1 hyv]
      exact hy
    obtain ⟨x, hx⟩ := hs.1
    rcases hv hx with rfl | rfl
    · rcases hN0 hs hx with rfl | rfl | rfl
      · exact ⟨0, .inl rfl, rfl⟩
      · rcases hv (Finset.mem_insert_self _ _) with h | h <;> linarith
      · rcases hv (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with h | h <;> linarith
    · rcases hN1 hs hx with rfl | rfl | rfl
      · exact ⟨1, .inr rfl, rfl⟩
      · rcases hv (Finset.mem_insert_self _ _) with h | h <;> linarith
      · rcases hv (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with h | h <;> linarith
  · have hsub {s t : Finset ℝ} (hs : s ∈ (lineComplex V).faces) (ht : t ∈ (lineComplex V).faces)
        (hst : s ⊆ t ∨ t ⊆ s) (hX : cen s ∈ ({0, 1} : Set ℝ) ∨ cen t ∈ ({0, 1} : Set ℝ))
        (h : cen s ≤ cen t) : Icc (cen s) (cen t) ⊆
          ⋃ s ∈ {s ∈ (derivedSubdivision (lineComplex V) cen hcen).faces |
            (convexHull ℝ (s : Set ℝ) ∩ {0, 1}).Nonempty}, convexHull ℝ (s : Set ℝ) := by
      intro x hx
      refine mem_iUnion₂.2 ⟨{cen s, cen t},
        ⟨(DerivedSubdivisionTests.pair_mem_faces_iff hcen hs ht).2 hst, ?_⟩,
        (SimplicialComplex.convexHull_coe_pair h).ge hx⟩
      exact hX.elim (fun hX => ⟨_, subset_convexHull ℝ _ (by simp), hX⟩)
        fun hX => ⟨_, subset_convexHull ℝ _ (by simp), hX⟩
    have k₁ := hsub hE₁ h0 (.inr (by simp)) (.inr (.inl hc0)) (by rw [hc₁, hc0]; exact ha.le)
    have k₂ := hsub h0 hE₂ (.inl (by simp)) (.inl (.inl hc0)) (by rw [hc₂, hc0]; exact hb.le)
    have k₃ := hsub hE₃ h1 (.inr (by simp)) (.inr (.inr hc1)) (by rw [hc₃, hc1]; exact hc.le)
    have k₄ := hsub h1 hE₄ (.inl (by simp)) (.inl (.inr hc1)) (by rw [hc₄, hc1]; exact hd.le)
    rw [hc₁, hc0] at k₁
    rw [hc₂, hc0] at k₂
    rw [hc₃, hc1] at k₃
    rw [hc₄, hc1] at k₄
    rw [← Icc_union_Icc_eq_Icc ha.le hb.le, ← Icc_union_Icc_eq_Icc hc.le hd.le]
    exact union_subset (union_subset k₁ k₂) (union_subset k₃ k₄)
  · refine iUnion₂_subset fun σ ⟨hσ, hσL⟩ => ?_
    rw [← SimplicialComplex.space_realPoints {0, 1}] at hσL
    obtain ⟨_, ⟨p, hp, rfl⟩, hpσ⟩ := (convexHull_inter_space_nonempty_iff hcen hL hσ).1 hσL
    obtain ⟨-, h₁, h₂⟩ := (mem_faces_derivedSubdivision_iff hcen).1 hσ
    have hu {u : Finset ℝ} (hu : u ∈ (lineComplex V).faces) (huσ : cen u ∈ σ)
        (hpV : {p} ∈ (lineComplex V).faces) : p ∈ u := by
      rcases h₂ _ hpV u hu hpσ huσ with h | h
      · exact Finset.singleton_subset_iff.1 h
      · obtain ⟨x, hx⟩ := hu.1
        exact Finset.mem_singleton.1 (h hx) ▸ hx
    rcases hp with rfl | rfl
    · refine (convexHull_min (fun z hz => ?_) (convex_Icc a b)).trans subset_union_left
      obtain ⟨u, hu', rfl⟩ := h₁ z hz
      rcases hN0 hu' (hu hu' hz h0) with rfl | rfl | rfl
      · rw [hc0]; exact ⟨ha.le, hb.le⟩
      · rw [hc₁]; exact ⟨le_rfl, (ha.trans hb).le⟩
      · rw [hc₂]; exact ⟨(ha.trans hb).le, le_rfl⟩
    · refine (convexHull_min (fun z hz => ?_) (convex_Icc c d)).trans subset_union_right
      obtain ⟨u, hu', rfl⟩ := h₁ z hz
      rcases hN1 hu' (hu hu' hz h1) with rfl | rfl | rfl
      · rw [hc1]; exact ⟨hc.le, hd.le⟩
      · rw [hc₃]; exact ⟨le_rfl, (hc.trans hd).le⟩
      · rw [hc₄]; exact ⟨(hc.trans hd).le, le_rfl⟩

/-- The derived neighbourhoods of two points of the line are the unions of two disjoint segments
around them.  So the centres need not be barycentres, with which the two segments would fill at most
half of the way between the points. -/
theorem isDerivedNeighbourhood_pair_iff {R : Set ℝ} :
    IsDerivedNeighbourhood ({0, 1} : Set ℝ) R ↔
      ∃ a b c d, a < 0 ∧ 0 < b ∧ b < c ∧ c < 1 ∧ 1 < d ∧ R = Icc a b ∪ Icc c d := by
  refine ⟨fun h => ?_, fun ⟨a, b, c, d, ha, hb, hbc, hc, hd, hR⟩ =>
    hR ▸ isDerivedNeighbourhood_pair ha hb hbc hc hd⟩
  obtain ⟨r, hr, hrX, hrx⟩ := exists_retraction h
  have hcpt := isCompact h
  -- the points that go to `p` form a segment around `p`
  have key {p q : ℝ} (hp : p ∈ ({0, 1} : Set ℝ)) (hpq : p ≠ q) (hX : ({0, 1} : Set ℝ) ⊆ {p, q}) :
      ∃ a b, a < p ∧ p < b ∧ R ∩ r ⁻¹' {p} = Icc a b := by
    have hcl (x : ℝ) : IsClosed (R ∩ r ⁻¹' {x}) :=
      hr.preimage_isClosed_of_isClosed hcpt.isClosed isClosed_singleton
    have hconn : IsConnected (R ∩ r ⁻¹' {p}) := by
      refine ⟨⟨p, subset_of_mem_nhdsSet (mem_nhdsSet h) hp, hrx p hp⟩,
        isPreconnected_of_forall p fun x hx => ?_⟩
      have hR := h
      obtain ⟨K, L, c, hc, -, -, -, -, -, hR⟩ := hR
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hR ▸ hx.1)
      have hsR : convexHull ℝ (s : Set ℝ) ⊆ R := fun y hy => hR ▸ mem_iUnion₂.2 ⟨s, hs, hy⟩
      have hpre := (convex_convexHull ℝ (s : Set ℝ)).isPreconnected.image r (hr.mono hsR)
      have hconst {y : ℝ} (hy : y ∈ convexHull ℝ (s : Set ℝ)) : r y = p := by
        by_contra hne
        have hm : (p + q) / 2 ∈ r '' convexHull ℝ (s : Set ℝ) := by
          have h₁ : p ∈ r '' convexHull ℝ (s : Set ℝ) := ⟨x, hxs, hx.2⟩
          have h₂ : q ∈ r '' convexHull ℝ (s : Set ℝ) :=
            ⟨y, hy, (hX (hrX (hsR hy))).resolve_left hne⟩
          rcases hpq.lt_or_gt with h | h
          · exact hpre.Icc_subset h₁ h₂ ⟨by linarith, by linarith⟩
          · exact hpre.Icc_subset h₂ h₁ ⟨by linarith, by linarith⟩
        obtain ⟨z, hz, hzm⟩ := hm
        rcases hX (hrX (hsR hz)) with h | h
        · exact hpq (by linarith [hzm.symm.trans h])
        · exact hpq (by linarith [hzm.symm.trans (mem_singleton_iff.1 h)])
      obtain ⟨z, hzs, hz⟩ := hs.2
      obtain rfl : z = p := (hrx z hz).symm.trans (hconst hzs)
      exact ⟨_, fun y hy => ⟨hsR hy, hconst hy⟩, hzs, hxs, (convex_convexHull ℝ _).isPreconnected⟩
    have hI := eq_Icc_of_connected_compact hconn (hcpt.of_isClosed_subset (hcl p) inter_subset_left)
    have hn : R ∩ r ⁻¹' {p} ∈ 𝓝 p := by
      have h₁ : R ∈ 𝓝 p := mem_nhdsSet_iff_forall.1 (mem_nhdsSet h) p hp
      have h₂ : (R ∩ r ⁻¹' {q})ᶜ ∈ 𝓝 p :=
        (hcl q).isOpen_compl.mem_nhds fun hq => hpq ((hrx p hp).symm.trans hq.2)
      filter_upwards [h₁, h₂] with x hx hxq
      exact ⟨hx, (hX (hrX hx)).resolve_right fun h => hxq ⟨hx, h⟩⟩
    rw [hI, Icc_mem_nhds_iff] at hn
    exact ⟨_, _, hn.1, hn.2, hI⟩
  obtain ⟨a, b, ha, hb, h₀⟩ := key (p := 0) (q := 1) (.inl rfl) zero_ne_one subset_rfl
  obtain ⟨c, d, hc, hd, h₁⟩ := key (p := 1) (q := 0) (.inr rfl) one_ne_zero (pair_comm _ _).subset
  have hR : R = Icc a b ∪ Icc c d := by
    rw [← h₀, ← h₁, ← inter_union_distrib_left, ← preimage_union, singleton_union]
    exact (inter_eq_left.2 hrX).symm
  have hdisj {x : ℝ} (hx : x ∈ Icc a b) (hx' : x ∈ Icc c d) : False :=
    zero_ne_one ((h₀.ge hx).2.symm.trans (h₁.ge hx').2)
  refine ⟨a, b, c, d, ha, hb, ?_, hc, hd, hR⟩
  by_contra! hcb
  rcases le_total c 0 with h | h
  · exact hdisj (x := 0) ⟨ha.le, hb.le⟩ ⟨h, by linarith⟩
  · exact hdisj (x := c) ⟨by linarith, hcb⟩ ⟨le_rfl, by linarith⟩

/-! ### Three-space -/

/-- The origin and the vertices in one octant are affinely independent. -/
theorem affineIndependent_insert_zero (ε : Fin 3 → Bool) : AffineIndependent ℝ
    ((↑) : (insert 0 (range fun i => octVertex i (ε i)) : Set (EuclideanSpace ℝ (Fin 3))) →
      EuclideanSpace ℝ (Fin 3)) := by
  have hne (i : Fin 3) : octSign (ε i) ≠ 0 := by cases ε i <;> norm_num [octSign]
  have hli : LinearIndependent ℝ fun i => octVertex i (ε i) := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) hg
    simpa [octVertex_apply, hne i] using this
  have h := (linearIndependent_set_iff_affineIndependent_vadd_union_singleton ℝ
    (s := range fun i => octVertex i (ε i)) (by rintro _ ⟨i, rfl⟩; exact hli.ne_zero i)
    (0 : EuclideanSpace ℝ (Fin 3))).1 hli.linearIndepOn_id
  have he : ({0} : Set (EuclideanSpace ℝ (Fin 3))) ∪
      (fun v => v +ᵥ (0 : EuclideanSpace ℝ (Fin 3))) '' (range fun i => octVertex i (ε i)) =
        insert 0 (range fun i => octVertex i (ε i)) := by
    simp
  exact he ▸ h

/-- The points of a simplex of the solid octahedron. -/
theorem mem_convexHull_solid {ε : Fin 3 → Bool} {s : Set (EuclideanSpace ℝ (Fin 3))}
    (hs : s ⊆ insert 0 (range fun i => octVertex i (ε i))) {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ convexHull ℝ s ↔ ∑ i, |x i| ≤ 1 ∧ (∑ i, |x i| < 1 → 0 ∈ s) ∧
      ∀ i, (0 < x i → octVertex i true ∈ s) ∧ (x i < 0 → octVertex i false ∈ s) := by
  constructor
  · intro hx
    have key : x ∈ {y : EuclideanSpace ℝ (Fin 3) | ∑ i, octSign (ε i) * y i ≤ 1 ∧
        (0 ∉ s → ∑ i, octSign (ε i) * y i = 1) ∧
          ∀ i, 0 ≤ octSign (ε i) * y i ∧ (octVertex i (ε i) ∉ s → y i = 0)} := by
      refine convexHull_min (fun v hv => ?_) (fun y hy z hz a b ha hb hab => ?_) hx
      · rcases hs hv with rfl | ⟨j, rfl⟩
        · simp [hv]
        have h1 : ∑ i, octSign (ε i) * octVertex j (ε j) i = 1 := by
          rw [Finset.sum_eq_single j (fun i _ hi => by simp [octVertex_apply, hi]) (by simp)]
          cases hj : ε j <;> norm_num [octVertex_apply, octSign, hj]
        refine ⟨h1.le, fun _ => h1, fun i => ?_⟩
        rcases eq_or_ne i j with rfl | hij
        · exact ⟨by cases hi : ε i <;> norm_num [octVertex_apply, octSign, hi],
            fun h => absurd hv h⟩
        · simp [octVertex_apply, hij]
      · have hlin : ∑ i, octSign (ε i) * (a • y + b • z) i =
            a * ∑ i, octSign (ε i) * y i + b * ∑ i, octSign (ε i) * z i := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
            mul_left_comm _ a, mul_left_comm _ b, ← Finset.mul_sum]
        refine ⟨?_, fun h => ?_, fun i => ⟨?_, fun hi => ?_⟩⟩
        · rw [hlin, ← hab]
          exact add_le_add (mul_le_of_le_one_right ha hy.1) (mul_le_of_le_one_right hb hz.1)
        · rw [hlin, hy.2.1 h, hz.2.1 h, mul_one, mul_one, hab]
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, mul_left_comm _ a,
            mul_left_comm _ b]
          exact add_nonneg (mul_nonneg ha (hy.2.2 i).1) (mul_nonneg hb (hz.2.2 i).1)
        · simp [(hy.2.2 i).2 hi, (hz.2.2 i).2 hi]
    have habs : ∀ i, |x i| = octSign (ε i) * x i := by
      intro i
      have := (key.2.2 i).1
      revert this
      cases ε i <;> simp [octSign]
    simp only [habs]
    refine ⟨key.1, fun h => ?_, fun i => ?_⟩
    · by_contra h0
      exact h.ne (key.2.1 h0)
    · have h0 := (key.2.2 i).1
      constructor <;> intro h <;> by_contra hm <;> cases hε : ε i <;> rw [hε] at h0 <;>
        simp [octSign] at h0
      all_goals
        first
          | linarith
          | exact h.ne' ((key.2.2 i).2 (hε ▸ hm))
          | exact h.ne ((key.2.2 i).2 (hε ▸ hm))
  · rintro ⟨h₁, h₀, h⟩
    rcases h₁.eq_or_lt with h₁ | h₁
    · exact mem_convexHull_oct h₁ h
    have h0s : (0 : EuclideanSpace ℝ (Fin 3)) ∈ convexHull ℝ s := subset_convexHull ℝ s (h₀ h₁)
    rcases eq_or_ne x 0 with rfl | hx
    · exact h0s
    have hpos : 0 < ∑ i, |x i| := by
      refine (Finset.sum_nonneg fun i _ => abs_nonneg _).lt_of_ne' fun h => hx ?_
      ext i
      simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _).1 h i
        (Finset.mem_univ i)
    have hy : (∑ i, |x i|)⁻¹ • x ∈ convexHull ℝ s := by
      refine mem_convexHull_oct ?_ fun i => ⟨fun hi => (h i).1 ?_, fun hi => (h i).2 ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
        rw [abs_of_pos (inv_pos.2 hpos), inv_mul_cancel₀ hpos.ne']
      · exact (mul_pos_iff_of_pos_left (inv_pos.2 hpos)).1 hi
      · exact neg_of_mul_neg_right hi (inv_pos.2 hpos).le
    have := (convex_convexHull ℝ s) hy h0s hpos.le (sub_nonneg.2 h₁.le) (by ring)
    rwa [smul_zero, add_zero, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at this

/-- The solid octahedron: the cone with apex `0` over the surface of the octahedron. -/
noncomputable def solidOctahedron : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)) where
  faces := {s | s.Nonempty ∧ ∃ ε : Fin 3 → Bool,
    (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ insert 0 (range fun i => octVertex i (ε i))}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.imp fun _ h => (Finset.coe_subset.2 hts).trans h⟩⟩
  indep := fun ⟨_, ε, hε⟩ => (affineIndependent_insert_zero ε).mono hε
  inter_subset_convexHull := by
    rintro s t ⟨-, ε, hs⟩ ⟨-, δ, ht⟩ x ⟨hxs, hxt⟩
    rw [mem_convexHull_solid hs] at hxs
    rw [mem_convexHull_solid ht] at hxt
    exact (mem_convexHull_solid (inter_subset_left.trans hs)).2 ⟨hxs.1,
      fun h => ⟨hxs.2.1 h, hxt.2.1 h⟩, fun i => ⟨fun h => ⟨(hxs.2.2 i).1 h, (hxt.2.2 i).1 h⟩,
        fun h => ⟨(hxs.2.2 i).2 h, (hxt.2.2 i).2 h⟩⟩⟩

/-- The solid octahedron is the unit ball for the sum of the sizes of the coordinates. -/
theorem mem_space_solidOctahedron {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ solidOctahedron.space ↔ ∑ i, |x i| ≤ 1 := by
  classical
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, ⟨-, ε, hs⟩, hx⟩
    exact ((mem_convexHull_solid hs).1 hx).1
  · intro hx
    have hs : ((insert 0 (Finset.univ.image fun i => octVertex i (decide (0 ≤ x i))) :
        Finset (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) ⊆
          insert 0 (range fun i => octVertex i (decide (0 ≤ x i))) := by simp
    refine ⟨_, ⟨Finset.insert_nonempty _ _, _, hs⟩, (mem_convexHull_solid hs).2 ⟨hx,
      fun _ => by simp, fun i => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
    · exact Finset.mem_coe.2 (Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨i, Finset.mem_univ i, by simp [h.le]⟩))
    · exact Finset.mem_coe.2 (Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨i, Finset.mem_univ i, by simp [not_le.2 h]⟩))

/-- The solid octahedron has finitely many simplices. -/
theorem finite_faces_solidOctahedron : solidOctahedron.faces.Finite := by
  classical
  refine (Finset.finite_toSet (insert 0 (Finset.univ.image fun p : Fin 3 × Bool =>
    octVertex p.1 p.2)).powerset).subset ?_
  rintro s ⟨-, ε, hs⟩
  refine Finset.mem_coe.2 (Finset.mem_powerset.2 fun v hv => ?_)
  rcases hs hv with rfl | ⟨i, rfl⟩
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(i, ε i), Finset.mem_univ _, rfl⟩)

/-- The barycentre of a finite set of points. -/
noncomputable def bary (s : Finset (EuclideanSpace ℝ (Fin 3))) : EuclideanSpace ℝ (Fin 3) :=
  ∑ v ∈ s, (s.card : ℝ)⁻¹ • v

open Classical in
/-- Centres of the simplices of the solid octahedron: half way to the surface for the simplices at
the origin, and the barycentres of the others. -/
noncomputable def halfCentre (s : Finset (EuclideanSpace ℝ (Fin 3))) : EuclideanSpace ℝ (Fin 3) :=
  if 0 ∈ s then (1 / 2 : ℝ) • bary (s.erase 0) else bary s

/-- The points `halfCentre s` are centres for the solid octahedron: each lies in the interior of its
simplex. -/
theorem isCentreMap_halfCentre : IsCentreMap solidOctahedron halfCentre := by
  classical
  intro s hs
  unfold halfCentre
  split_ifs with h0
  · obtain ⟨t, h0t, rfl⟩ : ∃ t, 0 ∉ t ∧ insert 0 t = s :=
      ⟨s.erase 0, Finset.notMem_erase 0 s, Finset.insert_erase h0⟩
    rw [Finset.erase_insert h0t]
    rcases t.eq_empty_or_nonempty with rfl | hne
    · have h := DerivedSubdivisionTests.mem_simplexInterior (w := fun _ => 1) hs (by simp) (by simp)
      simpa [bary] using h
    · have hc : (0 : ℝ) < t.card := Nat.cast_pos.2 hne.card_pos
      have hw (v : EuclideanSpace ℝ (Fin 3)) (hv : v ∈ t) : v ≠ 0 := fun h => h0t (h ▸ hv)
      have h := DerivedSubdivisionTests.mem_simplexInterior
        (w := fun v => if v = 0 then 1 / 2 else 1 / 2 * (t.card : ℝ)⁻¹) hs
        (fun v _ => by split_ifs <;> positivity) (by
          rw [Finset.sum_insert h0t, Finset.sum_congr rfl fun v hv => if_neg (hw v hv),
            Finset.sum_const, nsmul_eq_mul]
          field_simp
          norm_num)
      rw [Finset.sum_insert h0t, smul_zero, zero_add,
        Finset.sum_congr rfl fun v hv => by rw [if_neg (hw v hv), mul_smul], ← Finset.smul_sum] at h
      exact h
  · exact isCentreMap_barycentre _ s hs

/-- The octahedron of half the size is a derived neighbourhood of the origin. -/
theorem isDerivedNeighbourhood_octahedron :
    IsDerivedNeighbourhood {0} {x : EuclideanSpace ℝ (Fin 3) | ∑ i, |x i| ≤ 1 / 2} := by
  classical
  have h0 : ({0} : Finset (EuclideanSpace ℝ (Fin 3))) ∈ solidOctahedron.faces :=
    ⟨Finset.singleton_nonempty 0, fun _ => true, by simp⟩
  have hins {s : Finset (EuclideanSpace ℝ (Fin 3))} (hs : s ∈ solidOctahedron.faces) :
      insert 0 s ∈ solidOctahedron.faces := by
    obtain ⟨-, ε, hε⟩ := hs
    exact ⟨Finset.insert_nonempty _ _, ε, by
      rw [Finset.coe_insert]
      exact insert_subset (mem_insert _ _) hε⟩
  have hcent {s : Finset (EuclideanSpace ℝ (Fin 3))} (h : 0 ∈ s) :
      halfCentre s = (1 / 2 : ℝ) • bary (s.erase 0) := if_pos h
  have hc0 : halfCentre {0} = 0 := by simp [hcent, bary]
  -- the origin as a subcomplex
  let L := HandleCalculus.restrictFaces solidOctahedron (· ⊆ {0}) fun s t hts hs => hts.trans hs
  have hL {s : Finset (EuclideanSpace ℝ (Fin 3))} (hs : s ∈ L.faces) : s = {0} :=
    (Finset.subset_singleton_iff.1 hs.2).resolve_left (L.nonempty_of_mem_faces hs).ne_empty
  have h0L : {0} ∈ L.faces := ⟨h0, subset_rfl⟩
  have hLK : L ≤ solidOctahedron := fun s hs => hs.1
  have hLX : L.space = {0} := by
    ext x
    rw [SimplicialComplex.mem_space_iff]
    exact ⟨fun ⟨s, hs, hx⟩ => by simpa [hL hs] using hx, fun hx => ⟨_, h0L, by simpa using hx⟩⟩
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 3) => ∑ i, |x i| := by fun_prop
  refine ⟨solidOctahedron, L, halfCentre, isCentreMap_halfCentre, finite_faces_solidOctahedron, ?_,
    hLK, hLX, fun s hs h => ⟨hs, fun v hv => (h v hv).2 (Finset.mem_singleton_self v)⟩, ?_⟩
  · rw [nhdsSet_singleton]
    filter_upwards [hcont.continuousAt.eventually_lt (continuousAt_const (y := (1 : ℝ)))
      (by simp)] with x hx using mem_space_solidOctahedron.2 hx.le
  rw [← hLX]
  have hhalf (x : EuclideanSpace ℝ (Fin 3)) : ∑ i, |((1 / 2 : ℝ) • x) i| = 1 / 2 * ∑ i, |x i| := by
    simp [abs_mul, Finset.mul_sum]
  refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun σ hσ => ?_)
  · -- the chain of a simplex at `2 x`, joined to the origin
    have hy : (2 : ℝ) • x ∈ solidOctahedron.space := by
      refine mem_space_solidOctahedron.2 ?_
      have := hhalf ((2 : ℝ) • x)
      rw [smul_smul, one_div_mul_cancel two_ne_zero, one_smul] at this
      have hx : ∑ i, |x i| ≤ 1 / 2 := hx
      linarith
    obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
    obtain ⟨C, -, hC, hch, -, hyC⟩ := exists_chain_mem_convexHull isCentreMap_halfCentre ht hyt
    have hσ : (insert {0} (C.image (insert 0))).image halfCentre ∈
        (derivedSubdivision solidOctahedron halfCentre isCentreMap_halfCentre).faces := by
      refine ⟨_, Finset.insert_nonempty _ _, ?_, ?_, Finset.coe_image⟩
      · rw [Finset.coe_insert, Finset.coe_image]
        rintro _ (rfl | ⟨u, hu, rfl⟩)
        exacts [h0, hins (hC hu)]
      · rw [Finset.coe_insert, Finset.coe_image]
        refine IsChain.insert ?_ ?_
        · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ -
          exact (hch.total hu hv).imp (Finset.insert_subset_insert 0)
            (Finset.insert_subset_insert 0)
        · rintro _ ⟨u, hu, rfl⟩ -
          exact .inl (by simp)
    set σ := (insert {0} (C.image (insert 0))).image halfCentre
    have h0σ : halfCentre {0} ∈ σ := Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
    refine mem_iUnion₂.2 ⟨σ, ⟨hσ, (convexHull_inter_space_nonempty_iff isCentreMap_halfCentre hLK
      hσ).2 ⟨_, h0L, h0σ⟩⟩, ?_⟩
    have h : (2 : ℝ) • x ∈ {y | (1 / 2 : ℝ) • y ∈
        convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 3)))} := by
      refine convexHull_min ?_ ?_ hyC
      · rintro _ ⟨u, hu, rfl⟩
        have hu' : halfCentre (insert 0 u) ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 3))) :=
          subset_convexHull ℝ _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ hu)))
        by_cases h0u : 0 ∈ u
        · rw [Finset.insert_eq_of_mem h0u] at hu'
          have := (convex_convexHull ℝ _) hu' (subset_convexHull ℝ _ h0σ)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          rwa [hc0, smul_zero, add_zero] at this
        · rw [hcent (Finset.mem_insert_self 0 u), Finset.erase_insert h0u] at hu'
          rwa [show halfCentre u = bary u from if_neg h0u]
      · exact (convex_convexHull ℝ _).smul_preimage _
    rwa [mem_ofPred_eq, smul_smul, one_div_mul_cancel two_ne_zero, one_smul] at h
  · obtain ⟨hσ, hσL⟩ := hσ
    obtain ⟨s, hs, hsσ⟩ := (convexHull_inter_space_nonempty_iff isCentreMap_halfCentre hLK hσ).1 hσL
    obtain rfl := hL hs
    refine convexHull_min (fun z hz => ?_) fun y hy z hz a b ha hb hab => ?_
    · obtain ⟨-, h₁, h₂⟩ := (mem_faces_derivedSubdivision_iff isCentreMap_halfCentre).1 hσ
      obtain ⟨u, hu, rfl⟩ := h₁ z hz
      have h0u : 0 ∈ u := by
        rcases h₂ _ h0 u hu hsσ hz with h | h
        · exact Finset.singleton_subset_iff.1 h
        · obtain ⟨v, hv⟩ := hu.1
          exact Finset.mem_singleton.1 (h hv) ▸ hv
      rw [hcent h0u, mem_ofPred_eq, hhalf]
      have : ∑ i, |bary (u.erase 0) i| ≤ 1 := by
        rcases (u.erase 0).eq_empty_or_nonempty with he | hne
        · simp [he, bary]
        · have hu' := solidOctahedron.down_closed hu (Finset.erase_subset 0 u) hne
          exact mem_space_solidOctahedron.1 (SimplicialComplex.convexHull_subset_space hu'
            (isCentreMap_barycentre _ _ hu').1)
      linarith
    · calc ∑ i, |(a • y + b • z) i| ≤ ∑ i, (a * |y i| + b * |z i|) := by
            refine Finset.sum_le_sum fun i _ => ?_
            simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * y i) (b * z i)
        _ = a * ∑ i, |y i| + b * ∑ i, |z i| := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ a * (1 / 2) + b * (1 / 2) := by gcongr <;> assumption
        _ = 1 / 2 := by rw [← add_mul, hab, one_mul]

/-- A round ball is no derived neighbourhood: those are polyhedra. -/
theorem not_isDerivedNeighbourhood_closedBall (X : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsDerivedNeighbourhood X (Metric.closedBall 0 1) := by
  rintro ⟨K, L, c, hc, hK, -, -, -, -, hR⟩
  have hfin : (⋃ s ∈ (derivedSubdivision K c hc).faces,
      (s : Set (EuclideanSpace ℝ (Fin 3)))).Finite :=
    (finite_derivedSubdivision hK hc).biUnion fun s _ => s.finite_toSet
  have hsub : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆
      ⋃ s ∈ (derivedSubdivision K c hc).faces, (s : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hR ▸ Metric.sphere_subset_closedBall hx)
    refine mem_iUnion₂.2 ⟨s, hs.1, ?_⟩
    by_contra hxs'
    have hx1 : inner ℝ x x = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 hx, one_pow]
    have hlt : convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ {y | inner ℝ x y < 1} := by
      refine convexHull_min (fun y hy => ?_) (convex_halfSpace_lt (innerₗ _ x).isLinear 1)
      have hyR : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 (hR ▸ mem_iUnion₂.2 ⟨s, hs,
        subset_convexHull ℝ _ hy⟩)
      have hxy : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hxs' (h ▸ hy))
      have := norm_sub_sq_real x y
      rw [mem_sphere_zero_iff_norm.1 hx] at this
      show inner ℝ x y < 1
      nlinarith [norm_nonneg y]
    exact (hlt hxs).ne hx1
  have hsph : IsPreconnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 1
  refine hsph.infinite_of_nontrivial ⟨EuclideanSpace.single 0 1, by simp,
    EuclideanSpace.single 1 1, by simp, fun h => ?_⟩ (hfin.subset hsub)
  simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h

end ComparisonTheorems.DerivedNeighbourhoodTests
