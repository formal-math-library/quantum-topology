/-
Ideal triangulations with torus cusps and torus boundary components.
-/
import Canon.Lemmas.ComparisonTheorems.OneCusped.Boundary
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.TorusHomeomorph

/-!
# Torus cusps and torus boundary components

The surface at a cusp of an oriented ideal triangulation is a closed orientable surface, and the
numbers of its vertices and triangles give its genus.  So the cusps have Euler characteristic zero
exactly when the components of the boundary are tori.

## Main results

* `TuraevViro.GluedTetrahedra.exists_isOfType_cuspTorus`: the genus of the surface at a cusp.
* `TuraevViro.GluedTetrahedra.bijOn_cuspTorus`: the cusps are the components of the boundary.
* `TuraevViro.GluedTetrahedra.isTorusCusped_iff_cuspTorus`,
  `TuraevViro.GluedTetrahedra.isTorusCusped_iff_boundary`: torus cusps and torus boundary.
-/

open Set Published2 SpineCalculus SpineCalculus.CuspPattern SpineCalculus.Peripheral

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The surface at a cusp of an oriented ideal triangulation is a closed orientable surface, whose
genus `g` satisfies `V - F / 2 = 2 - 2 g` for the numbers of vertices and triangles of the cusp. -/
theorem exists_isOfType_cuspTorus (hT : T.IsOrientedIdeal) (h : T.Cusp) :
    ∃ g : ℕ, Surface.IsOfType (T.cuspTorus h) g 0 0 ∧
      4 * g + 2 * Nat.card {v : T.CuspVertex // CuspVertex.cusp T v = h} =
        Nat.card {x : T.Tet × Fin 4 // T.cuspAt x.1 x.2 = h} + 4 := by
  classical
  have : ConnectedSpace (Surface.IdealRealization (cuspTriangulation T h)) :=
    connectedSpace_idealRealization hT
  have : Fact (Surface.SideLeTwo (cuspTriangulation T h)) := ⟨sideLeTwo⟩
  obtain ⟨⟨t, a⟩, hrep⟩ := Quot.exists_rep h
  have : Nonempty (Triangle T h) := ⟨⟨(t, a), hrep⟩⟩
  obtain ⟨g, htype, hcount⟩ := Surface.IdealRealization.exists_isOfType
    (side := cuspTriangulation T h) sideLeTwo exists_side_eq_edge exists_ne_side_eq
  obtain ⟨K, _, _, _, -, V, P, -, -, -, -, -, hK, -, hPside, -⟩ :=
    Surface.IdealRealization.exists_closedTriangulation (side := cuspTriangulation T h)
      exists_side_eq_edge not_isBoundarySide htype
  obtain ⟨e⟩ := nonempty_closedRealization_homeomorph hT h
  refine ⟨g, hK.of_homeomorph ((hPside ▸ P.toHomeomorph).symm.trans e), ?_⟩
  have hE := two_mul_card_edge (T := T) (h := h)
  rw [card_quot_cornerGlued hT, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hcount
  simp only [CuspPattern.Edge, Triangle] at hE hcount
  omega

/-- **Torus cusps.**  An oriented ideal triangulation has torus cusps, by their numbers of vertices
and triangles, exactly when the surfaces at the cusps are tori. -/
theorem isTorusCusped_iff_cuspTorus :
    T.IsTorusCusped ↔
      T.IsOrientedIdeal ∧ ∀ h : T.Cusp, Nonempty (T.cuspTorus h ≃ₜ Circle × Circle) := by
  classical
  refine ⟨fun hT => ⟨hT.1, nonempty_homeomorph_cuspTorus hT⟩, fun ⟨hT, hc⟩ => ⟨hT, fun h => ?_⟩⟩
  obtain ⟨g, hg, hcount⟩ := exists_isOfType_cuspTorus hT h
  obtain ⟨e⟩ := hc h
  obtain rfl := hg.genus_unique (Surface.isOfType_torus.of_homeomorph e.symm)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype] at hcount
  have : ∀ a b : ℕ, 4 * 1 + 2 * a = b + 4 → 2 * a = b := by omega
  convert this _ _ hcount using 3

/-- The surface at a cusp is a component of the boundary. -/
theorem connectedComponentIn_boundary_eq_cuspTorus (hT : T.IsOrientedIdeal) {h : T.Cusp} {x : M}
    (hx : x ∈ T.cuspTorus h) :
    connectedComponentIn (TopManifold.boundary 3 M) x = T.cuspTorus h := by
  have hb := ComparisonTheorems.OneCusped.iUnion_cuspTorus hT
  have hsub : T.cuspTorus h ⊆ TopManifold.boundary 3 M := hb ▸ subset_iUnion T.cuspTorus h
  refine subset_antisymm ?_ ((isPathConnected_cuspTorus hT.1 h).isConnected.isPreconnected
    |>.subset_connectedComponentIn hx hsub)
  let B : Set M := ⋃ k : {k // k ≠ h}, T.cuspTorus k.1
  have hB : IsClosed B :=
    isClosed_iUnion_of_finite fun k : {k // k ≠ h} => isClosed_cuspTorus hT.1 k.1
  have hd : Disjoint (T.cuspTorus h) B :=
    disjoint_iUnion_right.2 fun k => pairwise_disjoint_cuspTorus hT.1 k.2.symm
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ B
    (isClosed_cuspTorus hT.1 h) hB (fun y hy => ?_)
      (by rw [hd.inter_eq, inter_empty])).resolve_right fun hs =>
        hd.notMem_of_mem_left hx (hs (mem_connectedComponentIn (hsub hx)))
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hb.symm.subset (connectedComponentIn_subset _ _ hy))
  rcases eq_or_ne k h with rfl | hk'
  exacts [.inl hk, .inr (mem_iUnion.2 ⟨⟨k, hk'⟩, hk⟩)]

/-- **The cusps are the components of the boundary.**  For an oriented ideal triangulation of `M`
every component of the boundary of `M` is the surface at exactly one cusp. -/
theorem bijOn_cuspTorus (hT : T.IsOrientedIdeal) : BijOn T.cuspTorus univ
    (connectedComponentIn (TopManifold.boundary 3 M) '' TopManifold.boundary 3 M) := by
  refine ⟨fun h _ => ?_, fun h _ k _ e => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (isPathConnected_cuspTorus hT.1 h).nonempty
    exact ⟨x, (ComparisonTheorems.OneCusped.iUnion_cuspTorus hT).subset (mem_iUnion.2 ⟨h, hx⟩),
      connectedComponentIn_boundary_eq_cuspTorus hT hx⟩
  · by_contra hne
    obtain ⟨x, hx⟩ := (isPathConnected_cuspTorus hT.1 h).nonempty
    exact (pairwise_disjoint_cuspTorus hT.1 hne).notMem_of_mem_left hx (e.subset hx)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h, hh⟩ := mem_iUnion.1 ((ComparisonTheorems.OneCusped.iUnion_cuspTorus hT).superset hx)
    exact ⟨h, mem_univ h, (connectedComponentIn_boundary_eq_cuspTorus hT hh).symm⟩

/-- **Torus boundary.**  A space `M` with an oriented ideal triangulation is a 3-manifold, and the
triangulation has torus cusps exactly when all components of the boundary of `M` are tori. -/
theorem isTorusCusped_iff_boundary :
    T.IsTorusCusped ↔ T.IsOrientedIdeal ∧ ∀ x ∈ TopManifold.boundary 3 M,
      Nonempty (connectedComponentIn (TopManifold.boundary 3 M) x ≃ₜ Circle × Circle) := by
  rw [isTorusCusped_iff_cuspTorus]
  refine and_congr_right fun hT => ⟨fun hc x hx => ?_, fun hc h => ?_⟩
  · obtain ⟨h, hh⟩ := mem_iUnion.1 ((ComparisonTheorems.OneCusped.iUnion_cuspTorus hT).superset hx)
    rw [connectedComponentIn_boundary_eq_cuspTorus hT hh]
    exact hc h
  · obtain ⟨x, hx⟩ := (isPathConnected_cuspTorus hT.1 h).nonempty
    rw [← connectedComponentIn_boundary_eq_cuspTorus hT hx]
    exact hc x ((ComparisonTheorems.OneCusped.iUnion_cuspTorus hT).subset (mem_iUnion.2 ⟨h, hx⟩))

end TuraevViro.GluedTetrahedra
