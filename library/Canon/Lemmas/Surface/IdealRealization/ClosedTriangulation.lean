/-
The closed surface of a glued space of ideal triangles, triangulated by the closed triangles.
-/
import Canon.Lemmas.Surface.IdealRealization.ClosedModel
import Canon.Lemmas.Surface.IdealRealization.ClosedTriangles

/-!
# The closed surface of a glued space of ideal triangles with its triangulation

## Main statements

* `Surface.IdealRealization.exists_closedTriangulation`: the closed surface of a connected glued
  space of ideal triangles without boundary, of the same genus, with its triangulation by the
  closed triangles and the smooth ideal triangulation of the complement of the vertices (the type
  and the smooth triangulation are those of `Canon.Lemmas.Surface.IdealRealization.ClosedModel`).
-/

open Filter Topology Set Function TopologicalSpace
open scoped Manifold ContDiff

universe u v

noncomputable section

namespace Surface.IdealRealization

/-! ### The closed surface with its closed triangles -/

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)]

/-- **The closed surface of a glued space of ideal triangles, with its closed triangles.**  Let
finitely many ideal triangles be glued along all their sides to a connected space, a surface of
genus `g` with punctures.  Then there are a closed oriented smooth surface `K` of genus `g`, a
triangulation `T` of `K` by the closed triangles with the same side labelling, whose vertices
`V` are as many as the triangles have vertices after the gluing, and a smooth ideal
triangulation `lam` of the complement of `V`, compatible with the orientation, whose faces are
the faces of `T` without their corners. -/
theorem exists_closedTriangulation (hsurj : ∀ e, ∃ f k, side f k = e)
    (hb : ∀ f k, ¬ IsBoundarySide side f k) [ConnectedSpace (IdealRealization side)] {g p : ℕ}
    (hg : IsOfType (IdealRealization side) g 0 p) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : ChartedSpace (EuclideanHalfSpace 2) K)
      (_ : IsManifold (𝓡∂ 2) ∞ K) (o : Manifold.Orientation (𝓡∂ 2) K) (V : Set K)
      (T : PuncturedIdealTriangulation K V F E) (U : Opens K) (lam : IdealTriangulation U F E),
      CompactSpace K ∧ T2Space K ∧ (𝓡∂ 2).boundary K = ∅ ∧ IsOfType K g 0 0 ∧
        V.ncard = Nat.card (Quot (CornerGlued side)) ∧ T.side = side ∧
        (U : Set K) = Vᶜ ∧ lam.side = T.side ∧
        (∀ (f : F) (x : idealTriangle), (lam.faceMap f x : K) = T.faceMap f (toSimplex x)) ∧
        lam.IsSmooth (𝓡∂ 2) (o.restrictOpens U) := by
  obtain ⟨K, _, _, _, oK, j, hK, hT, hbd, hj, hinj, hjo, hfin, hcard⟩ :=
    exists_compactification hb
  have hjemb : IsOpenEmbedding j :=
    .of_continuous_injective_isOpenMap hj.contMDiff.continuous hinj hj.isOpenMap
  have hr : range j = ((range j)ᶜ)ᶜ := (compl_compl _).symm
  have hVcard : ((range j)ᶜ).ncard = Nat.card (Quot (CornerGlued side)) := by
    rw [hcard, ncard_range_label_cornerPerm]
  -- no point of `K` is isolated, so the glued space is dense in `K`
  have hd : Dense (range j) := by
    intro x
    by_contra hx
    have hxo : {x} ∈ 𝓝 x := by
      have h1 : (closure (range j))ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx
      have h2 : (((range j)ᶜ \ {x})ᶜ : Set K) ∈ 𝓝 x :=
        (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
      refine mem_of_superset (inter_mem h1 h2) ?_
      rintro y ⟨hy1, hy2⟩
      by_contra hyx
      exact hy2 ⟨fun hy => hy1 (subset_closure hy), hyx⟩
    have hopen : IsOpen ({x} : Set K) := isOpen_singleton_iff_nhds_eq_pure x |>.2
      (le_antisymm (le_pure_iff.2 hxo) (pure_le_nhds x))
    have hclopen : IsClopen ({x} : Set K) := ⟨isClosed_singleton, hopen⟩
    have hsub : connectedComponent x ⊆ {x} := hclopen.connectedComponent_subset rfl
    obtain ⟨γ, hγ⟩ := exists_isOfType_connectedComponent_of_boundary_eq_empty oK hbd x
    exact (infinite_coe_iff.1 hγ.infinite) ((finite_singleton x).subset hsub)
  -- the closed triangles, the type of `K`, and the triangulation of the complement of the vertices
  obtain ⟨T, hTside, hTface⟩ := exists_puncturedIdealTriangulation_of_isOpenEmbedding hs.out hsurj
    hfin hjemb hr hd hVcard.ge
  obtain ⟨lam, hlside, hlface, hlsm⟩ := exists_idealTriangulation_opens_isSmooth hsurj oK hj hinj
    hjo ⟨range j, hjemb.isOpen_range⟩ rfl
  exact ⟨K, inferInstance, inferInstance, inferInstance, oK, (range j)ᶜ, T,
    ⟨range j, hjemb.isOpen_range⟩, lam, hK, hT, hbd,
    isOfType_of_isOpenEmbedding_compl oK hbd hfin hjemb hr hg, hVcard, hTside, hr,
    hlside.trans hTside.symm, fun f x => (hlface f x).trans (hTface f x).symm, hlsm⟩

end Surface.IdealRealization
