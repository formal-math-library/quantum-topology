import Canon.Other.Proofs.Lemmas.Manifold.PL.SubdividedCircuit

/-!
# Discs in the boundary bounded by circles of edges

When every mod 2 edge cocycle of every subdivision is a coboundary, a circle of edges on the
boundary which is the boundary of a sum of boundary triangles bounds a disc of triangles in a
subdivision which contains every face on its vertices.
-/

open Set Topology
open Canon.TriangleSurface

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E}

/-- A circle of boundary edges which bounds a sum of boundary triangles is, after a subdivision,
the rim of a disc of boundary triangles that contains every face on its vertices. -/
theorem exists_full_boundary_disc (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    (hcob : ∀ K' : Geometry.SimplicialComplex ℝ E, K'.faces.Finite → IsSubdivision K' K →
      ∀ c, IsEdgeCocycle K' c → ∃ φ : E → ZMod 2,
        ∀ s ∈ K'.faces, ∀ a ∈ s, ∀ b ∈ s, c a b = φ a + φ b)
    {Z : Finset (Finset E)} (hZ : IsCircuit Z)
    (hZe : ∀ e ∈ Z, e ∈ edges (boundaryTriangles (topFaces hK 3))) {R : Finset E → ZMod 2}
    (hR : ∀ f ∈ edges (boundaryTriangles (topFaces hK 3)),
      coboundary (boundaryTriangles (topFaces hK 3)) R f = if f ∈ Z then 1 else 0) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, K'.faces.Finite ∧ K'.space = K.space ∧
      ∃ D : Finset (Finset E), IsDisc D ∧ (∀ t ∈ D, t ∈ K'.faces) ∧
        (∀ s ∈ K'.faces, s ⊆ vertices D → ∃ t ∈ D, s ⊆ t) ∧
        (∀ t ∈ D, convexHull ℝ (t : Set E) ⊆ plBoundary 3 K'.space) ∧
        ⋃ e ∈ boundary D, convexHull ℝ (e : Set E) = ⋃ g ∈ Z, convexHull ℝ (g : Set E) := by
  classical
  set C := boundaryTriangles (topFaces hK 3) with hC
  obtain ⟨hCs, hC0, -⟩ := boundaryTriangles_topFaces_spec hK hX
    (hcob K hK ⟨rfl, fun s hs ↦ ⟨s, hs, subset_convexHull ℝ _⟩⟩)
  have hCK : ∀ {t}, t ∈ C → t ∈ K.faces ∧ t.card = 3 := fun ht ↦
    ((mem_boundaryTriangles_topFaces hK).1 ht).imp id fun h ↦ h.1
  have hZK : ∀ e ∈ Z, e ∈ K.faces := fun e he ↦ by
    obtain ⟨hc, t, ht, het⟩ := mem_edges.1 (hZe e he)
    exact K.down_closed (hCK ht).1 het (Finset.card_pos.1 (by omega))
  set A := C.filter (R · = 1) with hA
  set U := ⋃ t ∈ A, convexHull ℝ (t : Set E) with hU
  obtain ⟨K', hK', hsub, -, hfull⟩ :=
    exists_subdivision hK ∅ (S := (C : Set (Finset E))) C.finite_toSet
  have hX' : IsPLManifoldSet 3 K'.space := hsub.space_eq ▸ hX
  set C' := boundaryTriangles (topFaces hK' 3) with hC'
  obtain ⟨hC's, hC'0, hac⟩ := boundaryTriangles_topFaces_spec hK' hX' (hcob K' hK' hsub)
  have hC'K : ∀ {t}, t ∈ C' → t ∈ K'.faces ∧ t.card = 3 := fun ht ↦
    ((mem_boundaryTriangles_topFaces hK').1 ht).imp id fun h ↦ h.1
  -- the sum in the subdivision
  let R' : Finset E → ZMod 2 := fun u ↦ if convexHull ℝ (u : Set E) ⊆ U then 1 else 0
  have h01 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have hR' : ∀ u ∈ C', ∀ t ∈ C, openFace u ⊆ openFace t → R' u = R t := by
    intro u hu t ht hut
    by_cases h : R t = 1
    · rw [h]
      exact if_pos ((convexHull_subset_of_openFace_subset hut).trans
        (subset_biUnion_of_mem (u := fun t : Finset E ↦ convexHull ℝ (t : Set E))
          (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨ht, h⟩))))
    · rw [not_ne_iff.1 fun h0 ↦ h (h01 _ h0)]
      refine if_neg fun hsubU ↦ h ?_
      obtain ⟨y, hy⟩ := openFace_nonempty (K'.nonempty_of_mem_faces (hC'K hu).1)
      obtain ⟨t', ht', hyt'⟩ := mem_iUnion₂.1 (hsubU (openFace_subset_convexHull u hy))
      obtain ⟨ht'C, ht'1⟩ := Finset.mem_filter.1 ht'
      rwa [Finset.eq_of_subset_of_card_le (face_subset_of_mem (hCK ht).1 (hCK ht'C).1 (hut hy) hyt')
        (by rw [(hCK ht).2, (hCK ht'C).2])]
  -- its boundary
  set Z' := hK'.toFinset.filter fun e ↦ e.card = 2 ∧ ∃ g ∈ Z, openFace e ⊆ openFace g with hZ'def
  have hmemZ' : ∀ e, e ∈ Z' ↔
      e ∈ K'.faces ∧ e.card = 2 ∧ ∃ g ∈ Z, openFace e ⊆ openFace g := fun e ↦ by
    simp [hZ'def]
  obtain ⟨hZ', hZ'U⟩ := hsub.isCircuit hK' hZ hZK hmemZ'
  have hcob' : ∀ f ∈ edges C', coboundary C' R' f = if f ∈ Z' then 1 else 0 := by
    intro f hf
    obtain ⟨hf2, u, hu, hfu⟩ := mem_edges.1 hf
    have hfK : f ∈ K'.faces := K'.down_closed (hC'K hu).1 hfu (Finset.card_pos.1 (by omega))
    obtain ⟨y, hy⟩ := openFace_nonempty (K'.nonempty_of_mem_faces hfK)
    obtain ⟨τ, hτ, hfτ⟩ := hsub.exists_openFace_subset hfK
    have hyb : y ∈ plBoundary 3 K.space := hsub.space_eq ▸ convexHull_subset_plBoundary hK' hX' hu
      (convexHull_mono (Finset.coe_subset.2 hfu) (openFace_subset_convexHull f hy))
    obtain ⟨t, ht, hτt⟩ := exists_boundaryTriangle_superset hK hX hτ (hfτ hy) hyb
    have hge : 2 ≤ τ.card := hf2 ▸ card_le_of_openFace_subset (K'.indep hfK) hfτ
    have hle : τ.card ≤ 3 := (hCK ht).2 ▸ Finset.card_le_card hτt
    have hiff : f ∈ Z' ↔ τ ∈ Z := by
      rw [hmemZ']
      refine ⟨fun ⟨_, _, g, hg, hfg⟩ ↦ ?_, fun h ↦ ⟨hfK, hf2, τ, h, hfτ⟩⟩
      rwa [face_eq_of_mem_openFace hτ (hZK g hg) (hfτ hy) (hfg hy)]
    obtain hτ3 | hτ2 : τ.card = 3 ∨ τ.card = 2 := by omega
    · obtain rfl := Finset.eq_of_subset_of_card_le hτt (by rw [hτ3, (hCK ht).2])
      have hval : ∀ w ∈ C'.filter (f ⊆ ·), R' w = R τ := fun w hw ↦ by
        obtain ⟨hw, hfw⟩ := Finset.mem_filter.1 hw
        obtain ⟨t', ht', hwt'⟩ := hsub.exists_boundaryTriangle hK' hK hX hw
        have hτt' : τ ⊆ t' := face_subset_of_mem hτ (hCK ht').1 (hfτ hy)
          (convexHull_subset_of_openFace_subset hwt'
            (convexHull_mono (Finset.coe_subset.2 hfw) (openFace_subset_convexHull f hy)))
        obtain rfl := Finset.eq_of_subset_of_card_le hτt' (by rw [hτ3, (hCK ht').2])
        exact hR' w hw _ ht hwt'
      rw [coboundary, Finset.sum_congr rfl hval, Finset.sum_const,
        show (C'.filter (f ⊆ ·)).card = 2 from degree_eq_two_of_closed hC's hC'0 hf, two_nsmul,
        CharTwo.add_self_eq_zero, if_neg fun h ↦ ?_]
      have := hZ.card_eq τ (hiff.1 h)
      omega
    · have hτe : τ ∈ edges C := mem_edges.2 ⟨hτ2, t, ht, hτt⟩
      obtain ⟨t₁, t₂, hne, hpair⟩ := Finset.card_eq_two.1
        (show (C.filter (τ ⊆ ·)).card = 2 from degree_eq_two_of_closed hCs hC0 hτe)
      have hfine : ∀ t' ∈ C.filter (τ ⊆ ·), ∃ w ∈ C', f ⊆ w ∧ openFace w ⊆ openFace t' :=
        fun t' ht' ↦ hsub.exists_boundaryTriangle_refining hK' hK hX hfK hy
          (Finset.mem_filter.1 ht').1 (convexHull_mono
            (Finset.coe_subset.2 (Finset.mem_filter.1 ht').2)
            (openFace_subset_convexHull τ (hfτ hy)))
      have ht₁ : t₁ ∈ C.filter (τ ⊆ ·) := hpair ▸ Finset.mem_insert_self t₁ {t₂}
      have ht₂ : t₂ ∈ C.filter (τ ⊆ ·) :=
        hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t₂)
      obtain ⟨w₁, hw₁, hfw₁, hw₁t⟩ := hfine t₁ ht₁
      obtain ⟨w₂, hw₂, hfw₂, hw₂t⟩ := hfine t₂ ht₂
      rw [Finset.mem_filter] at ht₁ ht₂
      have hwne : w₁ ≠ w₂ := fun h ↦ by
        obtain ⟨z, hz⟩ := openFace_nonempty (K'.nonempty_of_mem_faces (hC'K hw₁).1)
        exact hne (face_eq_of_mem_openFace (hCK ht₁.1).1 (hCK ht₂.1).1 (hw₁t hz) (hw₂t (h ▸ hz)))
      have hpair' : C'.filter (f ⊆ ·) = {w₁, w₂} :=
        (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hw₁, hw₂, hfw₁, hfw₂])
          (by rw [← degree, degree_eq_two_of_closed hC's hC'0 hf, Finset.card_pair hwne])).symm
      have h := hR τ hτe
      rw [coboundary, hpair, Finset.sum_pair hne] at h
      rw [coboundary, hpair', Finset.sum_pair hwne, hR' w₁ hw₁ t₁ ht₁.1 hw₁t,
        hR' w₂ hw₂ t₂ ht₂.1 hw₂t, h]
      exact if_congr hiff.symm rfl rfl
  -- a side of the circle
  obtain ⟨e, he⟩ := hZ'.nonempty
  obtain ⟨heK, he2, g, hg, heg⟩ := (hmemZ' e).1 he
  have hee : e ∈ edges C' := mem_edges_boundaryTriangles hK' hX' heK he2 <| by
    obtain ⟨-, t, ht, hgt⟩ := mem_edges.1 (hZe g hg)
    rw [hsub.space_eq]
    exact (convexHull_subset_of_openFace_subset heg).trans
      ((convexHull_mono (Finset.coe_subset.2 hgt)).trans (convexHull_subset_plBoundary hK hX ht))
  obtain ⟨s, hs, hs1⟩ : ∃ s ∈ C'.filter (e ⊆ ·), R' s ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [← coboundary, hcob' e hee, if_pos he]; exact one_ne_zero)
  obtain ⟨D, hDA, hsat, hD, hDbd⟩ := exists_disc_side hC's hC'0 hac hZ' hcob'
    (Finset.mem_filter.1 hs).1 (h01 _ hs1) he (Finset.mem_filter.1 hs).2
  have hDC : ∀ {t}, t ∈ D → t ∈ C' := fun ht ↦ (Finset.mem_filter.1 (hDA ht)).1
  refine ⟨K', hK', hsub.space_eq, D, hD, fun t ht ↦ (hC'K (hDC ht)).1, fun s hs hsV ↦ ?_,
    fun t ht ↦ convexHull_subset_plBoundary hK' hX' (hDC ht), by rw [hDbd, hZ'U]⟩
  have hsU : (s : Set E) ⊆ U := fun v hv ↦ by
    obtain ⟨w, hw, hvw⟩ := mem_vertices.1 (hsV (Finset.mem_coe.1 hv))
    refine (by_contra fun hn ↦ ?_ : convexHull ℝ (w : Set E) ⊆ U) (subset_convexHull ℝ _ hvw)
    have := (Finset.mem_filter.1 (hDA hw)).2
    simp [R', hn] at this
  obtain ⟨y, hy⟩ := openFace_nonempty (K'.nonempty_of_mem_faces hs)
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 ((hfull A (Finset.coe_subset.2 (Finset.filter_subset _ _)) s
    hs (.inl hsU)) (openFace_subset_convexHull s hy))
  obtain ⟨htC, ht1⟩ := Finset.mem_filter.1 ht
  obtain ⟨w, hw, hsw, hwt⟩ := hsub.exists_boundaryTriangle_refining hK' hK hX hs hy htC hyt
  obtain ⟨v, hv⟩ := K'.nonempty_of_mem_faces hs
  exact ⟨w, hsat.2 w (Finset.mem_filter.2 ⟨hw, (hR' w hw t htC hwt).trans ht1⟩) v (hsw hv) (hsV hv),
    hsw⟩

end Canon
