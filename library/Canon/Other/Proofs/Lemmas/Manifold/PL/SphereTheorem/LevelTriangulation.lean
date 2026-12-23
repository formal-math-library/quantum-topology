import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Components
import Canon.Other.Proofs.Lemmas.Manifold.PL.LevelEuler
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Exists
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.SeparatingSurface

/-!
# Triangles filling a separating surface

A separating surface is filled by boundary triangles of a triangulation of the superlevel set. They
form a closed connected surface with the crossing sum as Euler characteristic, so that sum is at
most two.
-/

open Set Topology Geometry
open Canon.TriangleSurface
open scoped Manifold

namespace Canon.SphereTheorem

variable {M X E : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]
  {p : X → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {P : E → ℝ} {S : Set E} {h : X → ℝ}

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- The values at the vertices keep away from zero. -/
theorem IsSeparatingSurface.exists_le_abs (hS : IsSeparatingSurface p K ρ P S h) :
    ∃ η : ℝ, 0 < η ∧ ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |P v| := by
  classical
  have hV : (⋃ s ∈ K.faces, (fun v ↦ |P v|) '' ↑s).Finite :=
    hS.finite.biUnion fun s _ ↦ s.finite_toSet.image _
  obtain ⟨η, hη, hle⟩ := hV.isCompact.exists_forall_le' continuousOn_id (a := (0 : ℝ)) fun a ha ↦ by
    obtain ⟨s, hs, v, hv, rfl⟩ := mem_iUnion₂.1 ha
    exact abs_pos.2 (hS.ne_zero s hs v hv)
  exact ⟨η, hη, fun s hs v hv ↦ hle _ (mem_iUnion₂.2 ⟨s, hs, v, hv, rfl⟩)⟩

/-- Boundary triangles of a complex on the nonnegative part fill a separating surface; they form a
closed connected surface whose Euler characteristic is the crossing sum. -/
theorem IsSeparatingSurface.exists_triangulation (hS : IsSeparatingSurface p K ρ P S h) :
    ∃ (L : SimplicialComplex ℝ E) (hL : L.faces.Finite) (T : Finset (Finset E)),
      L.space ⊆ K.space ∧ IsThreeManifoldComplex (topFaces hL 3) ∧
      IsSaturated (boundaryTriangles (topFaces hL 3)) T ∧
      (∀ t ∈ T, t ∈ L.faces) ∧ IsSurface T ∧ boundary T = ∅ ∧ IsConnected T ∧
      ⋃ t ∈ T, convexHull ℝ (t : Set E) = S ∧ eulerChar T = crossingSum hS.finite S := by
  classical
  have hK := hS.finite
  obtain ⟨U, hU, hSU⟩ := hS.exists_isOpen
  have hSlev : ∀ y ∈ S, y ∈ K.space ∧ vertexMap K P y = 0 := fun y hy ↦ (hSU.subset hy).2
  obtain ⟨L, hL, hLsp, -, -⟩ := exists_triangulation_superlevel hK P 0 (S := ∅) finite_empty
  obtain ⟨hman, hbd⟩ := isPLManifoldSet_superlevel (n := 3) hK (c := 0) hS.ne_zero
    fun x hx _ ↦ hS.manifold x hx
  rw [← hLsp] at hman hbd
  set B := boundaryTriangles (topFaces hL 3) with hB
  obtain ⟨hBs, hB0⟩ := isSurface_boundaryTriangles (isThreeManifoldComplex_topFaces hL hman)
    (hasVertexLinks_topFaces hL hman)
  have hBL : ∀ t ∈ B, t ∈ L.faces := fun t ht ↦ ((mem_boundaryTriangles_topFaces hL).1 ht).1
  have hold : IsClosed (plBoundary 3 K.space) := by
    rw [← biUnion_faces_plBoundary hK hS.manifold]
    exact (hK.subset fun t ht ↦ ht.1).isClosed_biUnion fun t _ ↦
      t.finite_toSet.isClosed_convexHull ℝ
  have hall : ∀ t ∈ B, (convexHull ℝ (t : Set E) ∩ S).Nonempty →
      convexHull ℝ (t : Set E) ⊆ S := by
    intro t ht ⟨x, hxt, hxS⟩ y hyt
    by_contra hy
    obtain ⟨z, hzt, ⟨hzU, hzb⟩, hzS⟩ := (convex_convexHull ℝ (t : Set E)).isPreconnected
      (U \ plBoundary 3 K.space) Sᶜ (hU.sdiff hold) hS.isCompact.isClosed.isOpen_compl
      (fun z _ ↦ (em (z ∈ S)).imp
        (fun hz ↦ ⟨(hSU.subset hz).1, disjoint_left.1 hS.subset_interior hz⟩) id)
      ⟨x, hxt, (hSU.subset hxS).1, disjoint_left.1 hS.subset_interior hxS⟩ ⟨y, hyt, hy⟩
    rcases hbd.subset (convexHull_subset_plBoundary hL hman ht hzt) with h0 | h0
    · exact hzS (hSU.superset ⟨hzU, h0⟩)
    · exact hzb h0.1
  set T := B.filter fun t : Finset E ↦ convexHull ℝ (t : Set E) ⊆ S with hT
  have hTS : IsSaturated B T := by
    refine ⟨Finset.filter_subset _ _, fun t ht v hvt hv ↦ Finset.mem_filter.2 ⟨ht, ?_⟩⟩
    obtain ⟨u, hu, hvu⟩ := mem_vertices.1 hv
    exact hall t ht ⟨v, subset_convexHull ℝ _ hvt,
      (Finset.mem_filter.1 hu).2 (subset_convexHull ℝ _ hvu)⟩
  have hTs := hTS.isSurface hBs
  have hT0 : boundary T = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦ by
    have := (hTS.mem_boundary_iff.1 he).1
    rw [hB0] at this
    exact Finset.notMem_empty _ this
  have hunion : ⋃ t ∈ T, convexHull ℝ (t : Set E) = S := by
    refine subset_antisymm (iUnion₂_subset fun t ht ↦ (Finset.mem_filter.1 ht).2) fun y hy ↦ ?_
    obtain ⟨hyK, hy0⟩ := hSlev y hy
    have hyb : y ∈ plBoundary 3 L.space := hbd.superset (.inl ⟨hyK, hy0⟩)
    obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace L hyb.1
    obtain ⟨u, hu, hsu⟩ := exists_boundaryTriangle_superset hL hman hs hys hyb
    have hyu := convexHull_mono (Finset.coe_subset.2 hsu) (openFace_subset_convexHull s hys)
    exact mem_iUnion₂.2 ⟨u, Finset.mem_filter.2 ⟨hu, hall u hu ⟨y, hyu, hy⟩⟩, hyu⟩
  have hTne : T.Nonempty := by
    obtain ⟨y, hy⟩ := hS.isConnected.nonempty
    obtain ⟨t, ht, -⟩ := mem_iUnion₂.1 (hunion.superset hy)
    exact ⟨t, ht⟩
  have hconn : IsConnected T := by
    obtain ⟨t₀, ht₀⟩ := hTne
    set D := component T t₀
    have hD := hTs.isSaturated_component t₀
    suffices D = T from this ▸ isConnected_component ht₀
    refine hD.1.antisymm fun u hu ↦ ?_
    by_contra huD
    have hcl : ∀ R : Finset (Finset E), IsClosed (⋃ t ∈ R, convexHull ℝ (t : Set E)) := fun R ↦
      R.finite_toSet.isClosed_biUnion fun t _ ↦ t.finite_toSet.isClosed_convexHull ℝ
    have hne : ∀ t ∈ T, (convexHull ℝ (t : Set E)).Nonempty := fun t ht ↦
      convexHull_nonempty_iff.2
        (Finset.coe_nonempty.2 (L.nonempty_of_mem_faces (hBL t (hTS.1 ht))))
    obtain ⟨a, ha⟩ := hne t₀ ht₀
    obtain ⟨b, hb⟩ := hne u hu
    obtain ⟨z, -, hz₁, hz₂⟩ := isPreconnected_closed_iff.1 hS.isConnected.isPreconnected
      _ _ (hcl D) (hcl (T \ D)) (fun z hz ↦ by
        obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 (hunion.superset hz)
        rcases em (t ∈ D) with htD | htD
        exacts [.inl (mem_iUnion₂.2 ⟨t, htD, hzt⟩),
          .inr (mem_iUnion₂.2 ⟨t, Finset.mem_sdiff.2 ⟨ht, htD⟩, hzt⟩)])
      ⟨a, hunion.subset (mem_iUnion₂.2 ⟨t₀, ht₀, ha⟩),
        mem_iUnion₂.2 ⟨t₀, mem_component.2 ⟨ht₀, .refl⟩, ha⟩⟩
      ⟨b, hunion.subset (mem_iUnion₂.2 ⟨u, hu, hb⟩),
        mem_iUnion₂.2 ⟨u, Finset.mem_sdiff.2 ⟨hu, huD⟩, hb⟩⟩
    obtain ⟨s, hsD, hzs⟩ := mem_iUnion₂.1 hz₁
    obtain ⟨t, htD, hzt⟩ := mem_iUnion₂.1 hz₂
    obtain ⟨ht, htnD⟩ := Finset.mem_sdiff.1 htD
    obtain ⟨v, hvs, hvt⟩ := convexHull_nonempty_iff.1
      ⟨z, L.inter_subset_convexHull (hBL s (hTS.1 (hD.1 hsD))) (hBL t (hTS.1 ht)) ⟨hzs, hzt⟩⟩
    exact htnD (hD.2 t ht v hvt (mem_vertices.2 ⟨s, hsD, hvs⟩))
  obtain ⟨η, hη, hPη⟩ := hS.exists_le_abs
  have hχ : HasPLEulerChar S (crossingSum hK S) := by
    convert (hasPLEulerChar_level hK hPη hSlev hS.isCompact ⟨U, hU, hSU⟩
      (t := 0) (by rwa [abs_zero])).1 using 1
    ext y
    refine ⟨fun hy ↦ ⟨⟨(hSlev y hy).1, by rwa [(hSlev y hy).2, abs_zero], ?_⟩, (hSlev y hy).2⟩,
      fun ⟨⟨_, _, hy⟩, hy0⟩ ↦ by rwa [← hy0, levelFlow_self] at hy⟩
    rwa [← (hSlev y hy).2, levelFlow_self]
  let LT : SimplicialComplex ℝ E :=
    { faces := ↑(simplices T)
      isRelLowerSet_faces := fun s hs ↦ ⟨(mem_simplices.1 hs).1, fun u hu hne ↦ by
        obtain ⟨-, t, ht, hst⟩ := mem_simplices.1 hs
        exact mem_simplices.2 ⟨hne, t, ht, Finset.Subset.trans hu hst⟩⟩
      indep := fun hs ↦ by
        obtain ⟨hne, t, ht, hst⟩ := mem_simplices.1 hs
        exact L.indep (L.down_closed (hBL t (hTS.1 ht)) hst hne)
      inter_subset_convexHull := fun hs hs' ↦ by
        obtain ⟨hne, t, ht, hst⟩ := mem_simplices.1 hs
        obtain ⟨hne', t', ht', hst'⟩ := mem_simplices.1 hs'
        exact L.inter_subset_convexHull (L.down_closed (hBL t (hTS.1 ht)) hst hne)
          (L.down_closed (hBL t' (hTS.1 ht')) hst' hne') }
  have hLTf : LT.faces.Finite := (simplices T).finite_toSet
  have hLTs : LT.space = S := by
    refine subset_antisymm (fun y hy ↦ ?_) fun y hy ↦ ?_
    · obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
      obtain ⟨-, t, ht, hst⟩ := mem_simplices.1 hs
      exact hunion.subset
        (mem_iUnion₂.2 ⟨t, ht, convexHull_mono (Finset.coe_subset.2 hst) hys⟩)
    · obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 (hunion.superset hy)
      exact SimplicialComplex.mem_space_iff.2 ⟨t,
        mem_simplices.2 ⟨L.nonempty_of_mem_faces (hBL t (hTS.1 ht)), t, ht, subset_rfl⟩, hyt⟩
  refine ⟨L, hL, T, fun y hy ↦ (hLsp.subset hy).1, isThreeManifoldComplex_topFaces hL hman, hTS,
    fun t ht ↦ hBL t (hTS.1 ht), hTs, hT0, hconn, hunion, ?_⟩
  have hLT := hasPLEulerChar_space hLTf
  rw [hLTs] at hLT
  rw [← hLT.unique hχ, ← neg_neg (eulerChar T),
    ← alternatingCount_simplices_triangles hTs.card_eq, alternatingCount, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr (Finset.ext fun s ↦ by simp [LT]) fun s hs ↦ ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.2 (LT.nonempty_of_mem_faces
    (hLTf.mem_toFinset.1 hs)).card_pos
  rw [hk, pow_succ, Nat.add_sub_cancel]
  ring

/-- The crossing sum of a separating surface is at most two. -/
theorem IsSeparatingSurface.crossingSum_le_two (hS : IsSeparatingSurface p K ρ P S h) :
    crossingSum hS.finite S ≤ 2 := by
  classical
  obtain ⟨L, hL, T, -, -, -, -, hTs, hT0, hconn, -, hχ⟩ := hS.exists_triangulation
  rw [← hχ]
  simpa [hT0] using eulerChar_le hTs.card_eq hTs.degree_le hconn

end Canon.SphereTheorem
