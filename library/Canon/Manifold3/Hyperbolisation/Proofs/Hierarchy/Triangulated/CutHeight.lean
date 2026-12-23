/-
The height of a cut without thickness.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.CommonTriangulation
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.Graphs

/-!
# The height of a polyhedral cut

Let `H` be a polyhedral half band in a polyhedron `A` and let its intersection with the closure of
the rest be the disjoint union of the surface and the far end. Then a piecewise-affine height is one
on the surface and zero on the far end, and the graph that cuts `A` along the surface is a
polyhedron.

## Main results

* `Canon.CommonTriangulation.isCompactPolyhedron_inter`, `...isCompactPolyhedron_closure_diff`.
* `Manifold3.Hyperbolisation.exists_cutHeight`.
-/

open Set Geometry Geometry.SimplicialComplex Manifold3

namespace Canon.CommonTriangulation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {H : Set E}

omit [FiniteDimensional ℝ E] in
/-- Outside a full set lie exactly the faces with a vertex outside, up to closure. -/
theorem closure_diff_eq (hK : K.faces.Finite) (hH : IsFullIn K H) :
    closure (K.space \ H) = ⋃ s ∈ {s ∈ K.faces | ¬ ↑s ⊆ H}, convexHull ℝ (s : Set E) := by
  refine Subset.antisymm (closure_minimal (fun x hx => ?_) ?_) (iUnion₂_subset fun s hs x hx => ?_)
  · obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx.1
    exact mem_iUnion₂.2 ⟨s, ⟨hs, fun h =>
      hx.2 (hH.convexHull_subset hs h (openFace_subset_convexHull s hxs))⟩,
      openFace_subset_convexHull s hxs⟩
  · exact (hK.sep _).isClosed_biUnion fun s _ => s.finite_toSet.isClosed_convexHull ℝ
  · have hsub : openFace s ⊆ K.space \ H := fun y hy => ⟨openFace_subset_space hs.1 hy, fun h =>
      hs.2 (hH.subset_of_mem hs.1 hy h)⟩
    refine closure_mono hsub ?_
    obtain ⟨c, hc⟩ := openFace_nonempty (K.nonempty_of_mem_faces hs.1)
    have hcont : Continuous fun ε : ℝ => (1 - ε) • x + ε • c := by fun_prop
    have h0 : x = (fun ε : ℝ => (1 - ε) • x + ε • c) 0 := by simp
    rw [h0]
    refine map_mem_closure hcont (s := Ioc (0 : ℝ) 1) ?_ ?_
    · rw [closure_Ioc zero_ne_one]
      exact left_mem_Icc.2 zero_le_one
    · intro ε hε
      obtain ⟨u, hu, hu1, rfl⟩ := Finset.mem_convexHull'.1 hx
      obtain ⟨w, hw, hw1, rfl⟩ := hc
      refine ⟨fun y => (1 - ε) * u y + ε * w y, fun y hy => ?_, ?_, ?_⟩
      · have := mul_pos hε.1 (hw y hy)
        have := mul_nonneg (show (0 : ℝ) ≤ 1 - ε by linarith [hε.2]) (hu y hy)
        linarith
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu1, hw1]
        ring
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

/-- The closure of what a compact polyhedron leaves of another is one. -/
theorem isCompactPolyhedron_closure_diff {A : Set E} (hA : IsCompactPolyhedron A)
    (hH : IsCompactPolyhedron H) (hHA : H ⊆ A) : IsCompactPolyhedron (closure (A \ H)) := by
  obtain ⟨K, hK, rfl, hfull⟩ := exists_triangulation hA (B := fun _ : Unit => H) (fun _ => hH)
    fun _ => hHA
  rw [closure_diff_eq hK (hfull ())]
  exact GluingSpines.isCompactPolyhedron_biUnion_convexHull (hK.sep _)

/-- The intersection of two compact polyhedra is one. -/
theorem isCompactPolyhedron_inter {B C : Set E} (hB : IsCompactPolyhedron B)
    (hC : IsCompactPolyhedron C) : IsCompactPolyhedron (B ∩ C) := by
  obtain ⟨K, hK, hsp, hfull⟩ := exists_triangulation
    (GluingSpines.isCompactPolyhedron_union hB hC) (B := fun b : Bool => cond b B C)
    (fun b => by cases b <;> assumption)
    (fun b => by cases b <;> simp)
  have hBf : IsFullIn K B := hfull true
  have hCf : IsFullIn K C := hfull false
  have h : B ∩ C = ⋃ s ∈ {s ∈ K.faces | ↑s ⊆ B ∩ C}, convexHull ℝ (s : Set E) := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun s hs => subset_inter
      (hBf.convexHull_subset hs.1 (hs.2.trans inter_subset_left))
      (hCf.convexHull_subset hs.1 (hs.2.trans inter_subset_right)))
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K (hsp.symm ▸ Or.inl hx.1 : x ∈ K.space)
    exact mem_iUnion₂.2 ⟨s, ⟨hs, subset_inter
      (hBf.subset_of_mem hs hxs hx.1)
      (hCf.subset_of_mem hs hxs hx.2)⟩, openFace_subset_convexHull s hxs⟩
  exact h.symm ▸ GluingSpines.isCompactPolyhedron_biUnion_convexHull (hK.sep _)

end Canon.CommonTriangulation

namespace Manifold3.Hyperbolisation

open Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A piecewise-affine height of the half band makes the graph of the cut a polyhedron. -/
theorem exists_cutHeight {A S H T : Set E} (hA : IsCompactPolyhedron A)
    (hH : IsCompactPolyhedron H) (hHA : H ⊆ A) (hS : IsCompactPolyhedron S) (hSH : S ⊆ H)
    (hT : H ∩ closure (A \ H) = S ∪ T) (hTc : IsClosed T) (hST : Disjoint S T) :
    ∃ w : E → ℝ, IsPiecewiseAffineOn w A ∧ (∀ x ∈ S, w x = 1) ∧ (∀ x ∈ T, w x = 0) ∧
      IsCompactPolyhedron
        ((fun x => (x, (0 : ℝ))) '' closure (A \ H) ∪ (fun x => (x, w x)) '' H) := by
  classical
  obtain ⟨K, hK, rfl, hfull⟩ := CommonTriangulation.exists_triangulation hA
    (B := fun b : Bool => cond b H S) (fun b => by cases b <;> assumption)
    (fun b => by cases b; exacts [hSH.trans hHA, hHA])
  have hHf : IsFullIn K H := hfull true
  have hSf : IsFullIn K S := hfull false
  let w := vertexMap K fun v => if v ∈ S then (1 : ℝ) else 0
  have hw : IsPiecewiseAffineOn w K.space := isPiecewiseAffineOn_vertexMap hK _
  refine ⟨w, hw, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨s, hs, hsS, hxs⟩ := hSf.exists_face hx
    rw [show w x = _ from vertexMap_eq_sum hs hxs _,
      Finset.sum_congr rfl fun v hv => by rw [if_pos (hsS hv), smul_eq_mul, mul_one],
      (bary_spec hs hxs).2.2.1]
  · have hxH : x ∈ H ∩ closure (K.space \ H) := hT.symm ▸ Or.inr hx
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K (hHA hxH.1)
    have hsub : convexHull ℝ (s : Set E) ⊆ S ∪ T := by
      rw [← hT]
      refine subset_inter (hHf.convexHull_subset hs (hHf.subset_of_mem hs hxs hxH.1)) ?_
      have hxc := hxH.2
      rw [CommonTriangulation.closure_diff_eq hK hHf] at hxc ⊢
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hxc
      exact fun y hy => mem_biUnion ht (convexHull_mono (Finset.coe_subset.2
        (face_subset_of_mem hs ht.1 hxs hxt)) hy)
    have hsT : convexHull ℝ (s : Set E) ⊆ T := fun y hy => by
      refine (hsub hy).resolve_left fun hyS => ?_
      obtain ⟨z, -, hzS, hzT⟩ := isPreconnected_closed_iff.1 (convex_convexHull ℝ _).isPreconnected
        S T (GluingSpines.isCompact_of_isCompactPolyhedron hS).isClosed hTc hsub ⟨y, hy, hyS⟩
        ⟨x, openFace_subset_convexHull s hxs, hx⟩
      exact hST.le_bot ⟨hzS, hzT⟩
    rw [show w x = _ from vertexMap_eq_sum hs (openFace_subset_convexHull s hxs) _,
      Finset.sum_congr rfl fun v hv => by
        rw [if_neg (hST.notMem_of_mem_right (hsT (subset_convexHull ℝ _ hv))), smul_zero],
      Finset.sum_const_zero]
  · refine GluingSpines.isCompactPolyhedron_union
      (GluingSpines.isCompactPolyhedron_image
        (CommonTriangulation.isCompactPolyhedron_closure_diff ⟨K, hK, rfl⟩ hH hHA) ?_)
      (GluingSpines.isCompactPolyhedron_image hH ?_)
    · exact (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _).prodMk
        (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E (0 : ℝ)) _)
    · exact (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _).prodMk
        (hw.mono hHA)

end Manifold3.Hyperbolisation
