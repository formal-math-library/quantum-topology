/-
Piecewise affine maps of a triangulated space are linear on a subdivision.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Refinement
import Canon.Lemmas.Links3.SimplicialComplex.CocycleTransport
import Canon.Lemmas.Triangulation.OfSpace

/-!
# Subdivisions on which a map is linear

## Main results

* `TriangulationB.exists_subdivision_linear`
-/

open Set

namespace TriangulationB

variable {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- **A piecewise affine map of a triangulated space is linear on the simplices of a
subdivision.**  The vertex `i` of the subdivision has the barycentric coordinates `p i`. -/
theorem exists_subdivision_linear (T : TriangulationB X) {f : (Fin T.numVertices → ℝ) → F}
    (hf : Canon.IsPiecewiseAffineOn f T.complex.stdRealization) :
    ∃ (A : TriangulationB X) (p : Fin A.numVertices → Fin T.numVertices → ℝ),
      ∀ y : A.complex.stdRealization,
        (T.toHomeomorph.symm (A.toHomeomorph y) : Fin T.numVertices → ℝ) = ∑ i, y.1 i • p i ∧
          f (∑ i, y.1 i • p i) = ∑ i, y.1 i • f (p i) := by
  classical
  let K := SpineModels.realise T.complex.toPreAbstractSimplicialComplex
  have hT : K.space = T.complex.stdRealization :=
    Published3.SimplicialComplex.space_realise T.complex
  have hK : K.faces.Finite := SpineModels.finite_faces_realise _
  have := hK.to_subtype
  obtain ⟨L, hL, hsub, -, haff⟩ := EquivariantSphere.exists_subdivision_affineOn hK
    (fun t : K.faces => t.1) (fun _ => f) fun t => hf.mono (hT ▸ K.convexHull_subset_space t.2)
  obtain ⟨A, p, -, hA, hAp⟩ := exists_of_space L hL
    ((Homeomorph.setCongr (hsub.space_eq.trans hT)).trans T.toHomeomorph)
  refine ⟨A, p, fun y => ⟨hAp y, ?_⟩⟩
  obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
  have hs' : s.image p ∈ L.faces := hA ▸ mem_image_of_mem _ hs
  obtain ⟨t, ht, hst⟩ := hsub.exists_face _ hs'
  obtain ⟨a, ha⟩ := haff ⟨t, ht⟩ _ hs' (convexHull_min hst (convex_convexHull ℝ _))
  have hy : ∑ i ∈ s, y.1 i = 1 :=
    (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hys.2 i hi).trans hys.1.2
  have hp : ∀ i ∈ s, p i ∈ convexHull ℝ (s.image p : Set (Fin T.numVertices → ℝ)) := fun i hi =>
    subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem p hi))
  rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hys.2 i hi, zero_smul],
    ← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hys.2 i hi, zero_smul],
    ha ((convex_convexHull ℝ _).sum_mem (fun i _ => hys.1.1 i) hy hp)]
  have h (x) : a x = a.contLinear x + a 0 := congrFun a.decomp x
  have hf' : ∀ i ∈ s, y.1 i • f (p i) = a.contLinear (y.1 i • p i) + y.1 i • a 0 := fun i hi => by
    rw [ha (hp i hi), h, smul_add, map_smul]
  rw [h, map_sum, Finset.sum_congr rfl hf', Finset.sum_add_distrib, ← Finset.sum_smul, hy, one_smul]

end TriangulationB
