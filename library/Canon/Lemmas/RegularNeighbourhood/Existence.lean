/-
Triangulated neighbourhoods of compact polyhedra.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Adapted
import Canon.Lemmas.RegularNeighbourhood.Derived
import Canon.Lemmas.SimplicialComplex.BasisRealization

/-!
# Triangulated neighbourhoods

Every compact polyhedron has a neighbourhood which is triangulated by a finite complex with the
polyhedron as a full subcomplex.

## Main results

* `ComparisonTheorems.RegularNeighbourhood.isCentreMap_barycentre`: barycentres are centres.
* `ComparisonTheorems.RegularNeighbourhood.exists_full_subcomplex`: the triangulated neighbourhood.
-/

namespace ComparisonTheorems.RegularNeighbourhood

open Geometry Geometry.SimplicialComplex Published2.DerivedSubdivision

section Centre

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The barycentres of the simplices are centres. -/
theorem isCentreMap_barycentre (K : SimplicialComplex ℝ E) :
    IsCentreMap K fun s => ∑ v ∈ s, (s.card : ℝ)⁻¹ • v := fun s hs => by
  refine ⟨HandleCalculus.centre_mem_convexHull (K.nonempty_of_mem_faces hs), fun h => ?_⟩
  obtain ⟨t, ht, hx⟩ := Set.mem_iUnion₂.1 h
  exact ht.ne (HandleCalculus.eq_of_centre_mem (K.indep hs) (K.nonempty_of_mem_faces hs) ht.1 hx)

/-- The derived subdivision of a subcomplex is a full subcomplex of the derived subdivision. -/
theorem mem_faces_derivedSubdivision_of_subcomplex {K L : SimplicialComplex ℝ E}
    {c : Finset E → E} (hK : IsCentreMap K c) (hL : IsCentreMap L c) (h : L.faces ⊆ K.faces)
    {x : Finset E} (hx : x ∈ (derivedSubdivision K c hK).faces)
    (hxL : ∀ p ∈ x, p ∈ (derivedSubdivision L c hL).vertices) :
    x ∈ (derivedSubdivision L c hL).faces := by
  obtain ⟨hne, -, hx⟩ := (mem_faces_derivedSubdivision_iff hK).1 hx
  refine (mem_faces_derivedSubdivision_iff hL).2 ⟨hne, fun p hp => ?_,
    fun s hs t ht => hx s (h hs) t (h ht)⟩
  exact ((mem_faces_derivedSubdivision_iff hL).1 (hxL p hp)).2.1 p (Finset.mem_singleton_self p)

end Centre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every compact set lies in the interior of a simplex. -/
theorem exists_finite_complex_superset {X : Set E} (hX : IsCompact X) :
    ∃ S : SimplicialComplex ℝ E, S.faces.Finite ∧ X ⊆ interior S.space := by
  classical
  let Φ := (Module.finBasis ℝ E).equivFunL
  obtain ⟨R, hR⟩ := (hX.image Φ.continuous).isBounded.exists_norm_le
  obtain ⟨K, hK, hKR⟩ := exists_simplex_superset_box (Module.finrank ℝ E) (|R| + 1)
  refine ⟨K.imageOfInjOn Φ.symm.toLinearEquiv.toLinearMap Φ.symm.injective.injOn,
    finite_faces_imageOfInjOn _ _ _ hK, fun x hx => mem_interior.2
      ⟨Φ ⁻¹' Metric.ball 0 (|R| + 1), fun y hy => ?_, Metric.isOpen_ball.preimage Φ.continuous, ?_⟩⟩
  · rw [space_imageOfInjOn]
    refine ⟨Φ y, hKR ?_, Φ.symm_apply_apply y⟩
    have h i : |Φ y i| ≤ |(|R| + 1)| := ((norm_le_pi_norm (Φ y) i).trans
      (mem_ball_zero_iff.1 hy).le).trans (le_abs_self _)
    exact ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩
  · exact mem_ball_zero_iff.2 (((hR _ ⟨x, hx, rfl⟩).trans (le_abs_self R)).trans_lt (lt_add_one _))

/-- **Triangulated neighbourhoods.** Every compact polyhedron is triangulated by a full subcomplex
of a finite complex which covers a neighbourhood of the polyhedron. -/
theorem exists_full_subcomplex {X : Set E} (hX : IsCompactPolyhedron X) :
    ∃ K L : SimplicialComplex ℝ E, K.faces.Finite ∧ X ⊆ interior K.space ∧ L.faces ⊆ K.faces ∧
      L.space = X ∧ ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces := by
  classical
  obtain ⟨T, hT, rfl⟩ := hX
  obtain ⟨S, hS, hTS⟩ := exists_finite_complex_superset (isCompact_space_of_finite_faces hT)
  obtain ⟨S', A, -, hS', hsp, -, hA⟩ := HandleCalculus.exists_adapted_subdivision (fun _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) S hS trivial (fun _ : Unit => T) fun _ => hT
  obtain ⟨hAS, hAT, -⟩ := hA ()
  refine ⟨derivedSubdivision S' _ (isCentreMap_barycentre S'),
    derivedSubdivision (A ()) _ (isCentreMap_barycentre _), finite_derivedSubdivision hS' _, ?_,
    fun x hx => ?_, ?_, fun s => mem_faces_derivedSubdivision_of_subcomplex _ _ hAS⟩
  · rwa [space_derivedSubdivision, hsp]
  · obtain ⟨C, hne, hC, h⟩ := hx
    exact ⟨C, hne, hC.trans hAS, h⟩
  · rw [space_derivedSubdivision, hAT]
    exact Set.inter_eq_right.2 (hTS.trans interior_subset)

end ComparisonTheorems.RegularNeighbourhood
