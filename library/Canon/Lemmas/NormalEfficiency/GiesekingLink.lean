/-
The link of the vertex of the Gieseking manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.NormalEfficiency.PieceSigns
import Canon.Lemmas.NormalEfficiency.SmallModels
import Canon.Lemmas.NormalEfficiency.VectorTypes
import Canon.Published3.ThreeManifold.Gieseking
import Canon.Surface.Torus

/-!
# Normal surfaces in the Gieseking manifold

In the triangulation of the Gieseking manifold by one tetrahedron every normal surface consists of
triangles, and the link of the vertex is a Klein bottle.

## Main results

* `ComparisonTheorems.NormalEfficiency.gieseking_vector`: the normal surfaces.
* `ComparisonTheorems.NormalEfficiency.isNonorientableOfGenus_giesekingLink`: the link is a Klein bottle.
-/

namespace ComparisonTheorems.NormalEfficiency

open TuraevViro GluedTetrahedra IndexExamples Published3

open scoped Manifold

/-- The torus is orientable. -/
theorem nonempty_orientation_torus : Nonempty (TopManifold.Orientation 2 (Circle × Circle)) := by
  have h := (Manifold.isOrientableB_iff_nonempty_orientation
    (I := (𝓡 1).prod (𝓡 1)) (M := Circle × Circle)).1 ⟨Surface.torusOrientation⟩
  rwa [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 by
    simp] at h

/-- No edge of the tetrahedron is glued to itself reversed. -/
theorem not_hasReversedEdge_gieseking : ¬gieseking.HasReversedEdge :=
  not_hasReversedEdge_of_lt <| by
    unfold GluedTetrahedra.DirectedEdgeStep
    decide +kernel

/-- In the triangulation of the Gieseking manifold every normal surface is made of triangles, and
its Euler characteristic is zero. -/
theorem gieseking_vector (N : gieseking.NormalSurface) :
    (∀ t j, N.quad t j = 0) ∧ N.eulerChar = 0 := by
  have m0 : N.tri () 0 + N.quad () 0 = N.tri () 0 + N.quad () 2 :=
    N.matching (0 : Fin 2) 0 (by decide)
  have m1 : N.tri () 2 + N.quad () 2 = N.tri () 1 + N.quad () 1 :=
    N.matching (0 : Fin 2) 1 (by decide)
  have m2 : N.tri () 3 + N.quad () 1 = N.tri () 2 + N.quad () 0 :=
    N.matching (0 : Fin 2) 2 (by decide)
  have m3 : N.tri () 1 + N.quad () 0 = N.tri () 0 + N.quad () 1 :=
    N.matching (1 : Fin 2) 0 (by decide)
  have m4 : N.tri () 2 + N.quad () 1 = N.tri () 1 + N.quad () 2 :=
    N.matching (1 : Fin 2) 1 (by decide)
  have a02 : N.quad () 0 = 0 ∨ N.quad () 2 = 0 := by
    by_contra! h
    exact absurd (N.admissible () 0 2 h.1 h.2) (by decide)
  have hq : ∀ t j, N.quad t j = 0 := by
    intro t j
    show N.quad () j = 0
    fin_cases j <;> simp <;> omega
  refine ⟨hq, ?_⟩
  have h := N.two_mul_eulerChar
  let e : gieseking.Edge ≃ Fin 1 :=
    quotEquiv (α := Unit × TetEdge) (fun _ => 0) (fun _ _ _ => rfl)
      (fun _ => ((), ⟨{0, 1}, rfl⟩)) (fun x => ![0, 1, 2, 1, 3, 2] (edgeCode x.2))
      (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide)
  have hedge : ∑ e, (N.edgeWeight e : ℤ) = N.tri () 0 + N.tri () 1 := by
    rw [← e.symm.sum_comp, Fin.sum_univ_one]
    have := N.weightAt_eq () 0 1 (by decide) 1 2 (by decide)
    rw [hq, hq] at this
    exact_mod_cast this
  simp only [eulerTwice, hedge, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_four,
    Fin.sum_univ_three, hq] at h
  rw [show (default : gieseking.Tet) = () from rfl] at h
  have h0 := hq () 0
  have h1 := hq () 1
  have h2 := hq () 2
  omega

/-- **The link of the vertex of the Gieseking manifold is a Klein bottle.** -/
theorem isNonorientableOfGenus_giesekingLink {S : Set (GluedSpace giesekingSide giesekingPerm
    fun _ _ => True)} {N : gieseking.NormalSurface} (h : HasCoordinates gieseking S N)
    (hl : N.IsVertexLink (gieseking.cuspAt () 0)) : Surface.IsNonorientableOfGenus S 2 := by
  obtain ⟨g, hg⟩ := gieseking.exists_tetrahedralGluing
  refine ((h.types not_hasReversedEdge_gieseking hl.isConnected).2.2.2.1
    (gieseking_vector N).2).resolve_left fun ⟨e⟩ => ?_
  obtain ⟨o⟩ := nonempty_orientation_torus
  obtain ⟨o'⟩ := NormalSurfaces.nonempty_orientation_of_homeomorph e.symm o
  have := NormalSurfaces.nonempty_orientation_of_homeomorph
    ((isClosedEmbedding_inclusion hg).isEmbedding.homeomorphImage S) o'
  obtain ⟨ν, hν⟩ := (nonempty_orientation_iff_exists_sides ((hasCoordinates_iff hg).1 h).2
    (pieceCoordinates_eq_zero N)).1 this
  -- the sides of the triangles do not agree along the arc in which one of them meets itself
  have e0 : g.partner ((), 3) = ((), 1) ∧ g.vertexMap ((), 3) = giesekingPerm 0 := hg (0 : Fin 2)
  have hx : 0 < N.pieceCoordinates ((), 0) := by
    show 0 < N.tri () 0
    rw [hl.1, if_pos rfl]
    exact one_pos
  have h1 := hν ((), 0, 0) ((), 0, 0) 3 0 0 (by decide) ⟨hx, by decide, rfl⟩
  rw [e0.1, e0.2] at h1
  have h2 := h1 rfl ⟨hx, by decide, rfl⟩
  revert h2
  generalize ν _ = v
  revert v
  decide

end ComparisonTheorems.NormalEfficiency
