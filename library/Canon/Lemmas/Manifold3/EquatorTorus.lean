/-
The torus over the equator in `S² × S¹`.
-/
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.Manifold3.StandardTorus
import Canon.Lemmas.TopManifold.SphereChart

/-!
# The torus over the equator in `S² × S¹`

The 2-sphere is the unit sphere of `EuclideanSpace ℝ (Fin 3)` and its equator is the great circle
`x₀ = 0`.  In the closed 3-manifold `S² × S¹` the torus over the equator,
`{p | p.1 0 = 0}`, is compressible: each hemisphere times a point is a disc that spans it.

The stereographic chart of `TopManifold.sphereChart` takes the equator to the unit circle of the
plane, so its inverse gives an open embedding of the open solid torus `ℂ × Circle` into
`S² × S¹` that carries the standard torus `‖z‖ = 1` onto the torus over the equator; the facts
about the standard torus are carried along it.

* `exists_collar`: the torus over the equator is the middle level of a product neighbourhood.
* `not_isLoopIncompressible`: it is compressible.
* `boundary_sphere_prod_circle`, `not_isBoundaryParallel`: `S² × S¹` has empty boundary, so the
  torus is not boundary parallel.
-/

open Topology Metric

namespace Manifold3

namespace EquatorTorus

/-- Forgetting a vanishing first coordinate does not change the norm. -/
theorem norm_dropZero {n : ℕ} {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y 0 = 0) :
    ‖TopManifold.dropZero n y‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_succ, hy]
  simp [TopManifold.dropZero_apply]

/-- The inverse of the stereographic chart takes the unit circle of the plane to the equator
`x₀ = 0` of the sphere, and nothing else. -/
theorem sphereChart_symm_apply_zero_eq_zero_iff (y : EuclideanSpace ℝ (Fin 2)) :
    (((TopManifold.sphereChart 2).symm y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)) 0 = 0 ↔ ‖y‖ = 1 := by
  set x := (TopManifold.sphereChart 2).symm y with hx
  have hsrc : x ∈ (TopManifold.sphereChart 2).source :=
    (TopManifold.sphereChart 2).map_target (by rw [TopManifold.sphereChart_target]; trivial)
  have hne : (x : EuclideanSpace ℝ (Fin 3)) ≠ -TopManifold.basisZero 3 := hsrc
  have hy : TopManifold.sphereChart 2 x = y :=
    (TopManifold.sphereChart 2).right_inv (by rw [TopManifold.sphereChart_target]; trivial)
  have hnorm : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have hu0 : TopManifold.inversion (TopManifold.basisZero 3) (x : EuclideanSpace ℝ (Fin 3)) 0
      = 0 := by
    rw [← TopManifold.inner_basisZero,
      TopManifold.inner_inversion_eq_zero_iff TopManifold.norm_basisZero hne]
    exact hnorm
  have hy' : y = TopManifold.dropZero 2
      (TopManifold.inversion (TopManifold.basisZero 3) (x : EuclideanSpace ℝ (Fin 3))) :=
    hy.symm
  rw [hy', norm_dropZero hu0,
    TopManifold.norm_inversion_eq_one_iff TopManifold.norm_basisZero hne,
    TopManifold.inner_basisZero]

/-- The map `(z, w) ↦ (σ z, w)` of the open solid torus `ℂ × Circle` into `S² × S¹`, where `σ` is
the inverse of the stereographic chart. -/
noncomputable def toSphereProd (p : ℂ × Circle) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  ((TopManifold.sphereChart 2).symm (Complex.orthonormalBasisOneI.repr p.1), p.2)

/-- `toSphereProd` is an open embedding. -/
theorem isOpenEmbedding_toSphereProd : IsOpenEmbedding toSphereProd := by
  have h1 : IsOpenEmbedding ((TopManifold.sphereChart 2).symm) :=
    (TopManifold.sphereChart 2).symm.isOpenEmbedding TopManifold.sphereChart_target
  exact (h1.comp Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding).prodMap
    IsOpenEmbedding.id

/-- `toSphereProd` carries the standard torus `‖z‖ = 1` onto the torus over the equator. -/
theorem image_toSphereProd :
    toSphereProd '' {p : ℂ × Circle | ‖p.1‖ = 1} =
      {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
        (q.1 : EuclideanSpace ℝ (Fin 3)) 0 = 0} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : ‖p.1‖ = 1 := hp
    show ((TopManifold.sphereChart 2).symm (Complex.orthonormalBasisOneI.repr p.1) :
      EuclideanSpace ℝ (Fin 3)) 0 = 0
    rw [sphereChart_symm_apply_zero_eq_zero_iff, LinearIsometryEquiv.norm_map]
    exact hp'
  · intro hq
    have hq' : (q.1 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := hq
    have hne : (q.1 : EuclideanSpace ℝ (Fin 3)) ≠ -TopManifold.basisZero 3 := by
      intro h
      rw [h] at hq'
      simp [TopManifold.basisZero_zero] at hq'
    have hsrc : q.1 ∈ (TopManifold.sphereChart 2).source := hne
    have hleft : (TopManifold.sphereChart 2).symm (TopManifold.sphereChart 2 q.1) = q.1 :=
      (TopManifold.sphereChart 2).left_inv hsrc
    refine ⟨(Complex.orthonormalBasisOneI.repr.symm (TopManifold.sphereChart 2 q.1), q.2), ?_,
      ?_⟩
    · show ‖Complex.orthonormalBasisOneI.repr.symm (TopManifold.sphereChart 2 q.1)‖ = 1
      rw [LinearIsometryEquiv.norm_map, ← sphereChart_symm_apply_zero_eq_zero_iff, hleft]
      exact hq'
    · show ((TopManifold.sphereChart 2).symm (Complex.orthonormalBasisOneI.repr
        (Complex.orthonormalBasisOneI.repr.symm (TopManifold.sphereChart 2 q.1))), q.2) = q
      rw [LinearIsometryEquiv.apply_symm_apply, hleft]

/-- The torus over the equator of `S² × S¹` is the middle level of a product neighbourhood. -/
theorem exists_collar :
    ∃ c : (Circle × Circle) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle,
      IsOpenEmbedding c ∧ c '' {p | p.2 = 0} =
        {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
          (q.1 : EuclideanSpace ℝ (Fin 3)) 0 = 0} := by
  obtain ⟨c, hc, hT⟩ := StandardTorus.exists_collar
  exact ⟨toSphereProd ∘ c, isOpenEmbedding_toSphereProd.comp hc, by
    rw [Set.image_comp, hT, image_toSphereProd]⟩

/-- The torus over the equator of `S² × S¹` is compressible: a hemisphere times a point is a
disc that spans it, and its edge, the equator, bounds no disc in the torus. -/
theorem not_isLoopIncompressible :
    ¬ IsLoopIncompressible ({q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
      (q.1 : EuclideanSpace ℝ (Fin 3)) 0 = 0}) := by
  rw [← image_toSphereProd]
  exact fun h => StandardTorus.not_isLoopIncompressible
    (h.of_image_of_isEmbedding isOpenEmbedding_toSphereProd.isEmbedding)

/-- The closed 3-manifold `S² × S¹` has empty boundary. -/
theorem boundary_sphere_prod_circle :
    TopManifold.boundary 3 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) = ∅ :=
  TopManifold.boundary_eq_empty_of_forall_exists_chart fun p =>
    TopManifold.exists_chart_prod (k := 2) (m := 1)
      (by
        obtain ⟨Φ, hΦ, -⟩ := TopManifold.exists_sphere_euclideanChart (n := 2) p.1
        exact ⟨Φ, hΦ⟩)
      (TopManifold.exists_chart_circle p.2)

/-- The torus over the equator of `S² × S¹` is not boundary parallel: there is no boundary. -/
theorem not_isBoundaryParallel :
    ¬ IsBoundaryParallel ({q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
      (q.1 : EuclideanSpace ℝ (Fin 3)) 0 = 0}) := by
  intro h
  have h' : IsBoundaryParallelRel
      (TopManifold.boundary 3 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle))
      {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
        (q.1 : EuclideanSpace ℝ (Fin 3)) 0 = 0} := h
  rw [boundary_sphere_prod_circle] at h'
  refine absurd h' (Slice.not_isBoundaryParallelRel_empty ?_)
  rw [← image_toSphereProd]
  exact ⟨toSphereProd (1, 1), (1, 1), by simp, rfl⟩

end EquatorTorus

end Manifold3
