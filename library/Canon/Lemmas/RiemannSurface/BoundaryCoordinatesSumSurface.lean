import Canon.Lemmas.RiemannSurface.BoundaryCoordinatesSum

/-!
# The surface left by the holes of a disjoint union

For coordinatised holes `c` on `X` and `d` on `Y`, the surface left in `X ⊕ Y` by the holes of
`c.sum d` is the surface of `c` in the first summand and the surface of `d` in the second one,
and the boundary circles of the first holes are those of `c`.  A bijection between the surfaces
of two families of holes on `Y` extends by the identity of `X`.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace BoundaryCoordinates

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω X] [IsManifold 𝓘(ℂ) ω Y] {n m : ℕ}

/-- A hole of the disjoint union is centred in the second summand exactly when it is one of the
last holes. -/
theorem sum_point_mem_range_inr_iff (c : BoundaryCoordinates X n) (d : BoundaryCoordinates Y m)
    (i : Fin (n + m)) : (c.sum d).point i ∈ range (Sum.inr : Y → X ⊕ Y) ↔ n ≤ (i : ℕ) := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [sum_point_castAdd]
    refine iff_of_false (fun ⟨x, hx⟩ => Sum.inr_ne_inl hx) ?_
    simp
  · rw [sum_point_natAdd]
    exact iff_of_true (mem_range_self _) (by simp)

/-- A point of the first summand is on the surface of the disjoint union exactly when it is on
the surface of the first family of holes. -/
theorem inl_mem_surface_sum_iff (c : BoundaryCoordinates X n) (d : BoundaryCoordinates Y m)
    (x : X) : (Sum.inl x : X ⊕ Y) ∈ (c.sum d).surface ↔ x ∈ c.surface := by
  constructor
  · intro h i hx
    refine h (Fin.castAdd m i) ?_
    simp only [sum, Fin.addCases_left, OpenPartialHomeomorph.lift_openEmbedding_symm, image_comp]
    exact mem_image_of_mem _ hx
  · intro h i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [sum, Fin.addCases_left, OpenPartialHomeomorph.lift_openEmbedding_symm,
        image_comp]
      rintro ⟨y, hy, e⟩
      exact h i (Sum.inl_injective e ▸ hy)
    · simp only [sum, Fin.addCases_right, OpenPartialHomeomorph.lift_openEmbedding_symm,
        image_comp]
      rintro ⟨y, -, e⟩
      exact Sum.inr_ne_inl e

/-- A point of the second summand is on the surface of the disjoint union exactly when it is on
the surface of the second family of holes. -/
theorem inr_mem_surface_sum_iff (c : BoundaryCoordinates X n) (d : BoundaryCoordinates Y m)
    (y : Y) : (Sum.inr y : X ⊕ Y) ∈ (c.sum d).surface ↔ y ∈ d.surface := by
  constructor
  · intro h j hy
    refine h (Fin.natAdd n j) ?_
    simp only [sum, Fin.addCases_right, OpenPartialHomeomorph.lift_openEmbedding_symm,
      image_comp]
    exact mem_image_of_mem _ hy
  · intro h i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [sum, Fin.addCases_left, OpenPartialHomeomorph.lift_openEmbedding_symm,
        image_comp]
      rintro ⟨x, -, e⟩
      exact Sum.inl_ne_inr e
    · simp only [sum, Fin.addCases_right, OpenPartialHomeomorph.lift_openEmbedding_symm,
        image_comp]
      rintro ⟨x, hx, e⟩
      exact h j (Sum.inr_injective e ▸ hx)

/-- The boundary circles of the first holes of the disjoint union are those of the first
family, in the first summand. -/
theorem sum_boundaryParam_castAdd (c : BoundaryCoordinates X n) (d : BoundaryCoordinates Y m)
    (i : Fin n) (ζ : Circle) :
    (c.sum d).boundaryParam (Fin.castAdd m i) ζ = Sum.inl (c.boundaryParam i ζ) := by
  simp [boundaryParam, sum]

/-- A bijection between the surfaces of two families of holes on `Y`, extended by the identity
of `X`, is a bijection between the surfaces of the disjoint unions. -/
theorem bijOn_sumMap_surface_sum (c : BoundaryCoordinates X n) (d d' : BoundaryCoordinates Y m)
    {f : Y → Y} (hf : BijOn f d.surface d'.surface) :
    BijOn (Sum.map id f) (c.sum d).surface (c.sum d').surface := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (x | y) h
    · exact (inl_mem_surface_sum_iff c d' x).2 ((inl_mem_surface_sum_iff c d x).1 h)
    · exact (inr_mem_surface_sum_iff c d' (f y)).2
        (hf.mapsTo ((inr_mem_surface_sum_iff c d y).1 h))
  · rintro (x | y) h (x' | y') h' e
    · exact congrArg Sum.inl (Sum.inl_injective e)
    · exact absurd e Sum.inl_ne_inr
    · exact absurd e Sum.inr_ne_inl
    · exact congrArg Sum.inr (hf.injOn ((inr_mem_surface_sum_iff c d y).1 h)
        ((inr_mem_surface_sum_iff c d y').1 h') (Sum.inr_injective e))
  · rintro (x | y) h
    · exact ⟨Sum.inl x, (inl_mem_surface_sum_iff c d x).2 ((inl_mem_surface_sum_iff c d' x).1 h),
        rfl⟩
    · obtain ⟨y', hy', rfl⟩ := hf.surjOn ((inr_mem_surface_sum_iff c d' y).1 h)
      exact ⟨Sum.inr y', (inr_mem_surface_sum_iff c d y').2 hy', rfl⟩

end BoundaryCoordinates
