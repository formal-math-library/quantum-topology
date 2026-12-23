/-
Orientations of vertices and a subdivided segment, for the tests of orientation-preserving maps.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.PolytopeCut
import Canon.Lemmas.Topology.PiecewiseLinear.SignedVolume

/-!
# Models in dimension zero

* `Geometry.SimplicialComplex.vertexOrientation`: the orientation with every vertex positive.
* `Geometry.SimplicialComplex.exists_subdivision_centredSegment`: the segment with a vertex at `0`.
-/

noncomputable section

open Set Geometry

namespace Geometry.SimplicialComplex

/-- The signs `+` on all vertices. -/
def vertexOrientation {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) : K.Orientation 0 :=
  open scoped Classical in
  { toFun := fun v => if K.IsOrderedFace v then 1 else 0
    toFun_eq_zero := fun _ hv => if_neg hv
    toFun_eq_one_or := fun _ hv => Or.inl (if_pos hv)
    toFun_comp_perm := fun v π => by
      obtain rfl : π = Equiv.refl _ := Equiv.ext fun i => Fin.ext (by omega)
      by_cases hv : K.IsOrderedFace v <;> simp [hv]
    opposite := fun a b g _ hg _ _ => absurd (K.nonempty_of_mem_faces hg) (by simp) }

/-- The segment `[-1, 1]` has a finite subdivision with the vertex `0`. -/
theorem exists_subdivision_centredSegment :
    ∃ T : SimplicialComplex ℝ (Fin 1 → ℝ), T.faces.Finite ∧ T.space = centredSegment.space ∧
      ({0} : Finset (Fin 1 → ℝ)) ∈ T.faces := by
  obtain ⟨T, hT, hsp, hsign⟩ := exists_space_eq_Icc (-1 : Fin 1 → ℝ) 1
    (L := {(LinearMap.proj 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ).toAffineMap}) (finite_singleton _)
  have hseg : Icc (-1 : Fin 1 → ℝ) 1 = centredSegment.space := by
    refine Subset.antisymm (fun p hp => segment_subset_centredSegment hp) fun p hp => ?_
    obtain ⟨s, hs, hps⟩ := SimplicialComplex.mem_space_iff.1 hp
    refine convexHull_min (fun x hx => ?_) (convex_Icc _ _) hps
    have hx' := hs.2 hx
    simp only [segmentEnds, Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl <;> simp [Pi.le_def]
  refine ⟨T, hT, hsp.trans hseg, ?_⟩
  obtain ⟨s, hs, h0⟩ := SimplicialComplex.mem_space_iff.1
    (show (0 : Fin 1 → ℝ) ∈ T.space from hsp ▸ ⟨fun _ => by simp, fun _ => by simp⟩)
  refine T.down_closed hs (Finset.singleton_subset_iff.2 ?_) (Finset.singleton_nonempty _)
  by_contra hns
  have hsub : ∀ x ∈ s, x 0 ≠ 0 := fun x hx e => hns (by
    have : x = 0 := funext fun i => by rw [Fin.eq_zero i]; simpa using e
    exact this ▸ hx)
  rcases hsign s hs _ (mem_singleton _) with hpos | hneg
  · have : convexHull ℝ (s : Set (Fin 1 → ℝ)) ⊆ {x | 0 < x 0} :=
      convexHull_min (fun x hx => lt_of_le_of_ne
        (by simpa using hpos x (subset_convexHull ℝ _ hx)) (hsub x hx).symm)
        (convex_halfSpace_gt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).isLinear 0)
    simpa using this h0
  · have : convexHull ℝ (s : Set (Fin 1 → ℝ)) ⊆ {x | x 0 < 0} :=
      convexHull_min (fun x hx => lt_of_le_of_ne
        (by simpa using hneg x (subset_convexHull ℝ _ hx)) (hsub x hx))
        (convex_halfSpace_lt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).isLinear 0)
    simpa using this h0

end Geometry.SimplicialComplex
