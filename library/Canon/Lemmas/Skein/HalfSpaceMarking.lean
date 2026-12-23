/-
Markings of the closed half-space of dimension three by parallel segments of its boundary plane.
-/
import Canon.Skein.MarkedThreeManifold
import Canon.Lemmas.Skein.HalfSpaceSegment

/-!
# Markings of the closed half-space by parallel segments

The closed half-space `EuclideanHalfSpace 3` with finitely many parallel open segments
`{(0, t, c i) | 0 < t < 1}` of its boundary plane, at distinct heights `c i` and each directed by
increasing `t`, is a marked 3-manifold (`Skein.HalfSpaceMarking.exists_of_eq_iUnion_segment`).
-/

open Set Topology Skein.HalfSpaceSegment
open scoped Manifold ContDiff

namespace Skein.HalfSpaceMarking

attribute [local instance] t2Space_halfSpace secondCountableTopology_halfSpace

/-- The closed half-space with a marking which is a union of parallel open segments of the
boundary plane at distinct heights, all directed by increasing `t`, is a marked 3-manifold. -/
theorem exists_of_eq_iUnion_segment {k : ℕ} {c : Fin k → ℝ} (hc : Function.Injective c)
    {N : Set (EuclideanHalfSpace 3)} (hN : N = ⋃ i, segment 0 (c i)) :
    ∃ S : MarkedThreeManifold (EuclideanHalfSpace 3) N, ∀ x, S.direction x = ray x := by
  subst hN
  exact ⟨{  connected := inferInstance
            orientation := Manifold.Orientation.ofModel (𝓡∂ 3)
              (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 3))).orientation
            subset_boundary := iUnion_subset fun i => segment_zero_subset_boundary (c i)
            direction := fun x => ray x
            exists_param := ⟨k, fun i t => pt 0 t (c i),
              fun i => (contMDiff_pt 0 (c i)).contMDiffOn,
              isEmbedding_pt 0 hc, iUnion_image_pt 0 c, fun i t h ht =>
                ⟨by rw [mfderiv_pt]; exact e_ne_zero _,
                  (ray_eq_iff _ _).2 (by rw [mfderiv_pt])⟩⟩ }, fun x => rfl⟩

/-- The closed half-space without marking is a marked 3-manifold. -/
theorem exists_empty : Nonempty (MarkedThreeManifold (EuclideanHalfSpace 3) ∅) := by
  obtain ⟨S, -⟩ := exists_of_eq_iUnion_segment (k := 0) (c := fun i => i.elim0)
    (fun i => i.elim0) (N := ∅) (by simp)
  exact ⟨S⟩

/-- The closed half-space with the segment at the height `c`, directed by increasing `t`, is a
marked 3-manifold. -/
theorem exists_segment (c : ℝ) :
    ∃ S : MarkedThreeManifold (EuclideanHalfSpace 3) (segment 0 c), ∀ x, S.direction x = ray x :=
  exists_of_eq_iUnion_segment (k := 1) (c := fun _ => c) (fun _ _ _ => Subsingleton.elim _ _)
    (iUnion_const _).symm

/-- The closed half-space with the segments at the heights `0` and `1`, both directed by
increasing `t`, is a marked 3-manifold. -/
theorem exists_two_segments :
    ∃ S : MarkedThreeManifold (EuclideanHalfSpace 3) (segment 0 0 ∪ segment 0 1),
      ∀ x, S.direction x = ray x := by
  refine exists_of_eq_iUnion_segment (k := 2) (c := ![0, 1]) ?_ ?_
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  · ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    · rintro ⟨i, h⟩
      fin_cases i
      · exact Or.inl h
      · exact Or.inr h

end Skein.HalfSpaceMarking
