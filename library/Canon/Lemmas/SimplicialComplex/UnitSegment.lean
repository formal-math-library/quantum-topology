/-
The segment as a simplicial complex has no orientation.
-/
import Canon.Lemmas.SimplicialComplex.CycleOrientation
import Canon.Lemmas.SimplicialComplex.FreeFace
import Canon.Lemmas.SimplicialComplex.UnitSegmentLocal

/-!
# The segment has no orientation

`Geometry.SimplicialComplex.unitSegment` is the segment `[0, 1]` of the real line as a
simplicial complex with the faces `{0}`, `{1}` and `{0, 1}`, defined in
`Canon.Lemmas.SimplicialComplex.UnitSegmentLocal`.  For any order of its two
vertices it has no orientation in dimension `1`
(`Geometry.SimplicialComplex.isEmpty_cycleOrientation_unitSegment`): its only `1`-simplex has a
boundary which is not zero.
-/

namespace Geometry.SimplicialComplex

/-- The segment has no orientation in dimension `1`, for any order of its vertices: the
boundary of its only `1`-simplex is not zero. -/
theorem isEmpty_cycleOrientation_unitSegment [LinearOrder unitSegment.vertices] :
    IsEmpty (unitSegment.CycleOrientation 1) := by
  refine ⟨fun o => ?_⟩
  have hsub : Subsingleton (unitSegment.abstractComplex.Simplex 1) := ⟨fun s t => by
    have key : ∀ u : unitSegment.abstractComplex.Simplex 1,
        u.vertices.map (Function.Embedding.subtype _) = {0, 1} := fun u =>
      Finset.eq_of_subset_of_card_le (mem_faces_unitSegment.1 u.mem).2
        (by rw [Finset.card_map, u.card_eq]; exact Finset.card_le_two)
    exact AbstractSimplicialComplex.Simplex.ext
      (Finset.map_injective _ ((key s).trans (key t).symm))⟩
  have h0 : (0 : ℝ) ∈ unitSegment.vertices :=
    mem_faces_unitSegment.2 ⟨Finset.singleton_nonempty 0, by simp⟩
  have h1 : (1 : ℝ) ∈ unitSegment.vertices :=
    mem_faces_unitSegment.2 ⟨Finset.singleton_nonempty 1, by simp⟩
  let s : unitSegment.abstractComplex.Simplex 1 :=
    ⟨{⟨0, h0⟩, ⟨1, h1⟩}, mem_faces_unitSegment.2 ⟨by simp, by
      intro x hx
      simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
        Function.Embedding.coe_subtype] at hx
      obtain ⟨v, hv | hv, rfl⟩ := hx <;> simp [hv]⟩,
      Finset.card_pair (fun h => zero_ne_one (congrArg Subtype.val h))⟩
  have hz := AbstractSimplicialComplex.eq_zero_of_d_eq_zero_of_subsingleton
    (unitSegment.signedSum 1 o.sign) o.d_signedSum
  have hs := o.signedSum_sign_apply s
  rw [hz] at hs
  exact (o.sign s).ne_zero hs.symm

end Geometry.SimplicialComplex
