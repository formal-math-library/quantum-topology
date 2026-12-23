/-
Faces under maps of vertices.
-/
import Canon.Lemmas.Triangulation.StdSimplexMap

/-!
# Faces under maps of vertices

A map of vertices that carries the realisation of a complex into that of another one carries faces
to faces.
-/

namespace Supplements.Tubes

open Classical in
/-- A map of vertices that carries the realisation of `A` into that of `L` carries simplices to
simplices. -/
theorem image_mem_of_map_mem_stdRealization {n m : ℕ}
    {A : AbstractSimplicialComplex (Fin n)} {L : AbstractSimplicialComplex (Fin m)}
    (f : Fin n → Fin m) (h : ∀ x : stdSimplex ℝ (Fin n), (x : Fin n → ℝ) ∈ A.stdRealization →
      (stdSimplex.map f x : Fin m → ℝ) ∈ L.stdRealization) {s : Finset (Fin n)}
    (hs : s ∈ A.faces) : s.image f ∈ L.faces := by
  have hne : Nonempty s := (A.isRelLowerSet_faces hs).1.to_subtype
  let b : stdSimplex ℝ s := stdSimplex.barycenter
  obtain ⟨t, ht, hb⟩ := Set.mem_iUnion₂.1 (h (stdSimplex.map Subtype.val b)
    (A.map_mem_realization _ hs (fun i => i.2) b))
  refine (L.isRelLowerSet_faces ht).2 (Finset.image_subset_iff.2 fun i hi => ?_)
    ((A.isRelLowerSet_faces hs).1.image f)
  by_contra hit
  have h0 := hb.2 (f i) hit
  rw [stdSimplex.map_comp_apply, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply] at h0
  exact (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => b.2.1 j).1 h0 ⟨i, hi⟩ (by simp))

end Supplements.Tubes
