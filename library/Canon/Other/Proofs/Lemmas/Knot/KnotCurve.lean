import Canon.Other.Proofs.Knot.KnotType

/-!
# A knot through its curve

The image of a knot and the set of its crossings with a plane, in terms of its only component.
-/

noncomputable section

open Set

namespace Canon.Knot

lemma image_eq_range (K : Knot) : K.1.image = range K.curve := by
  simp only [Link.image, curve_apply]
  haveI : Nonempty (Fin K.1.numComponents) :=
    Fin.pos_iff_nonempty.1 (by rw [show K.1.numComponents = 1 from K.2]; exact one_pos)
  exact iUnion_const _

lemma ncard_crossings (K : Knot) :
    {p : Fin K.1.numComponents × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧ K.1.curve p.1 p.2 0 = 0}.ncard =
      {s ∈ Ico (0 : ℝ) 1 | K.curve s 0 = 0}.ncard := by
  haveI : Subsingleton (Fin K.1.numComponents) := by
    rw [show K.1.numComponents = 1 from K.2]; infer_instance
  refine ncard_congr (fun p _ => p.2) (fun p hp => ?_) (fun p q _ _ h => ?_) fun s hs => ?_
  · simpa [curve_apply] using hp
  · exact Prod.ext (Subsingleton.elim _ _) h
  · exact ⟨(⟨0, by rw [show K.1.numComponents = 1 from K.2]; exact one_pos⟩, s),
      by simpa [curve_apply] using hs, rfl⟩

end Canon.Knot

end
