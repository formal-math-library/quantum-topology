import Canon.Lemmas.Port.Notions.Knot.KnotType

/-!
# A knot through its curve

The image of a knot and the set of its crossings with a plane, in terms of its only component.
-/

noncomputable section

open Set

namespace Port.Knot

lemma image_eq_range (K : Knot) : K.1.image = range K.curve := by
  simp only [Link.image, curve_apply]
  haveI : Nonempty (Fin K.1.numComponents) :=
    Fin.pos_iff_nonempty.1 (by rw [show K.1.numComponents = 1 from K.2]; exact one_pos)
  exact iUnion_const _

end Port.Knot

end
