import Canon.Lemmas.Port.Analysis.PeriodicPeaks
import Canon.Lemmas.Port.Knot.CapMoves
import Canon.Lemmas.Port.Knot.Circle
import Mathlib.Analysis.Real.Pi.Bounds
import Canon.Lemmas.Port.Notions.Knot.KnotType
import Canon.Lemmas.Port.Knot.KnotCurve
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Existence of connected sums

Any two knots have a connected sum: one is put in cap normal form, the other in the same form
turned by a half turn, and the two are cut and joined along the plane `x = 0`, where both follow
the round circle. With the round circle as second knot nothing changes, so the unknot is neutral.
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Filter

namespace Port.Knot

open CapMoves

/-- The unknot, in either direction, is isotopic to the round circle. -/
lemma isIsotopic_circle_of_isUnknot {U : Knot} (h : U.1.IsUnknot) :
    U.1.IsIsotopic unknot.1 := by
  obtain ⟨r, hr⟩ := h
  have hU : U.1.numComponents = 1 := U.2
  set i : Fin U.1.numComponents := ⟨0, by omega⟩
  have hi : ∀ j, j = i := fun j => Fin.ext (by omega)
  cases hri : r i
  · have : U.1.reverseComponents r = U.1 := by
      simp only [Link.reverseComponents]
      congr 1
      funext j t
      simp [hi j, hri]
    rwa [this] at hr
  · obtain ⟨e, ψ, g, H⟩ := hr
    refine ((type_eq_iff (K := U) (K' := unknot)).1 (type_eq_of_ambientIsotopy
      (ψ.trans (rotate π)) (g i).flip fun t => ?_))
    have hH := H i (-t)
    simp only [Link.reverseComponents, hri, if_true, neg_neg] at hH
    change (rotate π).toFun 1 (ψ.toFun 1 (U.curve t)) = unknot.curve (-(g i).toFun (-t))
    have hv : ψ.toFun 1 (U.curve t) = unknot.curve ((g i).toFun (-t)) :=
      (congrArg (ψ.toFun 1) (congrFun (U.curve_apply i) t).symm).trans
        (hH.trans (congrFun (unknot.curve_apply (e i)) _))
    rw [hv, rotate_apply, cos_pi, sin_pi, unknot_curve, unknot_curve]
    ext j; fin_cases j <;> simp

end Port.Knot

end
