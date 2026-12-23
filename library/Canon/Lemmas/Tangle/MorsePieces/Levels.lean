/-
The heights of the points of the arcs of a tangle.
-/
import Canon.Kontsevich.StringLink
import Canon.Lemmas.Tangle.Morse
import Canon.Lemmas.Tangle.MorsePieces.Real

/-!
# The heights of the points of a tangle

A point of the arcs of a tangle is given by the number `i` of its arc and its parameter `s` in
`[0, 1]`.  This file collects the first facts about the height `T.arcHeight i s` and the complex
coordinate `stringLinkIntegral.planar T i s` of such a point.

## Main results

* `TangleB.arcHeight_mem_Ioo`, `TangleB.arcHeight_mem_Icc`, `TangleB.mem_Ioo_of_arcHeight_mem_Ioo`:
  the interior points of the arcs are the points strictly between the bottom and the top of the
  box.
* `TangleB.planar_ne_of_arcHeight_eq`: different points at one height are at different positions.
-/

open Set Filter
open scoped ContDiff Topology

namespace TangleB

open Kontsevich

variable {a c : ℕ}

/-- The interior points of an arc of a tangle lie strictly between the bottom and the top of the
box. -/
theorem arcHeight_mem_Ioo (T : TangleB a c) (i : Fin a) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    T.arcHeight i s ∈ Ioo 0 T.height :=
  ⟨(T.arc_mem_openBox i s hs).2.2.2.2.1, (T.arc_mem_openBox i s hs).2.2.2.2.2⟩

/-- The start of an arc of a tangle lies on the bottom or on the top of the box. -/
theorem arcHeight_zero (T : TangleB a c) (i : Fin a) :
    T.arcHeight i 0 = 0 ∨ T.arcHeight i 0 = T.height :=
  (T.arc_zero_mem i).2.2.2

/-- The end of an arc of a tangle lies on the bottom or on the top of the box. -/
theorem arcHeight_one (T : TangleB a c) (i : Fin a) :
    T.arcHeight i 1 = 0 ∨ T.arcHeight i 1 = T.height :=
  (T.arc_one_mem i).2.2.2

/-- The points of an arc of a tangle lie between the bottom and the top of the box. -/
theorem arcHeight_mem_Icc (T : TangleB a c) (i : Fin a) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    T.arcHeight i s ∈ Icc 0 T.height := by
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · rw [← h0]
    rcases T.arcHeight_zero i with h | h <;> rw [h]
    · exact ⟨le_rfl, T.height_pos.le⟩
    · exact ⟨T.height_pos.le, le_rfl⟩
  · rcases eq_or_lt_of_le hs.2 with h1 | h1
    · rw [h1]
      rcases T.arcHeight_one i with h | h <;> rw [h]
      · exact ⟨le_rfl, T.height_pos.le⟩
      · exact ⟨T.height_pos.le, le_rfl⟩
    · exact Ioo_subset_Icc_self (T.arcHeight_mem_Ioo i ⟨h0, h1⟩)

/-- A point of an arc of a tangle strictly between the bottom and the top of the box is not an
end of the arc. -/
theorem mem_Ioo_of_arcHeight_mem_Ioo (T : TangleB a c) (i : Fin a) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : T.arcHeight i s ∈ Ioo 0 T.height) : s ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨lt_of_le_of_ne hs.1 fun h0 => ?_, lt_of_le_of_ne hs.2 fun h1 => ?_⟩
  · rw [← h0] at ht
    rcases T.arcHeight_zero i with h | h <;> rw [h] at ht
    · exact lt_irrefl _ ht.1
    · exact lt_irrefl _ ht.2
  · rw [h1] at ht
    rcases T.arcHeight_one i with h | h <;> rw [h] at ht
    · exact lt_irrefl _ ht.1
    · exact lt_irrefl _ ht.2

/-- The complex coordinate along an arc of a tangle is a smooth function of the parameter. -/
theorem contDiff_planar {m : ℕ} (T : TangleB m 0) (i : Fin m) :
    ContDiff ℝ ∞ (stringLinkIntegral.planar T i) :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((T.arc_contDiff i).fst.prodMk (T.arc_contDiff i).snd.fst)

/-- Two points of the arcs of a tangle at the same height and with the same complex coordinate
coincide. -/
theorem eq_of_planar_eq_of_arcHeight_eq {m : ℕ} (T : TangleB m 0) {i i' : Fin m} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (hp : stringLinkIntegral.planar T i s = stringLinkIntegral.planar T i' s')
    (hh : T.arcHeight i s = T.arcHeight i' s') : i = i' ∧ s = s' := by
  refine T.arc_injective i i' s hs s' hs' ?_
  have h1 : (T.arc i s).1 = (T.arc i' s').1 := congrArg Complex.re hp
  have h2 : (T.arc i s).2.1 = (T.arc i' s').2.1 := congrArg Complex.im hp
  exact Prod.ext h1 (Prod.ext h2 hh)

/-- Different points of the arcs of a tangle at one height are at different positions. -/
theorem planar_ne_of_arcHeight_eq {m : ℕ} (T : TangleB m 0) {i i' : Fin m} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (hne : (i, s) ≠ (i', s'))
    (hh : T.arcHeight i s = T.arcHeight i' s') :
    stringLinkIntegral.planar T i s ≠ stringLinkIntegral.planar T i' s' := fun hp =>
  hne (Prod.ext (T.eq_of_planar_eq_of_arcHeight_eq hs hs' hp hh).1
    (T.eq_of_planar_eq_of_arcHeight_eq hs hs' hp hh).2)

end TangleB
