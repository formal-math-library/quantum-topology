/-
Two linked circles as two round circles in overlapping boxes.
-/
import Canon.Lemmas.TangleSkeleton.Reparam
import Canon.Lemmas.TangleSkeleton.Ends

/-!
# Two linked circles in overlapping boxes

The Hopf link, made half as large and moved by `(1, 0, 3 / 2)`, lies in the box of width `4`
and height `4`.  Its first circle is the circle of a tangle of height `1`, raised by `1`; its
second circle is the circle of a tangle of height `3`.  The two boxes overlap when the first is
raised by its own height, and this is how two round circles can be linked; stacked, the first
would be raised by `3` and lie above the second.

## Main definitions

* `Tangle.hopfTall`: the two linked circles in the box of height `4`.
* `Tangle.hopfUpper`, `Tangle.hopfLower`: its horizontal circle in a box of height `1`, lowered
  by `1`, and its vertical circle in a box of height `3`.

## Main statements

* `Tangle.orientedImage_hopfTall`: the oriented image of the two linked circles is that of the
  lower circle together with that of the upper circle raised by `1`.
* `Tangle.sum_linkingIntegral_hopfTall`: their total linking is `-8π`.
-/

open Set Real
open scoped Manifold

namespace Tangle

/-- The Hopf link, made half as large and moved by `(1, 0, 3 / 2)`, lies in the open box of
width `4` and height `4`. -/
theorem homothety_hopfLink_mem_tall (i : Fin 2) (t : ℝ) :
    Knot.hopfLink.homothety (1 / 2) (by norm_num) !₂[1, 0, 3 / 2] i t ∈
      tangleBoxInterior 4 4 := by
  have h1 := Real.neg_one_le_cos t
  have h2 := Real.cos_le_one t
  have h3 := Real.neg_one_le_sin t
  have h4 := Real.sin_le_one t
  fin_cases i <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp [Knot.hopfLink, Knot.hopfCurve] <;> linarith

/-- The horizontal circle of the Hopf link, made half as large and moved by `(1, 0, 1 / 2)`,
lies in the open box of width `4` and height `1`. -/
theorem homothety_hopfLink_zero_mem (i : Fin 1) (t : ℝ) :
    (Knot.hopfLink.component 0).homothety (1 / 2) (by norm_num) !₂[1, 0, 1 / 2] i t ∈
      tangleBoxInterior 4 1 := by
  have h1 := Real.neg_one_le_cos t
  have h2 := Real.cos_le_one t
  have h3 := Real.neg_one_le_sin t
  have h4 := Real.sin_le_one t
  show (1 / 2 : ℝ) • Knot.hopfLink 0 t + !₂[1, 0, 1 / 2] ∈ tangleBoxInterior 4 1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [Knot.hopfLink, Knot.hopfCurve] <;> linarith

/-- The vertical circle of the Hopf link, made half as large and moved by `(1, 0, 3 / 2)`, lies
in the open box of width `4` and height `3`. -/
theorem homothety_hopfLink_one_mem (i : Fin 1) (t : ℝ) :
    (Knot.hopfLink.component 1).homothety (1 / 2) (by norm_num) !₂[1, 0, 3 / 2] i t ∈
      tangleBoxInterior 4 3 := by
  have h1 := Real.neg_one_le_cos t
  have h2 := Real.cos_le_one t
  have h3 := Real.neg_one_le_sin t
  have h4 := Real.sin_le_one t
  show (1 / 2 : ℝ) • Knot.hopfLink 1 t + !₂[1, 0, 3 / 2] ∈ tangleBoxInterior 4 3
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [Knot.hopfLink, Knot.hopfCurve] <;> linarith

/-- Two linked circles in the box of width `4` and height `4`: the circle with centre
`(1, 0, 3 / 2)` and radius `1 / 2` in the plane `z = 3 / 2` and the circle with centre
`(3 / 2, 0, 3 / 2)` and radius `1 / 2` in the plane `y = 0`. -/
noncomputable def hopfTall : Tangle (TangleSkeleton.ofCircles 2) :=
  ofLink 4 4 (by norm_num) (by norm_num) _ homothety_hopfLink_mem_tall

/-- One round circle in the box of width `4` and height `1`: the circle with centre
`(1, 0, 1 / 2)` and radius `1 / 2` in the plane `z = 1 / 2`. -/
noncomputable def hopfUpper : Tangle (TangleSkeleton.ofCircles 1) :=
  ofLink 4 1 (by norm_num) (by norm_num) _ homothety_hopfLink_zero_mem

/-- One round circle in the box of width `4` and height `3`: the circle with centre
`(3 / 2, 0, 3 / 2)` and radius `1 / 2` in the plane `y = 0`. -/
noncomputable def hopfLower : Tangle (TangleSkeleton.ofCircles 1) :=
  ofLink 4 3 (by norm_num) (by norm_num) _ homothety_hopfLink_one_mem

/-- The two linked circles of `hopfTall` are the circle of `hopfUpper`, raised by the height
`1` of its own box, and the circle of `hopfLower`, with their directions. -/
theorem orientedImage_hopfTall :
    hopfTall.orientedImage = (fun q => (q.1 + !₂[0, 0, hopfUpper.height], q.2)) ''
      hopfUpper.orientedImage ∪ hopfLower.orientedImage := by
  have hv : (!₂[1, 0, 1 / 2] : EuclideanSpace ℝ (Fin 3)) + !₂[0, 0, 1] = !₂[1, 0, 3 / 2] := by
    ext i
    fin_cases i <;> norm_num
  have e0 : ∀ t, unitTangent (fun t =>
      Knot.hopfLink.homothety (1 / 2) (by norm_num) !₂[1, 0, 3 / 2] 0 t) t =
      ((unitTangent (fun t => (Knot.hopfLink.component 0).homothety (1 / 2) (by norm_num)
        !₂[1, 0, 1 / 2] 0 t) t).1 + !₂[0, 0, 1],
      (unitTangent (fun t => (Knot.hopfLink.component 0).homothety (1 / 2) (by norm_num)
        !₂[1, 0, 1 / 2] 0 t) t).2) := by
    intro t
    rw [← unitTangent_add_const]
    refine congrArg (fun c => unitTangent c t) (funext fun s => ?_)
    show (1 / 2 : ℝ) • Knot.hopfLink 0 s + !₂[1, 0, 3 / 2] =
      (1 / 2 : ℝ) • Knot.hopfLink 0 s + !₂[1, 0, 1 / 2] + !₂[0, 0, 1]
    rw [add_assoc, hv]
  show (ofLink 4 4 _ _ _ homothety_hopfLink_mem_tall).orientedImage =
    (fun q => (q.1 + !₂[0, 0, (1 : ℝ)], q.2)) ''
      (ofLink 4 1 _ _ _ homothety_hopfLink_zero_mem).orientedImage ∪
      (ofLink 4 3 _ _ _ homothety_hopfLink_one_mem).orientedImage
  rw [orientedImage_ofLink, orientedImage_ofLink, orientedImage_ofLink]
  ext q
  constructor
  · intro hq
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
    fin_cases i
    · exact Or.inl ⟨_, mem_iUnion.2 ⟨0, t, rfl⟩, (e0 t).symm⟩
    · exact Or.inr (mem_iUnion.2 ⟨0, t, rfl⟩)
  · rintro (⟨p, hp, rfl⟩ | hq)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact mem_iUnion.2 ⟨0, t, e0 t⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact mem_iUnion.2 ⟨1, t, rfl⟩

/-- The two linked circles of `hopfTall` have the total linking `-8π`. -/
theorem sum_linkingIntegral_hopfTall :
    (∑ i, ∑ j, if i = j then 0 else
      Knot.linkingIntegral (hopfTall.circleLink i) (hopfTall.circleLink j)) = -(8 * π) := by
  refine sum_linkingIntegral_of_isotopic_hopfLink ?_
  rw [hopfTall, circleLink_ofLink]
  exact Knot.hopfLink.homothety_isotopic (by norm_num) _

/-- A tangle of one circle has the total linking `0`: it has no pair of distinct circles. -/
theorem sum_linkingIntegral_ofCircles_one (T : Tangle (TangleSkeleton.ofCircles 1)) :
    (∑ i, ∑ j, if i = j then 0 else
      Knot.linkingIntegral (T.circleLink i) (T.circleLink j)) = 0 := by
  show (∑ i : Fin 1, ∑ j : Fin 1, if i = j then (0 : ℝ) else
    Knot.linkingIntegral (T.circleLink i) (T.circleLink j)) = 0
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    if_pos (Subsingleton.elim i j)

end Tangle
