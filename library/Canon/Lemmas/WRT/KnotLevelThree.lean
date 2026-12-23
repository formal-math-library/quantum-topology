/-
The invariant of Reshetikhin and Turaev of a framed knot at level 3.
-/
import Canon.WRT.LinkSum
import Canon.WRT.LinkValue
import Canon.Lemmas.WRT.LevelThree
import Canon.Lemmas.WRT.LinkSum
import Canon.Lemmas.WRT.LinkValue
import Canon.Lemmas.Diagram.FramedUnlink

/-!
# Level 3 on framed knots

At level `3` the coloured bracket of a framed diagram of a framed knot, and the number that the
surgery formula gives on it, depend only on the framed knot
(`Canon.Lemmas.WRT.LevelThree`).  Hence at level `3` a framed knot in the 3-sphere has exactly one
sum `I(L)` and exactly one value `τ(L)`, read off any of its framed diagrams.

## Main results

* `WRT.IsLinkSum.eq_of_three`, `WRT.isLinkSum_three_iff`: the sum of a framed knot at level `3`.
* `WRT.IsLinkValue.eq_of_three`, `WRT.isLinkValue_three_iff`: its value of `τ`.
* `WRT.isLinkSum_three_unknot_iff`: at level `3` the unknot with framing `p` has the sum
  `1 + (A² + A⁻²)² (-A³)^p` and no other.
-/

open scoped Manifold ContDiff
open Metric

namespace WRT

open Diagram

variable {A : ℂˣ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {s s' t t' : ℂ}

/-- At level `3` a framed knot in the 3-sphere has only one sum. -/
theorem IsLinkSum.eq_of_three (h : IsLinkSum 3 A L s) (h' : IsLinkSum 3 A L s') : s = s' := by
  obtain ⟨-, D, o, f, hD, rfl⟩ := h
  obtain ⟨-, D', o', f', hD', rfl⟩ := h'
  exact colouredSum_three_eq_of_isFramedDiagramOfSphere A hD hD'

/-- At level `3` the sum of a framed knot in the 3-sphere is the coloured bracket of any of its
framed diagrams. -/
theorem isLinkSum_three_iff {D : PD} {o : D.Orientation} {f : D.Component → ℤ}
    (hD : D.IsFramedDiagramOfSphere o f L) :
    IsLinkSum 3 A L s ↔ s = colouredSum A (Finset.range 2) D o f :=
  ⟨fun h => h.eq_of_three (isLinkSum_of_isFramedDiagramOfSphere hD (by norm_num)),
    fun h => h ▸ isLinkSum_of_isFramedDiagramOfSphere hD (by norm_num)⟩

/-- At level `3` a framed knot in the 3-sphere has only one value of the invariant `τ`. -/
theorem IsLinkValue.eq_of_three (h : IsLinkValue 3 A L t) (h' : IsLinkValue 3 A L t') :
    t = t' := by
  obtain ⟨D, o, f, hD, rfl⟩ := (isLinkValue_iff_of_two_le (by norm_num)).1 h
  obtain ⟨D', o', f', hD', rfl⟩ := (isLinkValue_iff_of_two_le (by norm_num)).1 h'
  exact diagramInvariant_three_eq_of_isFramedDiagramOfSphere A hD hD'

/-- At level `3` the value of the invariant `τ` of a framed knot in the 3-sphere is the number
given by the surgery formula on any of its framed diagrams. -/
theorem isLinkValue_three_iff {D : PD} {o : D.Orientation} {f : D.Component → ℤ}
    (hD : D.IsFramedDiagramOfSphere o f L) :
    IsLinkValue 3 A L t ↔ t = diagramInvariant A 3 D o f :=
  ⟨fun h => h.eq_of_three (isLinkValue_of_isFramedDiagramOfSphere hD (by norm_num)),
    fun h => h ▸ isLinkValue_of_isFramedDiagramOfSphere hD (by norm_num)⟩

/-- At level `3` the unknot with framing `p` has the sum `1 + (A² + A⁻²)² (-A³)^p`, and no
other. -/
theorem isLinkSum_three_unknot_iff (A : ℂˣ) (p : ℤ) (s : ℂ) :
    IsLinkSum 3 A
        (⟨(Knot.unlink 1).toSphere, fun _ => p⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) s ↔
      s = 1 + ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 * (((-A ^ 3) ^ p : ℂˣ) : ℂ) := by
  let D : PD := ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 1⟩
  let o : D.Orientation :=
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩
  have hD := PD.isFramedDiagramOfSphere_unknot p o
  obtain ⟨u⟩ := hD.nonempty_unique
  rw [isLinkSum_three_iff hD, colouredSum_three_of_unique,
    LinkPoly.jonesAt_of_crossingless _ D o rfl]
  have hl : D.loops - 1 = 0 := rfl
  rw [hl, pow_zero, mul_one]
  constructor <;> intro h <;> rw [h] <;> ring

end WRT
