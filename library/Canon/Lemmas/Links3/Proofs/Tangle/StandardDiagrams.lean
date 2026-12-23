import Canon.Lemmas.Links3.Proofs.Tangle.SlicedTangle
import Canon.Other.Proofs.Lemmas.Knot.BottomTangleExamples
import Canon.Published3.Tangle.StandardDiagrams

/-!
# Small sliced diagrams

The sliced diagrams of `Canon.BottomTangleExamples` are, under the correspondence
`Published3.Links.slicedTangleEquiv`, the official small diagrams without colours: the circle, the
circle with a curl and the trivial bottom tangle with two components are the same slice by slice.
The Hopf link is drawn there as two clasped circles side by side and here as the closure of two
strands that cross twice; a planar isotopy leads from one diagram to the other.

## Main results

* `Published3.Links.StandardDiagrams.slicedTangleEquiv_kink`: the circle with a curl.
* `Published3.Links.StandardDiagrams.regularIsotopic_hopfLink`: the Hopf link.
-/

open Diagram.Layered

namespace Published3.Links.StandardDiagrams

/-- **The row of ends of a bottom tangle** is the official row for components of one colour. -/
theorem bottomLine_eq (n : ℕ) :
    Canon.BottomTangleExamples.bottomLine n = bottomEnds (List.replicate n ()) := by
  rw [Canon.BottomTangleExamples.bottomLine, bottomEnds, List.flatMap_def, List.map_replicate]

/-- **The circle** is the official one; its left side runs upwards when the flag is true. -/
theorem slicedTangleEquiv_circle (up : Bool) :
    slicedTangleEquiv (Canon.BottomTangleExamples.circle up) = SlicedTangle.circle ((), up) :=
  rfl

/-- **The kink** is the official circle with a curl that runs clockwise. -/
theorem slicedTangleEquiv_kink (o : Bool) :
    slicedTangleEquiv (Canon.BottomTangleExamples.kink o) =
      SlicedTangle.curledCircle ((), true) o :=
  rfl

/-- **The anticlockwise kink** is the official circle with a curl that runs anticlockwise. -/
theorem slicedTangleEquiv_anticlockwiseKink (o : Bool) :
    slicedTangleEquiv (Canon.BottomTangleExamples.anticlockwiseKink o) =
      SlicedTangle.curledCircle ((), false) o :=
  rfl

/-- **Two arches** side by side are the official trivial bottom tangle with two components. -/
theorem slicedTangleEquiv_twoArches :
    slicedTangleEquiv Canon.BottomTangleExamples.twoArches = SlicedTangle.trivialBottom [(), ()] :=
  rfl

open Piece in
/-- **The Hopf link**: a planar isotopy leads from the two clasped circles to the official diagram,
the closure of two downward strands that cross twice.  The second circle is born outside the first
one, and its left leg crosses the left leg of the first circle instead of the right one. -/
theorem regularIsotopic_hopfLink :
    RegularIsotopic (slicedTangleEquiv Canon.BottomTangleExamples.hopfLink)
      (SlicedTangle.hopfLink ((), false) ((), false) false) := by
  let F : TangleEnd Unit := ((), false)
  let T : TangleEnd Unit := ((), true)
  let D₁ : SlicedTangle (fun k : CouponName (Canon.SlicedTangle.NoCoupon Unit) => k.1)
      (fun k => k.2.1) [] [] :=
    ⟨[([], cup F, []), ([], cup F, [F, T]), ([F], cross T F true, [T]), ([F], cross F T true, [T]),
      ([], cap T, [F, T]), ([], cap T, [])], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let D₂ : SlicedTangle (fun k : CouponName (Canon.SlicedTangle.NoCoupon Unit) => k.1)
      (fun k => k.2.1) [] [] :=
    ⟨[([], cup F, []), ([F], cup F, [T]), ([], cross F F false, [T, T]),
      ([F], cross F T true, [T]), ([], cap T, [F, T]), ([], cap T, [])],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h₁ : RegularIsotopic (slicedTangleEquiv Canon.BottomTangleExamples.hopfLink) D₁ :=
    .rel _ _ ⟨[], D₁.1.drop 2, _, _, [], [], .inl ⟨cup F, cup F, [], rfl, rfl⟩, rfl, rfl⟩
  have h₂ : RegularIsotopic D₂ D₁ :=
    .rel _ _ ⟨[([], cup F, [])], D₁.1.drop 3, _, _, [], [T],
      .inr (.inr (.inr (.inr (.inl ⟨F, F, false, rfl, rfl⟩)))), rfl, rfl⟩
  have h₃ : RegularIsotopic D₂ (SlicedTangle.hopfLink F F false) :=
    .rel _ _ ⟨D₂.1.take 3, [([], cap T, [])], _, _, [], [T],
      .inr (.inr (.inr (.inl ⟨F, T, true, rfl, rfl⟩))), rfl, rfl⟩
  exact (h₁.trans _ _ _ (h₂.symm _ _)).trans _ _ _ h₃

end Published3.Links.StandardDiagrams
