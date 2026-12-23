/-
A Kirby tangle presents one class of cobordisms.
-/
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnClasses
import Canon.Lemmas.StatementNotions.RelativeCobordism.DugClass
import Canon.Lemmas.StatementNotions.Tubes.EvidentDig
import Canon.Lemmas.StatementNotions.Tubes.Unique

/-!
# The class presented by a Kirby tangle

One class of cobordisms is dug from a class of framed tangles, as surgery on isotopic framed tangles
has one result.  Framed tangles that one Kirby tangle draws and that can be dug have the same
directions at their ends, so they agree once some closed components are reversed.

## Main results

* `StatementNotions.DugClass.unique`: one class is dug from a class of framed tangles.
* `StatementNotions.PresentsCobordism.unique`: a Kirby tangle presents at most one class.
-/

open TangleB FiniteTypeFoundations Kirby

namespace StatementNotions

variable {g f : ℕ} {v w : FT} {F : v ⟶ w} {x y : CobordismClass g f}

/-- A cobordism is dug from a tangle just when it is so evidently. -/
theorem isDugFrom_iff_isEvidentDig {M : Cobordism g f} {B : BottomTopTangle g f} :
    IsDugFrom M B ↔ ∃ j, Tubes.IsEvidentDig B M j :=
  exists_congr fun _ => Tubes.isEvidentDig_iff.symm

/-- **One class is dug from a class of framed tangles.** -/
theorem DugClass.unique (hx : DugClass F x) (hy : DugClass F y) : x = y := by
  obtain ⟨k, S, B, M, hF, hS, hM, rfl⟩ := hx
  obtain ⟨k', S', B', M', hF', hS', hM', rfl⟩ := hy
  obtain ⟨-, rfl⟩ := hF.components hF'
  obtain ⟨E, hE, hEt⟩ := Tubes.exists_homeomorph_of_isSurgeryOn (hF.freeEndIsotopic hF') hS hS'
  obtain ⟨j, hj⟩ := isDugFrom_iff_isEvidentDig.1 hM
  obtain ⟨j', hj'⟩ := isDugFrom_iff_isEvidentDig.1 hM'
  exact Quot.sound (hj.equivalent hj' E hE hEt)

/-- **A Kirby tangle presents at most one class of cobordisms.** -/
theorem PresentsCobordism.unique {s t : ℕ} {D : KirbyDiagram (2 * s) (2 * t)}
    {x y : CobordismClass t s} (hx : PresentsCobordism D x) (hy : PresentsCobordism D y) :
    x = y := by
  obtain ⟨v, w, F, hF, hx⟩ := presentsCobordism_iff.1 hx
  obtain ⟨v', w', F', hF', hy⟩ := presentsCobordism_iff.1 hy
  obtain ⟨rfl, rfl⟩ := hx.signs_eq
  obtain ⟨rfl, rfl⟩ := hy.signs_eq
  obtain ⟨k, S, B, M, hS, hB, hM⟩ := hx
  obtain ⟨r, hr⟩ := hF.exists_isMember_reverse hF' hS
  exact DugClass.unique ⟨k, _, B, M, hr, hB.reverse_circles r, hM⟩ hy

end StatementNotions
