/-
The cobordisms dug from a class of framed tangles.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.CircleReversal
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Existence
import Canon.Lemmas.StatementNotions.FrontSurgery.Presents
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnExists

/-!
# Cobordisms dug from a class of framed tangles

Surgery on the circles of a framed tangle and digging along its arcs give a class of cobordisms.
A diagram of a Kirby tangle presents what is dug from the classes of framed tangles that it draws.

## Main definitions and results

* `StatementNotions.DugClass F x`: the class `x` is dug from members of the class `F`.
* `StatementNotions.presentsCobordism_iff`: diagrams present what is dug from the classes they draw.
-/

open TangleB FiniteTypeFoundations Kirby

namespace StatementNotions

/-- Surgery on the circles of a member of the class `F` of framed tangles and digging along its
arcs give the class `x` of cobordisms. -/
def DugClass {g f : ℕ} {v w : FT} (F : v ⟶ w) (x : CobordismClass g f) : Prop :=
  ∃ (k : ℕ) (S : FramedTangleB (g + f) k) (B : BottomTopTangle g f) (M : Cobordism g f),
    FT.IsMember F S ∧ IsSurgeryOn S B ∧ IsDugFrom M B ∧ CobordismClass.mk M = x

/-- A diagram presents what is dug from the framed tangles it draws without its dots. -/
theorem presentsCobordism_iff {s t : ℕ} {D : KirbyDiagram (2 * s) (2 * t)}
    {x : CobordismClass t s} :
    PresentsCobordism D x ↔ ∃ (v w : FT) (F : v ⟶ w), DrawsClass D F ∧ DugClass F x := by
  refine presentsCobordism_iff_surgery.trans ⟨?_, ?_⟩
  · rintro ⟨c, m, K, S, B, M, hD, hS, hB, h⟩
    obtain ⟨v, w, F, F', hF, hs, hK⟩ := hD.exists_drawsClass
    obtain ⟨r, hr⟩ := hs.symm.exists_isClassOf_reverse_circles (hK.of_freeEndIsotopic hS)
    exact ⟨v, w, F, hF, _, _, B, M, hr, hB.reverse_circles r, h⟩
  · rintro ⟨v, w, F, hF, k, S, B, M, hS, hB⟩
    obtain ⟨a, c, m, K, hD, -, hK⟩ := hF.exists_draws
    obtain ⟨rfl, rfl⟩ := FramedHom.IsClassOf.components hK hS
    exact ⟨c, m, K, S, B, M, hD, FramedHom.IsClassOf.freeEndIsotopic hK hS, hB⟩

/-- The signs at the ends of a class of framed tangles that can be dug are `+-` at every pair. -/
theorem DugClass.signs_eq {g f : ℕ} {v w : FT} {F : v ⟶ w} {x : CobordismClass g f}
    (hx : DugClass F x) : v = FT.of (List.replicate f [true, false]).flatten ∧
      w = FT.of (List.replicate g [true, false]).flatten := by
  obtain ⟨k, S, B, M, hF, hS, -⟩ := hx
  obtain ⟨ht, hb⟩ := boundary_signs_of_isSurgeryPresentation hS
  exact ⟨hF.1.1.symm.trans hb, hF.1.2.symm.trans ht⟩

end StatementNotions
