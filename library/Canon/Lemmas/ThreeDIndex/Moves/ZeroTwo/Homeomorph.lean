/-
The homeomorphism of a 0–2 move.
-/
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Crushing
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.EdgePressing
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.FacePressing
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.ReversedEdge

/-!
# A 0–2 move does not change the space

## Main results

* `SpineCalculus.Pillow.exists_homeomorph_crushesTo`: the homeomorphism of a 0–2 move, for which the
  triangulation after the move crushes to the one before it.
* `TuraevViro.GluedTetrahedra.ZeroTwoMove.exists_homeomorph_pressing`: the same with the crushing
  written out.
-/

open TuraevViro TuraevViro.GluedTetrahedra
open scoped unitInterval

namespace SpineCalculus.Pillow

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}
  {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T')
include m

/-- **A 0–2 move does not change the space**: there is a homeomorphism under which the
triangulation after the move crushes to the one before it.  No edge may be glued to itself with its
ends exchanged. -/
theorem exists_homeomorph_crushesTo (hT : ∀ t a, T.ideal t a)
    (hrev : ∀ t b c, b ≠ c → ¬Relation.EqvGen T'.DirectedEdgeStep (t, b, c) (t, c, b)) :
    ∃ f : M ≃ₜ M', CrushesTo (transport T' f.symm) T fun t => (m.keep t).1 := by
  obtain ⟨C, hC, hCc, hCf, hCi⟩ := exists_face_pressing m (ideal_target m hT)
  obtain ⟨A, hA, hAc, hAf⟩ := exists_edge_pressing m (ideal_target m hT) hrev
  exact exists_crushesTo_of_pressings m hT hC hCc hCf hCi hA hAc hAf

end SpineCalculus.Pillow

/-- **A 0–2 move of an ideal triangulation does not change the space**: there is a homeomorphism `f`
that is the inclusion of the old tetrahedra up to a deformation `F` of the new space.  The
deformation runs through homeomorphisms until, at its end, it presses the two new tetrahedra flat. -/
theorem TuraevViro.GluedTetrahedra.ZeroTwoMove.exists_homeomorph_pressing {M M' : Type*}
    [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M} {T' : GluedTetrahedra M'}
    (m : ZeroTwoMove T T') (hT : T.IsIdeal) :
    ∃ (f : M ≃ₜ M') (F : C(I × M', M')), (∀ y, F (0, y) = y) ∧
      (∀ r < 1, IsHomeomorph fun y => F (r, y)) ∧ ∀ t x hx hx',
        F (1, T'.tetrahedronMap (m.keep t).1 ⟨x, hx'⟩) = f (T.tetrahedronMap t ⟨x, hx⟩) := by
  obtain ⟨f, F, h0, hF, h1⟩ := SpineCalculus.Pillow.exists_homeomorph_crushesTo m hT.1
    fun t b c h e => m.not_hasReversedEdge hT.2 ⟨t, b, c, h, e⟩
  exact ⟨f, ⟨fun p => f (F (p.1, f.symm p.2)), by fun_prop⟩, fun y => by simp [h0],
    fun r hr => f.isHomeomorph.comp ((hF r hr).comp f.symm.isHomeomorph),
    fun t x hx hx' => congrArg f (h1 t ⟨x, hx⟩ ⟨x, hx'⟩ rfl)⟩
