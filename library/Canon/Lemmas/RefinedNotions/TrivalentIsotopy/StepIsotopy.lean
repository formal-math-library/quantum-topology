/-
Isotopic numbered pictures have isotopic Gauss diagrams.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.GaussMeets
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.NumberedPicture
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.PlanarSteps

/-!
# The Gauss diagrams of isotopic pictures

An isotopy of sliced pictures of trivalent tangles is a sequence of moves. Each of them is a
Reidemeister move of the Gauss diagram or does not change the diagram in the plane.

## Main results

* `RefinedNotions.TrivalentIsotopy.IsNumbered.isotopic_gauss`: isotopic numbered pictures have isotopic
  Gauss diagrams.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.SKTG Published3 Diagram.Layered

variable {t : List (TangleEnd Label)} {w w' : Picture [] t}

/-- **One move of a numbered picture** is an isotopy of its Gauss diagram. -/
theorem isotopic_gauss_of_localStep (ht : t.length = 1 ∨ t.length = 2) (hw : IsNumbered w)
    (hw' : IsNumbered w') (hlen : (gauss w').loops.length = (gauss w).loops.length)
    (h : LocalStep (IsotopyMove Vertex.bot Vertex.top) w.1 w'.1) :
    Isotopic (gauss w) (gauss w') := by
  have hr : IsRewritten (gauss w) (gauss w') → Isotopic (gauss w) (gauss w') := fun h =>
    (h.isotopic (hw.isDiagram ht)).2
  obtain ⟨B, C, M, M', p, q, h, e, e'⟩ := h
  have hs : IsCouponSlide Vertex.bot Vertex.top M M' → Isotopic (gauss w) (gauss w') := by
    rintro ⟨z, k, o, rfl, rfl⟩
    exact (isotopic_slide ht hw' hw hlen.symm e' e).symm _ _
  obtain (⟨h, -⟩ | h) | h | ⟨k, rfl, rfl⟩ := h
  · obtain ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
      ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | h := h
    · exact hr (isRewritten_interchange hw hw' hlen e e')
    · exact hr (isRewritten_zigzag hw hw' hlen (.inl e) e')
    · exact hr (isRewritten_zigzag hw hw' hlen (.inr e) e')
    · exact hr (isRewritten_slide_cap hw hw' hlen e e')
    · exact hr (isRewritten_slide_cup hw hw' hlen e e')
    · exact isotopic_bigon ht hw hw' hlen e (by rwa [List.map_nil, List.append_nil] at e')
    · exact isotopic_triangle ht hw hw' hlen e e'
    · exact hs h
  · exact isotopic_curl ht hw hw' hlen h e e'
  · exact hs h
  · exact hr (isRewritten_turned hw hw' hlen e e')

/-- **Isotopic pictures have isotopic Gauss diagrams.** -/
theorem IsNumbered.isotopic_gauss (ht : IsEnds t) (hw : IsNumbered w) (h : w.Isotopic w') :
    IsNumbered w' ∧ Isotopic (gauss w) (gauss w') := by
  refine ⟨hw.of_isotopic ht.2 h, ?_⟩
  induction h with
  | rel w w' h =>
    have h' : w.Isotopic w' := .rel _ _ h
    exact isotopic_gauss_of_localStep ht.1 hw (hw.of_isotopic ht.2 h')
      (by rw [length_loops_gauss, length_loops_gauss, length_read_eq h']) h
  | refl => exact .refl _
  | symm w w' h ih => exact (ih (hw.of_isotopic ht.2 (Relation.EqvGen.symm _ _ h))).symm _ _
  | trans w w' w'' h h' ih ih' => exact (ih hw).trans _ _ _ (ih' (hw.of_isotopic ht.2 h))

end RefinedNotions.TrivalentIsotopy
