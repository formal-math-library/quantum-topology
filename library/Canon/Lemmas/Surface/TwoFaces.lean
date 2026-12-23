/-
An edge that is not a boundary edge of an ideal triangulation without punctures is a side of
two distinct triangles.
-/
import Canon.Lemmas.Surface.CornerCycle

/-!
# Interior edges lie in two distinct triangles

When every ideal vertex of an ideal triangulation is an end of a boundary edge, no triangle is
folded onto itself: an edge that is a side twice is a side of two distinct faces.  So an edge
that is not a boundary edge is a side of two distinct faces.
-/

namespace Surface.IdealTriangulation

variable {F E : Type*} {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- When every ideal vertex is an end of a boundary edge, no face is folded: an edge that is a
side at two different places is a side of two distinct faces. -/
theorem ne_of_side_eq_of_isBoundaryVertex (hT : ∀ v : T.Vertex, T.IsBoundaryVertex v)
    {f g : F} {k l : Fin 3} (hne : (f, k) ≠ (g, l)) (h : T.side f k = T.side g l) : f ≠ g := by
  rintro rfl
  have hkl : k ≠ l := fun hkl => hne (by rw [hkl])
  have key : ∀ m : Fin 3, T.side f m = T.side f (m + 2) → False := by
    intro m hm
    refine T.not_transGen_cornerGlued_self (p := (f, m)) (hT _)
      (Relation.TransGen.single ⟨?_, hm⟩)
    intro hmm
    have : m = m + 2 := (Prod.mk.inj hmm).2
    revert this
    fin_cases m <;> decide
  have hcases : l = k + 2 ∨ k = l + 2 := by
    revert hkl
    fin_cases k <;> fin_cases l <;> decide
  rcases hcases with rfl | rfl
  · exact key k h
  · exact key l h.symm

/-- When every ideal vertex is an end of a boundary edge, an edge that is not a boundary edge is
a side of two distinct faces. -/
theorem exists_ne_side_eq_of_not_isBoundaryEdge (hT : ∀ v : T.Vertex, T.IsBoundaryVertex v)
    {e : E} (he : ¬ T.IsBoundaryEdge e) :
    ∃ f g : F, ∃ k l : Fin 3, f ≠ g ∧ T.side f k = e ∧ T.side g l = e := by
  obtain ⟨f, k, hfk⟩ := T.side_surjective e
  have : ∃ q : F × Fin 3, T.side q.1 q.2 = e ∧ q ≠ (f, k) := by
    by_contra hcon
    push Not at hcon
    exact he ⟨(f, k), hfk, fun q hq => hcon q hq⟩
  obtain ⟨⟨g, l⟩, hgl, hne⟩ := this
  exact ⟨f, g, k, l,
    T.ne_of_side_eq_of_isBoundaryVertex hT (Ne.symm hne) (hfk.trans hgl.symm), hfk, hgl⟩

end Surface.IdealTriangulation
