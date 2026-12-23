import Canon.Lemmas.ThreeDIndex.Homology.Fitted
import Canon.Lemmas.Links3.ThreeDIndex.ArcMatching

/-!
# The matching condition for arcs in two definitions

`TuraevViro.GluedTetrahedra.IsFitted` compares the labels along every side of the triangles that cut
off the vertices of glued tetrahedra. These triangles form a closed surface, and
`Published3.NormalArcs.IsMatchingAt` is the matching condition for numbers at an edge of any such
surface.

* `vertexLinks`: the surface glued from the triangles at the vertices.
* `isFitted_iff`: for arcs without labels the two conditions agree.
-/

open Equiv

namespace Published3.Links.ArcMatching

open TuraevViro GluedTetrahedra Published2

/-- The bijection of the triangles at the vertices `a` and `π a` of two tetrahedra that a bijection
`π` of the vertices of the tetrahedra induces. -/
def linkPerm (a : Fin 4) (π : Perm (Fin 4)) : Perm (Fin 3) :=
  (finSuccAboveEquiv a).trans
    ((π.subtypeEquiv (p := (· ≠ a)) (q := (· ≠ π a)) fun _ => π.injective.ne_iff.symm).trans
      (finSuccAboveEquiv (π a)).symm)

/-- The triangles at two vertices are mapped as the edges that start there. -/
theorem succAbove_linkPerm (a : Fin 4) (π : Perm (Fin 4)) (i : Fin 3) :
    (π a).succAbove (linkPerm a π i) = π (a.succAbove i) :=
  congrArg Subtype.val ((finSuccAboveEquiv (π a)).apply_symm_apply ⟨π (a.succAbove i), _⟩)

/-- The inverse bijection induces the inverse one. -/
theorem linkPerm_symm (a : Fin 4) (π : Perm (Fin 4)) :
    linkPerm (π a) π.symm = (linkPerm a π)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (Equiv.ext fun i => Fin.succAbove_right_injective (p := a) ?_)
  have h := succAbove_linkPerm (π a) π.symm (linkPerm a π i)
  rw [symm_apply_apply] at h
  exact h.trans ((congrArg π.symm (succAbove_linkPerm a π i)).trans (symm_apply_apply _ _))

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The neighbour of a side of the triangle at a vertex lies on the glued face. -/
theorem succAbove_linkPerm_gluingPerm (t : T.Tet) (a : Fin 4) (i : Fin 3) :
    (T.gluingPerm t (a.succAbove i) a).succAbove
        (linkPerm a (T.gluingPerm t (a.succAbove i)) i) =
      (T.neighbourSide t (a.succAbove i)).2 :=
  (succAbove_linkPerm _ _ _).trans (T.gluingPerm_apply_self _ _)

/-- The vertex links of glued tetrahedra. The triangle `(t, a)` cuts off the vertex `a` of the
tetrahedron `t`, and its vertex `i` lies on the edge to the vertex `a.succAbove i`. -/
def vertexLinks : TriangleGluing (T.Tet × Fin 4) where
  partner s :=
    (((T.neighbourSide s.1.1 (s.1.2.succAbove s.2)).1,
      T.gluingPerm s.1.1 (s.1.2.succAbove s.2) s.1.2),
      linkPerm s.1.2 (T.gluingPerm s.1.1 (s.1.2.succAbove s.2)) s.2)
  vertexMap s := linkPerm s.1.2 (T.gluingPerm s.1.1 (s.1.2.succAbove s.2))
  partner_partner s := by
    simp only [succAbove_linkPerm_gluingPerm, neighbourSide_neighbourSide, gluingPerm_neighbourSide,
      linkPerm_symm, symm_apply_apply, Perm.inv_def]
  partner_ne s h := by
    refine T.neighbourSide_ne s.1.1 (s.1.2.succAbove s.2) (Prod.ext (congrArg (·.1.1) h) ?_)
    exact (succAbove_linkPerm_gluingPerm T _ _ _).symm.trans
      (congrArg₂ Fin.succAbove (congrArg (·.1.2) h) (congrArg (·.2) h))
  vertexMap_self _ := rfl
  vertexMap_partner s := by
    simp only [succAbove_linkPerm_gluingPerm, gluingPerm_neighbourSide, linkPerm_symm]

variable {α : Type*}

/-- **Matching arcs.**  The numbers of arcs at the corners of the triangles at the vertices satisfy
the matching condition at every edge of the vertex links exactly when the two triangles at each side
have the same number of crossings with it. -/
theorem isMatchingAt_iff_length (flip : α → α) (L : T.Tet → Fin 4 → Fin 4 → List α) :
    (∀ s, NormalArcs.IsMatchingAt (vertexLinks T)
        (fun c => (L c.1.1 c.1.2 (c.1.2.succAbove c.2)).length) s) ↔
      ∀ t b a c d, a ≠ b → c ≠ b → d ≠ b → a ≠ c → a ≠ d → c ≠ d →
        (fromCorner flip L (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.gluingPerm t b c)
          (T.gluingPerm t b d)).length = (fromCorner flip L t a c d).length := by
  simp only [NormalArcs.isMatchingAt_iff, fromCorner, List.length_append, List.length_map,
    List.length_reverse]
  constructor
  · intro h t b a c d hab hcb hdb hac had hcd
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hab.symm
    obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hac.symm
    obtain ⟨d, rfl⟩ := Fin.exists_succAbove_eq had.symm
    have h1 := h ((t, a), i) c d (fun e => hcb (e ▸ rfl)) (fun e => hdb (e ▸ rfl))
      fun e => hcd (e ▸ rfl)
    rw [← succAbove_linkPerm, ← succAbove_linkPerm]
    exact_mod_cast h1.symm
  · intro h s c d hc hd hcd
    have h1 := h s.1.1 (s.1.2.succAbove s.2) s.1.2 (s.1.2.succAbove c) (s.1.2.succAbove d)
      (Fin.succAbove_ne _ _).symm (Fin.succAbove_right_injective.ne hc)
      (Fin.succAbove_right_injective.ne hd) (Fin.succAbove_ne _ _).symm (Fin.succAbove_ne _ _).symm
      (Fin.succAbove_right_injective.ne hcd)
    rw [← succAbove_linkPerm, ← succAbove_linkPerm] at h1
    exact_mod_cast h1.symm

/-- If lists of labelled arcs fit, then their numbers satisfy the matching condition. -/
theorem _root_.TuraevViro.GluedTetrahedra.IsFitted.isMatchingAt {flip : α → α}
    {L : T.Tet → Fin 4 → Fin 4 → List α} (h : IsFitted flip L) (s : (T.Tet × Fin 4) × Fin 3) :
    NormalArcs.IsMatchingAt (vertexLinks T)
      (fun c => (L c.1.1 c.1.2 (c.1.2.succAbove c.2)).length) s :=
  (isMatchingAt_iff_length T flip L).2
    (fun t b a c d h1 h2 h3 h4 h5 h6 => congrArg List.length (h t b a c d h1 h2 h3 h4 h5 h6)) s

/-- Arcs that all have the same label fit exactly when their numbers satisfy the matching
condition. -/
theorem isFitted_iff [Subsingleton α] (flip : α → α) (L : T.Tet → Fin 4 → Fin 4 → List α) :
    IsFitted flip L ↔
      ∀ s, NormalArcs.IsMatchingAt (vertexLinks T)
        (fun c => (L c.1.1 c.1.2 (c.1.2.succAbove c.2)).length) s := by
  refine ⟨fun h => h.isMatchingAt T, fun h t b a c d h1 h2 h3 h4 h5 h6 => ?_⟩
  exact List.ext_getElem ((isMatchingAt_iff_length T flip L).1 h t b a c d h1 h2 h3 h4 h5 h6)
    fun _ _ _ => Subsingleton.elim _ _

end Published3.Links.ArcMatching
