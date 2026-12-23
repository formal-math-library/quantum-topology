/-
The cover glued from the lifted faces of an ideal triangulation is a tree of ideal triangles.
-/
import Canon.Lemmas.FareySet.DualTree
import Canon.Lemmas.Surface.IdealRealization.TreeCover

/-!
# The lifted faces of an ideal triangulation form a tree

Let `label` give an index to the lifts of the edges of an ideal triangulation of a surface, as
pairs of cusps of its universal cover, and let `c0 f` be a lift of every face `f`, such that
every corner of a lifted face is a corner of exactly one translate `g • c0 f`.  The labelling
`FareySet.liftedSide G c0` of the sides of the translates by the pairs of cusps which they span
is then a tree in the sense of `Surface.IsTreeLabelling`: the rank of a lifted face with respect
to a given one is the number of lifted edges that separate them (`FareySet.faceRank`).

## Main statements

* `FareySet.isTreeLabelling_cornerSide`: a family of triangles of cusps that lists every face
  once is a tree.
* `FareySet.isTreeLabelling_liftedSide`: the translates of the chosen lifts of the faces form a
  tree.
-/

namespace FareySet

open IdealTriangulation

section Corner

variable {C : Type*} [CircularOrder C] {ι : Type*} {label : Sym2 C → Option ι} {F : Type*}
  {corner : F → C × C × C}

/-- A family of triangles of cusps that lists every face of a lifted triangulation once is a
tree: pairs with an index have distinct ends and do not cross, a pair crosses finitely many of
them, a pair of distinct cusps without index crosses one, every triangle of the family is a
face, and every corner of a face is a corner of exactly one triangle of the family. -/
theorem isTreeLabelling_cornerSide
    (hdiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
    (hc : ∀ f, IsCorner label (corner f).1 (corner f).2.1 (corner f).2.2)
    (hinj : ∀ (f g : F) (k l : Fin 3), cornerAt (corner f) k = cornerAt (corner g) l → f = g)
    (hsurj : ∀ v x y : C, IsCorner label v x y →
      ∃ (f : F) (k : Fin 3), cornerAt (corner f) k = (v, x, y)) :
    Surface.IsTreeLabelling fun f k => cornerSide (corner f) k := by
  refine ⟨sideLeTwo_cornerSide not_crosses hc hinj, fun f₀ =>
    ⟨faceRank label corner f₀, faceRank_self hc f₀, ?_, ?_, ?_, ?_⟩⟩
  · intro f g k l hne h
    exact (faceRank_adjacent hdiag not_crosses finite_crosses hc hinj f₀ hne h).imp
      And.right And.right
  · intro f g g' k k' l l' h h' hd hd'
    have hne : (f, k) ≠ (g, l) := by
      intro e
      rw [(Prod.mk.inj e).1] at hd
      omega
    have hne' : (f, k') ≠ (g', l') := by
      intro e
      rw [(Prod.mk.inj e).1] at hd'
      omega
    have a1 : TripleOnArc (cornerVertex (corner f) k) (cornerVertex (corner f) (k + 1))
        (corner f₀) := by
      rcases faceRank_adjacent hdiag not_crosses finite_crosses hc hinj f₀ hne h with h1 | h1
      · exact h1.1
      · omega
    have a2 : TripleOnArc (cornerVertex (corner f) k') (cornerVertex (corner f) (k' + 1))
        (corner f₀) := by
      rcases faceRank_adjacent hdiag not_crosses finite_crosses hc hinj f₀ hne' h' with h1 | h1
      · exact h1.1
      · omega
    exact eq_of_tripleOnArc_cornerVertex (hc f).1 (hc f₀).1 a1 a2
  · intro f hf
    have hne : f ≠ f₀ := by
      rintro rfl
      exact hf (faceRank_self hc f)
    exact exists_faceRank_eq_add_one hdiag not_crosses finite_crosses exists_crosses hc hinj hsurj
      hne
  · have key : ∀ f, faceRank label corner f₀ f = 0 → f = f₀ := by
      intro f hf
      by_contra hne
      obtain ⟨g, k, l, -, h⟩ := exists_faceRank_eq_add_one hdiag not_crosses finite_crosses
        exists_crosses hc hinj hsurj hne
      omega
    intro f g hf hg
    rw [key f hf, key g hg]

end Corner

section Lifted

variable {C : Type*} [CircularOrder C] {ι : Type*} {label : Sym2 C → Option ι} {G F : Type*}
  [Group G] [MulAction G C]

/-- **The lifted faces form a tree.**  Let `label` give an index to the lifts of the edges of a
triangulation, and let `c0 f` be a lift of the face `f`, such that every corner of a lifted face
is the corner at a vertex `k` of a translate `g • c0 f` for exactly one `(g, f, k)`.  Then the
labelling of the sides of the translates of the triangles `c0 f` by the pairs of cusps which they
span is a tree of ideal triangles. -/
theorem isTreeLabelling_liftedSide
    (hdiag : ∀ s : Sym2 C, s.IsDiag → label s = none)
    (not_crosses : ∀ s t : Sym2 C, (label s).isSome → (label t).isSome → ¬ Crosses s t)
    (finite_crosses : ∀ s : Sym2 C, {t : Sym2 C | (label t).isSome ∧ Crosses s t}.Finite)
    (exists_crosses : ∀ s : Sym2 C, ¬ s.IsDiag → label s = none →
      ∃ t : Sym2 C, (label t).isSome ∧ Crosses s t)
    {c0 : F → C × C × C}
    (hc : ∀ (g : G) (f : F), IsCorner label (g • c0 f).1 (g • c0 f).2.1 (g • c0 f).2.2)
    (huniq : ∀ v x y : C, IsCorner label v x y →
      ∃! p : G × F × Fin 3, cornerAt (p.1 • c0 p.2.1) p.2.2 = (v, x, y)) :
    Surface.IsTreeLabelling (liftedSide G c0) := by
  refine isTreeLabelling_cornerSide (corner := fun p : G × F => p.1 • c0 p.2) hdiag
    not_crosses finite_crosses exists_crosses (fun p => hc p.1 p.2) ?_ ?_
  · intro p q k l h
    have hcor := isCorner_cornerAt (hc p.1 p.2) k
    obtain ⟨r, -, hr⟩ := huniq _ _ _ hcor
    have h1 := hr (p.1, p.2, k) rfl
    have h2 := hr (q.1, q.2, l) h.symm
    have h3 : (p.1, p.2, k) = (q.1, q.2, l) := h1.trans h2.symm
    exact Prod.ext (congrArg (fun a : G × F × Fin 3 => a.1) h3)
      (congrArg (fun a : G × F × Fin 3 => a.2.1) h3)
  · intro v x y h
    obtain ⟨r, hr, -⟩ := huniq v x y h
    exact ⟨(r.1, r.2.1), r.2.2, hr⟩

end Lifted

end FareySet
