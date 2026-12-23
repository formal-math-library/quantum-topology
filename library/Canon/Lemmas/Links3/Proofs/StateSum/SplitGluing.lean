/-
The gluing of the complex after a vertex of a complex of tetrahedra is split.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.Split
import Canon.Lemmas.Links3.Proofs.StateSum.LinkedComplex

/-!
# The gluing of a split complex

`SpineCalculus.TetComplex.splitData` puts a new tetrahedron over each side by which a set `X` of
tetrahedra looks out at the vertex `v`.  Here its gluings are read off: one side of the new
tetrahedron is glued to the old tetrahedron inside, one to that outside, and the other two to
further new tetrahedra.  All remaining gluings are those from before.

## Main results

* `Published3.Links.VertexSplits.mate_outer`, `gluing_outer`: the side opposite to the new vertex.
* `Published3.Links.VertexSplits.mate_inner`, `gluing_inner`: the side opposite to the old vertex.
* `Published3.Links.VertexSplits.mate_around`: the two sides at the new edge.
* `Published3.Links.VertexSplits.mate_old`: the sides of old tetrahedra that stay glued.
-/

open Equiv SpineCalculus SpineCalculus.TetComplex
open scoped Classical

noncomputable section

namespace Published3.Links.VertexSplits

open LinkedComplexes

variable {K : TetComplex} {v : K.Vertex} {X : Finset K.Tet} (hX : K.IsSplitSet v X) (eS : K.Edge)

/-- The complex after the split. -/
abbrev split : TetComplex := (splitData hX eS).complex

variable {hX eS}

/-- A side in the cell of another one is glued to it. -/
theorem mate_eq {x y : K.SplitTet v X × Fin 4} (hne : y ≠ x) (h : splitCell y = splitCell x) :
    (split hX eS).mate x = y := by
  refine (((split hX eS).eq_or_eq_mate (x := x) (y := y) (Subtype.ext ?_)).resolve_left hne).symm
  exact ((splitData hX eS).faceOf_val _ _).trans (h.trans ((splitData hX eS).faceOf_val _ _).symm)

/-- Glued sides are in one cell. -/
theorem splitCell_mate (x : K.SplitTet v X × Fin 4) :
    splitCell ((split hX eS).mate x) = splitCell x :=
  ((splitData hX eS).faceOf_val _ _).symm.trans
    ((congrArg Subtype.val ((split hX eS).faceOf_mate x)).trans ((splitData hX eS).faceOf_val _ _))

/-- Glued vertices after the split are equal. -/
theorem splitVertex_gluing (x : K.SplitTet v X × Fin 4) {b : Fin 4} (hb : b ≠ x.2) :
    splitVertex ((split hX eS).mate x).1 ((split hX eS).gluing x b) = splitVertex x.1 b :=
  ((split hX eS).vertex_gluing x b hb).1

/-- The gluing of two sides is known from the vertices. -/
theorem gluing_eq {x y : K.SplitTet v X × Fin 4} (hy : (split hX eS).mate x = y)
    {ρ : Perm (Fin 4)} (hρ : ρ x.2 = y.2)
    (h : ∀ b, b ≠ x.2 → splitVertex y.1 (ρ b) = splitVertex x.1 b) :
    (split hX eS).gluing x = ρ :=
  (split hX eS).gluing_unique (y := y) (by rw [← hy]; exact (split hX eS).gluing_apex x) hρ
    (fun b hb => by rw [← hy]; exact splitVertex_gluing x hb) h

/-- The vertex of an old tetrahedron from that after the split. -/
theorem getD_splitVertex (t : K.Tet) (a : Fin 4) :
    (splitVertex (.inl t : K.SplitTet v X) a).getD v = K.vertex t a := by
  change (if t ∈ X ∧ K.vertex t a = v then none else some (K.vertex t a)).getD v = _
  split_ifs with h
  exacts [h.2.symm, rfl]

/-- The side of a new tetrahedron opposite to the new vertex is glued to the old tetrahedron
outside. -/
theorem mate_outer (p : K.CutSide v X) : (split hX eS).mate (.inr p, p.1.2.1) =
    (.inl (K.mate (p.1.1, p.1.2.1)).1, (K.mate (p.1.1, p.1.2.1)).2) :=
  mate_eq (by simp) (by simp [splitCell, K.faceOf_mate, p.2.2.2.2])

/-- The gluing is that of the side looking out. -/
theorem gluing_outer (p : K.CutSide v X) :
    (split hX eS).gluing (.inr p, p.1.2.1) = K.gluing (p.1.1, p.1.2.1) := by
  refine K.gluing_unique (x := (p.1.1, p.1.2.1)) ?_ (K.gluing_apex _) (fun b hb => ?_)
    fun b hb => (K.vertex_gluing _ b hb).1
  · rw [(split hX eS).gluing_apex (.inr p, p.1.2.1), mate_outer]
  · have h := splitVertex_gluing (hX := hX) (eS := eS) (.inr p, p.1.2.1) hb
    rw [mate_outer] at h
    rw [← getD_splitVertex (v := v) (X := X), h, splitVertex, if_neg hb, Option.getD_some]

/-- The side of a new tetrahedron opposite to the old vertex is glued to the old tetrahedron that
went over. -/
theorem mate_inner (p : K.CutSide v X) :
    (split hX eS).mate (.inr p, p.1.2.2) = (.inl p.1.1, p.1.2.1) :=
  mate_eq (by simp) (by
    have h : K.vertex p.1.1 p.1.2.1 ≠ v := fun h =>
      p.2.2.2.1 (K.vertex_injective _ (p.2.2.1.trans h.symm))
    simp [splitCell, p.2.1, p.2.2.2.1, h])

/-- The gluing exchanges the places of the two vertices. -/
theorem gluing_inner (p : K.CutSide v X) :
    (split hX eS).gluing (.inr p, p.1.2.2) = swap p.1.2.2 p.1.2.1 := by
  have hp := p.2.2.2.1
  refine gluing_eq (mate_inner p) (swap_apply_left _ _) fun b hb => ?_
  have hv : ∀ c, K.vertex p.1.1 c = v ↔ c = p.1.2.2 := fun c =>
    ⟨fun h => K.vertex_injective _ (h.trans p.2.2.1.symm), fun h => h ▸ p.2.2.1⟩
  by_cases hj : b = p.1.2.1
  · simp [splitVertex, hj, p.2.1, p.2.2.1]
  · simp [splitVertex, hj, swap_apply_of_ne_of_ne hb hj, hv, hb]

/-- The vertex of a new tetrahedron at a place is the new one only at one place. -/
theorem splitVertex_inr_eq_none {p : K.CutSide v X} {a : Fin 4} :
    splitVertex (.inr p) a = none ↔ a = p.1.2.1 := by
  simp [splitVertex]

/-- The vertex of a new tetrahedron at a place is the old one only at one place. -/
theorem splitVertex_inr_eq_some {p : K.CutSide v X} {a : Fin 4} :
    splitVertex (.inr p) a = some v ↔ a = p.1.2.2 := by
  change (if a = p.1.2.1 then none else some (K.vertex p.1.1 a)) = some v ↔ _
  split_ifs with h
  · simp [h, p.2.2.2.1.symm]
  · rw [Option.some_inj]
    exact ⟨fun h => K.vertex_injective _ (h.trans p.2.2.1.symm), fun h => h ▸ p.2.2.1⟩

/-- The other two sides of a new tetrahedron are glued to new tetrahedra, old and new vertex onto
old and new vertex. -/
theorem mate_around (p : K.CutSide v X) {a : Fin 4} (hi : a ≠ p.1.2.2) (hj : a ≠ p.1.2.1) :
    ∃ q : K.CutSide v X, ((split hX eS).mate (.inr p, a)).1 = .inr q ∧
      (split hX eS).gluing (.inr p, a) p.1.2.2 = q.1.2.2 ∧
      (split hX eS).gluing (.inr p, a) p.1.2.1 = q.1.2.1 := by
  have hc := splitCell_mate (hX := hX) (eS := eS) (.inr p, a)
  have hv := fun b hb => splitVertex_gluing (hX := hX) (eS := eS) (.inr p, a) (b := b) hb
  rcases hm : ((split hX eS).mate (.inr p, a)) with ⟨t | q, b⟩
  · rw [hm] at hc
    simp [splitCell, hi, hj] at hc
  · refine ⟨q, rfl, ?_, ?_⟩
    · rw [← splitVertex_inr_eq_some, ← (splitVertex_inr_eq_some (p := p)).2 rfl, ← hv _ hi.symm, hm]
    · rw [← splitVertex_inr_eq_none, ← (splitVertex_inr_eq_none (p := p)).2 rfl, ← hv _ hj.symm, hm]

/-- A side of an old tetrahedron that is not one by which the set looks out at the vertex, seen
from inside or outside, keeps its gluing. -/
theorem mate_old {t : K.Tet} {a : Fin 4} (h : ∀ p : K.CutSide v X,
    (p.1.1, p.1.2.1) ≠ (t, a) ∧ K.mate (p.1.1, p.1.2.1) ≠ (t, a)) :
    (split hX eS).mate (.inl t, a) = (.inl (K.mate (t, a)).1, (K.mate (t, a)).2) ∧
      (split hX eS).gluing (.inl t, a) = K.gluing (t, a) := by
  have hm : (split hX eS).mate (.inl t, a) = (.inl (K.mate (t, a)).1, (K.mate (t, a)).2) := by
    have hc := splitCell_mate (hX := hX) (eS := eS) (.inl t, a)
    have h2 := (split hX eS).mate_mate (.inl t, a)
    rcases hm : (split hX eS).mate (.inl t, a) with ⟨t' | p, b⟩
    · rw [hm] at hc
      rcases K.eq_or_eq_mate (x := (t, a)) (y := (t', b))
        (congrArg (Sum.elim Prod.fst fun _ => K.faceOf t a) hc) with h' | h'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        exact absurd hm ((split hX eS).mate_ne _)
      · rw [← h']
    · rw [hm] at h2
      by_cases hj : b = p.1.2.1
      · subst hj
        rw [mate_outer] at h2
        obtain ⟨h2, h3⟩ := Prod.mk.inj h2
        exact absurd (Prod.ext (Sum.inl_injective h2) h3) (h p).2
      by_cases hi : b = p.1.2.2
      · subst hi
        rw [mate_inner] at h2
        obtain ⟨h2, h3⟩ := Prod.mk.inj h2
        exact absurd (Prod.ext (Sum.inl_injective h2) h3) (h p).1
      · obtain ⟨q, hq, -⟩ := mate_around (hX := hX) (eS := eS) p hi hj
        rw [h2] at hq
        exact absurd hq Sum.inl_ne_inr
  refine ⟨hm, K.gluing_unique (x := (t, a)) ?_ (K.gluing_apex _) (fun b hb => ?_)
    fun b hb => (K.vertex_gluing _ b hb).1⟩
  · rw [(split hX eS).gluing_apex (.inl t, a), hm]
  · have h := splitVertex_gluing (hX := hX) (eS := eS) (.inl t, a) hb
    rw [hm] at h
    rw [← getD_splitVertex (v := v) (X := X), h, getD_splitVertex]

end Published3.Links.VertexSplits
