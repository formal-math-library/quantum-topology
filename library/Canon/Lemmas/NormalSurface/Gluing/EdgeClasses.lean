/-
The classes of oriented edges of a gluing and the points of the glued space on them.
-/
import Canon.Lemmas.NormalSurface.GluingPieces
import Canon.Lemmas.Topology.TetrahedralGluing.EndPair

/-!
# Classes of oriented edges

The classes of oriented edges are the end pairs of a gluing with two ends
(`TetrahedralGluing.EndPair`).  For `0 < s < 1` the points with the coordinate `s` at the first
end are glued along these classes, and a point of the glued space on an edge determines its class
and `s` up to
reversing the edge (`TetrahedralGluing.edgeAddresses_classPoint`).  A class may be its own
reverse, when the edge is glued to itself reversed.
-/

open Set

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type} (g : TetrahedralGluing τ)

/-- An oriented edge of a tetrahedron: the tetrahedron and the two ends. -/
abbrev OrientedEdge (τ : Type*) := {o : τ × Fin 4 × Fin 4 // o.2.1 ≠ o.2.2}

/-- The classes of oriented edges: the classes of end pairs with two ends. -/
abbrev EdgeClass : Type := {C : g.EndPair // g.tail C ≠ C}

/-- The class of an oriented edge. -/
def edgeClass (o : OrientedEdge τ) : g.EdgeClass :=
  ⟨g.endPair o.1, fun h => o.2 ((g.isVertexPair_iff_of_eq h).1 rfl)⟩

/-- Every class has a representative. -/
theorem exists_edgeClass (C : g.EdgeClass) : ∃ o, g.edgeClass o = C := by
  obtain ⟨⟨t, a, b⟩, h⟩ := g.exists_endPair C.1
  refine ⟨⟨(t, a, b), fun e => C.2 ?_⟩, Subtype.ext h⟩
  rw [← h, tail_endPair]
  exact congrArg (fun c => g.endPair (t, a, c)) e

/-- The same edge with the other orientation. -/
def OrientedEdge.reverse (o : OrientedEdge τ) : OrientedEdge τ :=
  ⟨(o.1.1, o.1.2.2, o.1.2.1), o.2.symm⟩

/-- The reversed class. -/
def reverseClass (C : g.EdgeClass) : g.EdgeClass :=
  ⟨g.reverse C.1, fun h => by
    obtain ⟨o, rfl⟩ := g.exists_edgeClass C
    exact o.2 ((g.isVertexPair_iff_of_eq (x := (o.1.1, o.1.2.2, o.1.2.2))
      (y := (o.1.1, o.1.2.2, o.1.2.1)) h).1 rfl).symm⟩

/-- The reverse of the class of an edge. -/
theorem reverseClass_edgeClass (o : OrientedEdge τ) :
    g.reverseClass (g.edgeClass o) = g.edgeClass o.reverse := rfl

/-- The point of the glued space with the coordinate `s` at the first end of an oriented edge. -/
noncomputable def classPoint (C : g.EdgeClass) (s : Ioo (0 : ℝ) 1) : g.space :=
  Quot.lift (r := g.PairGlued)
    (fun x => Quot.mk g.Glued ⟨x.1, edgePoint x.2.1 x.2.2 s s.2.1.le s.2.2.le⟩)
    (fun x y ⟨c, hca, hcb, h⟩ => by
      subst h
      refine Quot.sound ⟨c, edgePoint_mem _ _ (s : ℝ) s.2.1.le s.2.2.le c hca hcb, rfl,
        fun i => ?_⟩
      simp [edgePoint_apply, Pi.single_apply]) C.1

/-- The value of `classPoint` at a representative. -/
theorem classPoint_edgeClass (o : OrientedEdge τ) (s : Ioo (0 : ℝ) 1) :
    g.classPoint (g.edgeClass o) s =
      Quot.mk g.Glued ⟨o.1.1, edgePoint o.1.2.1 o.1.2.2 s s.2.1.le s.2.2.le⟩ := rfl

/-- The point `1 - s` of the open interval. -/
def opposite (s : Ioo (0 : ℝ) 1) : Ioo (0 : ℝ) 1 :=
  ⟨1 - s, by linarith [s.2.2], by linarith [s.2.1]⟩

/-- An edge read backwards. -/
theorem edgePoint_symm (a b : Fin 4) (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    edgePoint b a (1 - s) (by linarith) (by linarith) = edgePoint a b s h₀ h₁ := by
  apply Subtype.ext
  funext i
  simp only [edgePoint]
  ring

/-- Reversing the class and replacing `s` by `1 - s` gives the same point. -/
theorem classPoint_reverse (C : g.EdgeClass) (s : Ioo (0 : ℝ) 1) :
    g.classPoint (g.reverseClass C) (opposite s) = g.classPoint C s := by
  obtain ⟨o, rfl⟩ := g.exists_edgeClass C
  exact congrArg (fun y => Quot.mk g.Glued ⟨o.1.1, y⟩)
    (edgePoint_symm o.1.2.1 o.1.2.2 s s.2.1.le s.2.2.le)

/-- The classes and coordinates under which a point of a tetrahedron lies on an open edge. -/
def pointAddresses (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) : Set (g.EdgeClass × Ioo (0 : ℝ) 1) :=
  {q | ∃ o : OrientedEdge τ, g.edgeClass o = q.1 ∧ o.1.1 = p.1 ∧
    p.2 ∈ edgeOf o.1.2.1 o.1.2.2 ∧ (p.2 : Fin 4 → ℝ) o.1.2.1 = q.2}

/-- The coordinate at the second end of an edge. -/
theorem coord_right_of_mem_edgeOf {a b : Fin 4} (hab : a ≠ b) {x : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ edgeOf a b) : (x : Fin 4 → ℝ) b = 1 - (x : Fin 4 → ℝ) a :=
  (congrArg (fun y : stdSimplex ℝ (Fin 4) => (y : Fin 4 → ℝ) b)
    (eq_edgePoint_of_mem hab hx)).trans (edgePoint_apply_right hab _ _ _)

/-- Gluing is symmetric. -/
theorem glued_symm {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : g.Glued p q) : g.Glued q p := by
  obtain ⟨t, x⟩ := p
  obtain ⟨t', y⟩ := q
  obtain ⟨a, hx, rfl, hy⟩ := h
  refine ⟨(g.partner (t, a)).2, ?_, ?_, fun c => ?_⟩
  · rw [← g.vertexMap_self (t, a), hy, hx]
  · exact congrArg Prod.fst (g.partner_partner (t, a))
  · have := hy ((g.vertexMap (t, a)).symm c)
    rw [Equiv.apply_symm_apply] at this
    rw [show ((g.partner (t, a)).1, (g.partner (t, a)).2) = g.partner (t, a) from rfl,
      g.vertexMap_partner, Equiv.Perm.inv_def, this]

/-- Glued points have the same addresses. -/
theorem pointAddresses_subset_of_glued {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : g.Glued p q) :
    g.pointAddresses p ⊆ g.pointAddresses q := by
  rintro ⟨C, s⟩ ⟨o, rfl, hot, hoe, hos⟩
  obtain ⟨c, hc, hq, hmap⟩ := h
  have hca : c ≠ o.1.2.1 := fun e => s.2.1.ne' (hos.symm.trans (e ▸ hc))
  have hcb : c ≠ o.1.2.2 := fun e => by
    have h2 := coord_right_of_mem_edgeOf o.2 hoe
    rw [← e, hc, hos] at h2
    exact (sub_pos.2 s.2.2).ne h2
  refine ⟨⟨((g.partner (o.1.1, c)).1, g.vertexMap (o.1.1, c) o.1.2.1,
    g.vertexMap (o.1.1, c) o.1.2.2), (g.vertexMap (o.1.1, c)).injective.ne o.2⟩,
    Subtype.ext (g.endPair_map hca hcb), hot ▸ hq, ?_, ?_⟩
  · intro i hia hib
    obtain ⟨j, rfl⟩ := (g.vertexMap (o.1.1, c)).surjective i
    rw [hot] at hia hib ⊢
    rw [hmap]
    exact hoe j (fun e => hia (e ▸ rfl)) fun e => hib (e ▸ rfl)
  · rw [hot]
    exact (hmap _).trans hos

/-- The classes and coordinates of a point of the glued space on an open edge. -/
def edgeAddresses : g.space → Set (g.EdgeClass × Ioo (0 : ℝ) 1) :=
  Quot.lift g.pointAddresses fun _ _ h =>
    (g.pointAddresses_subset_of_glued h).antisymm
      (g.pointAddresses_subset_of_glued (g.glued_symm h))

/-- A point on an open edge has two addresses, one for each orientation, or one if they agree. -/
theorem edgeAddresses_classPoint (C : g.EdgeClass) (s : Ioo (0 : ℝ) 1) :
    g.edgeAddresses (g.classPoint C s) = {(C, s), (g.reverseClass C, opposite s)} := by
  obtain ⟨o, rfl⟩ := g.exists_edgeClass C
  rw [classPoint_edgeClass]
  change g.pointAddresses _ = _
  set x := edgePoint o.1.2.1 o.1.2.2 (s : ℝ) s.2.1.le s.2.2.le with hx
  have hxa : (x : Fin 4 → ℝ) o.1.2.1 = s := edgePoint_apply_left o.2 _ _ _
  have hxb : (x : Fin 4 → ℝ) o.1.2.2 = 1 - s := edgePoint_apply_right o.2 _ _ _
  ext ⟨C', s'⟩
  constructor
  · rintro ⟨⟨⟨t, a, b⟩, hab⟩, rfl, rfl, he, hs⟩
    have hin : ∀ i, i = o.1.2.1 ∨ i = o.1.2.2 → i = a ∨ i = b := fun i hi => by
      by_contra hn
      push Not at hn
      have h0 := he i hn.1 hn.2
      rcases hi with rfl | rfl
      · exact s.2.1.ne' (hxa.symm.trans h0)
      · exact (sub_pos.2 s.2.2).ne' (hxb.symm.trans h0)
    rcases hin _ (Or.inl rfl) with ea | ea <;> rcases hin _ (Or.inr rfl) with eb | eb
    · exact absurd (ea.trans eb.symm) o.2
    · subst ea eb
      exact Or.inl (Prod.ext rfl (Subtype.ext (hs.symm.trans hxa)))
    · subst ea eb
      exact Or.inr (Prod.ext rfl (Subtype.ext (hs.symm.trans hxb)))
    · exact absurd (ea.trans eb.symm) o.2
  · rintro (h | h) <;> rw [h]
    · exact ⟨o, rfl, rfl, edgePoint_mem _ _ (s : ℝ) s.2.1.le s.2.2.le, hxa⟩
    · exact ⟨o.reverse, rfl, rfl, fun i hi hi' =>
        edgePoint_mem _ _ (s : ℝ) s.2.1.le s.2.2.le i hi' hi, hxb⟩

end TetrahedralGluing
