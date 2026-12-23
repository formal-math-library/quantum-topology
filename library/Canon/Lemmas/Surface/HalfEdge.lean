/-
Half-edges of an ideal triangulation: when two halves of sides are the same half-edge, and the
order of the corners at a vertex.
-/
import Canon.Surface.IdealTriangulation.HalfEdge
import Canon.Lemmas.Surface.CornerCycle

/-!
# Half-edges and corners of an ideal triangulation

An edge of an ideal triangulation is a side of a face at most twice, so a half-edge is the half
of one side, or the starting half of one side and the ending half of another.  The half-edge
between two consecutive corners at a vertex is the starting half of the side that starts at the
second corner and the ending half of the side that ends at the first.  Two corners at the same
vertex are always joined, in one direction or the other, by a chain of consecutive corners.

## Main results

* `Surface.IdealTriangulation.halfEdge_eq_halfEdge_iff`: when two halves of sides are the same
  half-edge.
* `Surface.IdealTriangulation.halfEdge_eq_halfEdge_iff_of_isBoundaryEdge`: the half-edges of a
  boundary edge.
* `Surface.IdealTriangulation.halfEdge_false_eq_halfEdge_true_iff`: the starting half at a
  corner is the ending half at another corner exactly when the first corner follows the second.
* `Surface.IdealTriangulation.reflTransGen_cornerGlued_total`: two corners at the same vertex
  are comparable.
* `Surface.IdealTriangulation.transGen_cornerGlued_self_of_not_isBoundaryVertex`: the corners
  at a vertex in the interior form a cycle.
-/

namespace Surface.IdealTriangulation

variable {F E : Type*} {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- Two halves of sides are the same half-edge exactly when they are the same half of the same
side, or opposite halves of two different sides with the same label. -/
theorem halfEdge_eq_halfEdge_iff {f g : F} {k m : Fin 3} {b b' : Bool} :
    T.halfEdge f k b = T.halfEdge g m b' ↔
      ((f, k) = (g, m) ∧ b = b') ∨
        ((f, k) ≠ (g, m) ∧ T.side f k = T.side g m ∧ b ≠ b') := by
  constructor
  · intro h
    have step : ∀ x y : F × Fin 3 × Bool, SideHalfGlued T.side x y →
        (((f, k) = (x.1, x.2.1) ∧ b = x.2.2) ∨
          ((f, k) ≠ (x.1, x.2.1) ∧ T.side f k = T.side x.1 x.2.1 ∧ b ≠ x.2.2)) →
        (((f, k) = (y.1, y.2.1) ∧ b = y.2.2) ∨
          ((f, k) ≠ (y.1, y.2.1) ∧ T.side f k = T.side y.1 y.2.1 ∧ b ≠ y.2.2)) := by
      rintro x y ⟨h1, h2, h3⟩ (⟨h4, h5⟩ | ⟨h4, h5, h6⟩)
      · refine Or.inr ⟨h4 ▸ h1, ?_, h5 ▸ h3⟩
        rw [← h2, (Prod.mk.inj h4).1, (Prod.mk.inj h4).2]
      · rcases T.side_le_two (f, k) (x.1, x.2.1) (y.1, y.2.1) h5 h2 with h7 | h7 | h7
        · exact absurd h7 h4
        · exact absurd h7 h1
        · refine Or.inl ⟨h7, ?_⟩
          revert h3 h6
          cases b <;> cases x.2.2 <;> cases y.2.2 <;> simp
    have key : ∀ x y : F × Fin 3 × Bool, Relation.EqvGen (SideHalfGlued T.side) x y →
        ((((f, k) = (x.1, x.2.1) ∧ b = x.2.2) ∨
          ((f, k) ≠ (x.1, x.2.1) ∧ T.side f k = T.side x.1 x.2.1 ∧ b ≠ x.2.2)) ↔
        (((f, k) = (y.1, y.2.1) ∧ b = y.2.2) ∨
          ((f, k) ≠ (y.1, y.2.1) ∧ T.side f k = T.side y.1 y.2.1 ∧ b ≠ y.2.2))) := by
      intro x y hxy
      induction hxy with
      | rel x y h => exact ⟨step x y h, step y x ⟨Ne.symm h.1, h.2.1.symm, Ne.symm h.2.2⟩⟩
      | refl x => exact Iff.rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    exact (key (f, k, b) (g, m, b') (Quot.eqvGen_exact h)).1 (Or.inl ⟨rfl, rfl⟩)
  · rintro (⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      rfl
    · exact Quot.sound ⟨h1, h2, h3⟩

/-- The two half-edges of a boundary edge are the two halves of its only side. -/
theorem halfEdge_eq_halfEdge_iff_of_isBoundaryEdge {f g : F} {k m : Fin 3} {b b' : Bool}
    (h : T.IsBoundaryEdge (T.side f k)) :
    T.halfEdge g m b' = T.halfEdge f k b ↔ (g, m) = (f, k) ∧ b' = b := by
  rw [halfEdge_eq_halfEdge_iff]
  constructor
  · rintro (h1 | ⟨h1, h2, -⟩)
    · exact h1
    · exact absurd (h.unique (y₁ := (g, m)) (y₂ := (f, k)) h2 rfl) h1
  · exact Or.inl

/-- Every half-edge is the half of a side of a face. -/
theorem exists_halfEdge_eq (a : T.HalfEdge) : ∃ f k b, T.halfEdge f k b = a := by
  induction a using Quot.ind with
  | mk x => exact ⟨x.1, x.2.1, x.2.2, rfl⟩

/-- The edge of a half of a side is the label of the side. -/
@[simp]
theorem edge_halfEdge (f : F) (k : Fin 3) (b : Bool) : (T.halfEdge f k b).edge = T.side f k :=
  rfl

/-- The starting half of a side is incident to the vertex where the side starts. -/
@[simp]
theorem vertex_halfEdge_false (f : F) (k : Fin 3) :
    (T.halfEdge f k false).vertex = T.vertex f k :=
  rfl

/-- The ending half of a side is incident to the vertex where the side ends. -/
@[simp]
theorem vertex_halfEdge_true (f : F) (k : Fin 3) :
    (T.halfEdge f k true).vertex = T.vertex f (k + 1) :=
  rfl

/-- The starting half of the side that starts at the corner `c` is the ending half of the side
that ends at the corner `d` exactly when `c` follows `d` counterclockwise around their vertex:
this half-edge lies between the two corners. -/
theorem halfEdge_false_eq_halfEdge_true_iff {c d : F × Fin 3} :
    T.halfEdge c.1 c.2 false = T.halfEdge d.1 (d.2 + 2) true ↔ CornerGlued T.side c d := by
  rw [halfEdge_eq_halfEdge_iff]
  unfold CornerGlued
  simp

/-- A half-edge is the starting half of at most one side. -/
theorem eq_of_halfEdge_false_eq {c d : F × Fin 3}
    (h : T.halfEdge c.1 c.2 false = T.halfEdge d.1 d.2 false) : c = d := by
  rcases (T.halfEdge_eq_halfEdge_iff).1 h with ⟨h1, -⟩ | ⟨-, -, h1⟩
  · exact h1
  · exact absurd rfl h1

/-- A half-edge is the ending half of at most one side. -/
theorem eq_of_halfEdge_true_eq {c d : F × Fin 3}
    (h : T.halfEdge c.1 (c.2 + 2) true = T.halfEdge d.1 (d.2 + 2) true) : c = d := by
  rcases (T.halfEdge_eq_halfEdge_iff).1 h with ⟨h1, -⟩ | ⟨-, -, h1⟩
  · exact Prod.ext (Prod.mk.inj h1).1 (add_right_cancel (Prod.mk.inj h1).2)
  · exact absurd rfl h1

/-- The corners joined by a chain of consecutive corners lie at the same vertex. -/
theorem vertex_eq_of_reflTransGen {c d : F × Fin 3}
    (h : Relation.ReflTransGen (fun p q => CornerGlued T.side q p) c d) :
    T.vertex c.1 c.2 = T.vertex d.1 d.2 := by
  induction h with
  | refl => rfl
  | tail _ h2 ih => exact ih.trans (Quot.sound h2).symm

/-- Two corners at the same vertex are joined, in one direction or the other, by a chain of
consecutive corners. -/
theorem reflTransGen_cornerGlued_total {c d : F × Fin 3}
    (h : T.vertex c.1 c.2 = T.vertex d.1 d.2) :
    Relation.ReflTransGen (fun p q => CornerGlued T.side q p) c d ∨
      Relation.ReflTransGen (fun p q => CornerGlued T.side q p) d c := by
  have hr : Relator.RightUnique (fun p q : F × Fin 3 => CornerGlued T.side q p) :=
    fun _ _ _ h1 h2 => T.cornerGlued_right_unique h1 h2
  have hl : Relator.RightUnique (Function.swap fun p q : F × Fin 3 => CornerGlued T.side q p) :=
    fun _ _ _ h1 h2 => T.cornerGlued_left_unique h1 h2
  have key : ∀ x y : F × Fin 3, Relation.EqvGen (CornerGlued T.side) x y →
      Relation.ReflTransGen (fun p q => CornerGlued T.side q p) x y ∨
        Relation.ReflTransGen (fun p q => CornerGlued T.side q p) y x := by
    intro x y hxy
    induction hxy with
    | rel x y h => exact Or.inr (Relation.ReflTransGen.single h)
    | refl x => exact Or.inl Relation.ReflTransGen.refl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact (Relation.ReflTransGen.total_of_right_unique hl
          (Relation.reflTransGen_swap.2 h1) (Relation.reflTransGen_swap.2 h2)).symm.imp
          Relation.reflTransGen_swap.1 Relation.reflTransGen_swap.1
      · exact Relation.ReflTransGen.total_of_right_unique hr h1 h2
      · exact Or.inr (h2.trans h1)
  exact key c d (Quot.eqvGen_exact h)

/-- A side of a face whose edge is not a boundary edge is glued to another side. -/
theorem exists_ne_and_side_eq_of_not_isBoundaryEdge {f : F} {k : Fin 3}
    (h : ¬ T.IsBoundaryEdge (T.side f k)) :
    ∃ q : F × Fin 3, q ≠ (f, k) ∧ T.side q.1 q.2 = T.side f k := by
  by_contra hq
  exact h ⟨(f, k), rfl, fun q hq' => by_contra fun hne => hq ⟨q, hne, hq'⟩⟩

/-- A corner from which a chain of consecutive corners leads to a corner on a cycle lies on the
cycle. -/
theorem transGen_cornerGlued_self_of_reflTransGen {c d : F × Fin 3}
    (hd : Relation.TransGen (fun p q => CornerGlued T.side q p) d d)
    (hcd : Relation.ReflTransGen (fun p q => CornerGlued T.side q p) c d) :
    Relation.TransGen (fun p q => CornerGlued T.side q p) c c := by
  induction hcd using Relation.ReflTransGen.head_induction_on with
  | refl => exact hd
  | head hcx _ ih =>
    obtain ⟨y, hxy, hyx⟩ := Relation.TransGen.tail'_iff.1 ih
    obtain rfl := T.cornerGlued_left_unique hyx hcx
    exact Relation.TransGen.head' hcx hxy

/-- Around a vertex in the interior of the surface the corners form a cycle: every corner at a
vertex that is not an end of a boundary edge is joined to itself by a chain of consecutive
corners. -/
theorem transGen_cornerGlued_self_of_not_isBoundaryVertex {c : F × Fin 3}
    (hp : ¬ T.IsBoundaryVertex (T.vertex c.1 c.2)) :
    Relation.TransGen (fun p q => CornerGlued T.side q p) c c := by
  have := T.finite_faces
  have : Nonempty (F × Fin 3) := ⟨c⟩
  have e : ∀ k : Fin 3, k + 2 + 1 = k := by decide
  -- every corner at the vertex is followed by a corner
  have hsucc : ∀ d : F × Fin 3, T.vertex d.1 d.2 = T.vertex c.1 c.2 →
      ∃ q, CornerGlued T.side q d := by
    intro d hd
    by_contra hq
    refine hp ⟨d.1, d.2 + 2, ⟨(d.1, d.2 + 2), rfl, fun q hq' => ?_⟩, Or.inr ?_⟩
    · by_contra hne
      exact hq ⟨q, hne, hq'⟩
    · rw [e, hd]
  choose! nx hnx using hsucc
  have hv : ∀ n, T.vertex (nx^[n] c).1 (nx^[n] c).2 = T.vertex c.1 c.2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (Quot.sound (hnx _ ih)).trans ih
  have hchain : ∀ n m, Relation.ReflTransGen (fun p q => CornerGlued T.side q p) (nx^[n] c)
      (nx^[n + m] c) := by
    intro n m
    induction m with
    | zero => exact Relation.ReflTransGen.refl
    | succ m ih =>
      rw [← add_assoc, Function.iterate_succ_apply']
      exact ih.tail (hnx _ (hv _))
  have hcycle : ∀ i j, i < j → nx^[i] c = nx^[j] c →
      Relation.TransGen (fun p q => CornerGlued T.side q p) c c := by
    intro i j hij h
    obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
    have h1 : Relation.TransGen (fun p q => CornerGlued T.side q p) (nx^[i] c) (nx^[i] c) := by
      have h2 := Relation.TransGen.tail' (hchain i m) (hnx _ (hv (i + m)))
      have h4 : nx (nx^[i + m] c) = nx^[i] c := by
        rw [h, ← add_assoc, Function.iterate_succ_apply']
      rwa [h4] at h2
    have h3 := hchain 0 i
    rw [zero_add] at h3
    exact T.transGen_cornerGlued_self_of_reflTransGen h1 h3
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => nx^[n] c
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact hcycle i j h' h
  · exact hcycle j i h' h.symm

end Surface.IdealTriangulation
