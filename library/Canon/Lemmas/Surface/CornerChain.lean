/-
Chains of glued corners of an ideal triangulation: the vertices they join, and their mirror
images.
-/
import Canon.Lemmas.Surface.CornerCycle
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# Chains of glued corners

* `Surface.IdealTriangulation.vertex_eq_iff_transGen`: two different corners are at one ideal
  vertex exactly when a chain of glued corners leads from one of them to the other.
* `Surface.IdealTriangulation.cornerGlued_mirrored_iff`, `transGen_mirrored_iff`,
  `vertex_mirrored_eq_iff`: in the mirror image the corner `k` is the corner `1 - k`, and the
  glued corners around a vertex follow each other in the opposite order.
-/

namespace Surface.IdealTriangulation

variable {F E : Type*} {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- Two different corners are at one ideal vertex exactly when a chain of glued corners leads
from one to the other: each corner has at most one neighbour on each side. -/
theorem vertex_eq_iff_transGen {a b : F × Fin 3} (hab : a ≠ b) :
    T.vertex a.1 a.2 = T.vertex b.1 b.2 ↔
      Relation.TransGen (fun p q => CornerGlued T.side q p) a b ∨
        Relation.TransGen (fun p q => CornerGlued T.side q p) b a := by
  constructor
  · intro h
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
        · have hu : Relator.RightUnique (CornerGlued T.side) :=
            fun _ _ _ => T.cornerGlued_left_unique
          rcases Relation.ReflTransGen.total_of_right_unique hu
            (Relation.reflTransGen_swap.1 h1) (Relation.reflTransGen_swap.1 h2) with h | h
          · exact Or.inr (Relation.reflTransGen_swap.2 h)
          · exact Or.inl (Relation.reflTransGen_swap.2 h)
        · exact Relation.ReflTransGen.total_of_right_unique
            (fun _ _ _ => T.cornerGlued_right_unique) h1 h2
        · exact Or.inr (h2.trans h1)
    have e : Relation.EqvGen (CornerGlued T.side) a b := Quot.eqvGen_exact h
    rcases key a b e with h' | h'
    · exact Or.inl ((Relation.reflTransGen_iff_eq_or_transGen.1 h').resolve_left hab.symm)
    · exact Or.inr ((Relation.reflTransGen_iff_eq_or_transGen.1 h').resolve_left hab)
  · have key : ∀ {x y : F × Fin 3},
        Relation.TransGen (fun p q => CornerGlued T.side q p) x y →
          (Quot.mk _ x : T.Vertex) = Quot.mk _ y := by
      intro x y h
      induction h with
      | single h => exact (Quot.sound h).symm
      | tail _ h ih => exact ih.trans (Quot.sound h).symm
    rintro (h | h)
    · exact key h
    · exact (key h).symm

/-- The corner `k` of a face of the mirror image is the corner `1 - k` of the face, and two
corners are glued in the mirror image exactly when the corresponding corners are glued in the
opposite order. -/
theorem cornerGlued_mirrored_iff (p q : F × Fin 3) :
    CornerGlued T.mirrored.side p q ↔ CornerGlued T.side (q.1, 1 - q.2) (p.1, 1 - p.2) := by
  have e1 : ∀ i : Fin 3, -(i + 2) = 1 - i := by decide
  have e2 : ∀ i : Fin 3, 1 - i + 2 = -i := by decide
  simp only [CornerGlued, mirrored_side, e1, e2, ne_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 ⟨h.1.symm, ?_⟩, h2.symm⟩
    rw [← neg_inj, ← h.2, e1]
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 ⟨h.1.symm, ?_⟩, h2.symm⟩
    rw [h.2, e1]

/-- A chain of glued corners of the mirror image is a chain of the triangulation read
backwards. -/
theorem transGen_mirrored_iff (p q : F × Fin 3) :
    Relation.TransGen (fun a b => CornerGlued T.mirrored.side b a) p q ↔
      Relation.TransGen (fun a b => CornerGlued T.side b a) (q.1, 1 - q.2) (p.1, 1 - p.2) := by
  have e : ∀ i : Fin 3, 1 - (1 - i) = i := by decide
  constructor
  · intro h
    exact Relation.transGen_swap.1 (Relation.TransGen.lift (p := fun x y => CornerGlued T.side x y)
      (fun x : F × Fin 3 => (x.1, 1 - x.2))
      (fun a b hab => (T.cornerGlued_mirrored_iff b a).1 hab) _ _ h)
  · intro h
    have h' := Relation.transGen_swap.1 (Relation.TransGen.lift
      (p := fun x y => CornerGlued T.mirrored.side x y)
      (fun x : F × Fin 3 => (x.1, 1 - x.2))
      (fun a b hab => (T.cornerGlued_mirrored_iff (a.1, 1 - a.2) (b.1, 1 - b.2)).2
        (by simpa only [e] using hab)) _ _ h)
    simpa only [e] using h'

/-- Two corners of the mirror image are at one vertex exactly when the corresponding corners of
the triangulation are. -/
theorem vertex_mirrored_eq_iff (f g : F) (k l : Fin 3) :
    T.mirrored.vertex f k = T.mirrored.vertex g l ↔ T.vertex f (1 - k) = T.vertex g (1 - l) := by
  have e : ∀ i : Fin 3, 1 - (1 - i) = i := by decide
  have key : ∀ (T : IdealTriangulation S F E) {f g : F} {k l : Fin 3},
      T.mirrored.vertex f k = T.mirrored.vertex g l →
        T.vertex f (1 - k) = T.vertex g (1 - l) := by
    intro T f g k l h
    exact congrArg (Quot.lift (fun x : F × Fin 3 => T.vertex x.1 (1 - x.2))
      fun a b hab => (Quot.sound ((T.cornerGlued_mirrored_iff a b).1 hab)).symm) h
  refine ⟨key T, fun h => ?_⟩
  by_cases hne : (f, 1 - k) = (g, 1 - l)
  · obtain ⟨rfl, h2⟩ := Prod.mk.inj hne
    rw [show k = l by rw [← e k, h2, e]]
  · have hne' : (f, k) ≠ (g, l) := fun h' => hne (by cases h'; rfl)
    refine (T.mirrored.vertex_eq_iff_transGen hne').2 ?_
    rw [T.transGen_mirrored_iff, T.transGen_mirrored_iff]
    exact ((T.vertex_eq_iff_transGen hne).1 h).symm

end Surface.IdealTriangulation
