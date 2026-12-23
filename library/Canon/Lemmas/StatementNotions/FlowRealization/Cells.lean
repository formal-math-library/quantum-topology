/-
The cells of the realisation of a framed flow category.
-/
import Canon.Lemmas.StatementNotions.FlowRealization.Glues

/-!
# The cells of the realisation of a framed flow category

Every point of the realisation of a framed flow category other than the base point belongs to an
interior point of the cell of an object, and to only one.
-/

universe v u

open CategoryTheory Relation

namespace StatementNotions

namespace FlowFraming

namespace Thickening

variable {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)] {g : C → ℕ} {N : ℕ}
  {d : Fin N → ℕ} {I : FlowFraming C g d} (T : I.Thickening)

/-- The point of the realisation given by a point of the cell of an object. -/
abbrev point (x : C) (a : T.cell (g x)) : T.realization.right :=
  flowPoint g I.immersion I.frame T.radius T.bound x a

variable {T}

/-- Points that are glued give the same point of the realisation. -/
theorem Glues.point_eq {x y : C} {a : T.cell (g x)} {b : T.cell (g y)} (h : T.Glues a b) :
    T.point x a = T.point y b :=
  Quot.sound (.inl ⟨x, y, a, b, h, rfl, rfl⟩)

/-- A point of the boundary of a cell that is glued to nothing gives the base point. -/
theorem point_eq_pt {x : C} {a : T.cell (g x)} (ha : a.1 ∉ T.interior (g x))
    (h : ∀ (y : C) (b : T.cell (g y)), ¬ T.Glues a b) : T.point x a = T.realization.pt :=
  Quot.sound (.inr ⟨x, a, ha, h, rfl, rfl⟩)

/-- The interior points of a cell are glued to nothing. -/
theorem not_glues_of_mem_interior {x y : C} {a : T.cell (g x)} {b : T.cell (g y)}
    (ha : a.1 ∈ T.interior (g x)) : ¬ T.Glues a b := by
  rintro ⟨hyx, f, hf⟩
  have h1 := (ha ⟨g y, hyx.trans_le (I.level_le x)⟩).1
  rw [if_pos hyx, hf, if_pos ⟨le_rfl, hyx⟩,
    (I.isBetween_tube f _).1 _ fun h => lt_irrefl _ h.1] at h1
  exact lt_irrefl _ h1.1

/-- Every point of the realisation other than the base point is given by an interior point of the
cell of an object. -/
theorem exists_point_eq (p : T.realization.right) (hp : p ≠ T.realization.pt) :
    ∃ (x : C) (a : T.cell (g x)), a.1 ∈ T.interior (g x) ∧ T.point x a = p := by
  obtain ⟨c, rfl⟩ := Quot.exists_rep p
  rcases c with c | ⟨x, a⟩
  · exact absurd rfl hp
  · change T.point x a ≠ _ at hp
    change ∃ (y : C) (b : T.cell (g y)), b.1 ∈ T.interior (g y) ∧ T.point y b = T.point x a
    induction hm : g x using Nat.strong_induction_on generalizing x with
    | _ m ih =>
      by_cases ha : a.1 ∈ T.interior (g x)
      · exact ⟨x, a, ha, rfl⟩
      · by_cases h : ∃ (y : C) (b : T.cell (g y)), T.Glues a b
        · obtain ⟨y, b, h⟩ := h
          obtain ⟨z, c, hc, h'⟩ := ih (g y) (hm ▸ h.1) y b (h.point_eq ▸ hp) rfl
          exact ⟨z, c, hc, h'.trans h.point_eq.symm⟩
        · exact absurd (point_eq_pt ha fun y b hb => h ⟨y, b, hb⟩) hp

/-- Two points that are identified with the same point are identified with a common point. -/
private theorem confluent (a b c : T.Cells) (hab : T.Rel a b) (hac : T.Rel a c) :
    ∃ e, ReflGen T.Rel b e ∧ ReflTransGen T.Rel c e := by
  rcases hab with ⟨x, y, p, q, h, rfl, rfl⟩ | ⟨x, p, hp, h, rfl, rfl⟩
  · rcases hac with ⟨x', z, p', r, h', h1, rfl⟩ | ⟨x', p', hp', h', h1, rfl⟩
    · cases h1
      rcases lt_trichotomy (g y) (g z) with hyz | hyz | hyz
      · exact ⟨.inr ⟨y, q⟩, .refl, .single (.inl ⟨z, y, r, q, Glues.glues h h' hyz, rfl, rfl⟩)⟩
      · exact ⟨.inr ⟨y, q⟩, .refl, Glues.eq h h' hyz ▸ .refl⟩
      · exact ⟨.inr ⟨z, r⟩, .single (.inl ⟨y, z, q, r, Glues.glues h' h hyz, rfl, rfl⟩), .refl⟩
    · cases h1
      exact absurd h (h' _ _)
  · rcases hac with ⟨x', z, p', r, h', h1, rfl⟩ | ⟨x', p', hp', h', h1, rfl⟩
    · cases h1
      exact absurd h' (h _ _)
    · exact ⟨_, .refl, .refl⟩

private theorem join_of_eq {c c' : T.Cells} (h : Quot.mk T.Rel c = Quot.mk T.Rel c') :
    Join (ReflTransGen T.Rel) c c' := by
  have h1 := equivalence_join_reflTransGen (r := T.Rel) confluent
  exact h1.eqvGen_iff.1
    (EqvGen.mono (fun a b hab => ⟨b, .single hab, .refl⟩) _ _ (Quot.eqvGen_exact h))

private theorem eq_of_reflTransGen {x : C} {a : T.cell (g x)} (ha : a.1 ∈ T.interior (g x))
    {c : T.Cells} (h : ReflTransGen T.Rel (.inr ⟨x, a⟩) c) : c = .inr ⟨x, a⟩ := by
  rcases h.cases_head with h | ⟨b, h, -⟩
  · exact h.symm
  · rcases h with ⟨x', y, p, q, h, h1, rfl⟩ | ⟨x', p, hp, h, h1, rfl⟩
    · cases h1
      exact absurd h (not_glues_of_mem_interior ha)
    · cases h1
      exact absurd ha hp

/-- Different interior points of cells give different points of the realisation. -/
theorem eq_of_point_eq_point {x y : C} {a : T.cell (g x)} {b : T.cell (g y)}
    (ha : a.1 ∈ T.interior (g x)) (hb : b.1 ∈ T.interior (g y)) (h : T.point x a = T.point y b) :
    (⟨x, a⟩ : Σ x : C, T.cell (g x)) = ⟨y, b⟩ := by
  obtain ⟨c, h1, h2⟩ := join_of_eq h
  exact Sum.inr_injective ((eq_of_reflTransGen ha h1).symm.trans (eq_of_reflTransGen hb h2))

/-- The interior points of cells do not give the base point. -/
theorem point_ne_pt {x : C} {a : T.cell (g x)} (ha : a.1 ∈ T.interior (g x)) :
    T.point x a ≠ T.realization.pt := by
  intro h
  obtain ⟨c, h1, h2⟩ := join_of_eq (T := T) (c := .inr ⟨x, a⟩) (c' := .inl PUnit.unit) h
  rw [eq_of_reflTransGen ha h1] at h2
  rcases h2.cases_head with h2 | ⟨b, h2, -⟩
  · cases h2
  · rcases h2 with ⟨x', y, p, q, h, h3, rfl⟩ | ⟨x', p, hp, h, h3, rfl⟩ <;> cases h3

end Thickening

end FlowFraming

end StatementNotions
