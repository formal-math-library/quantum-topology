/-
The rows of a drawing that meet a given family of colours.
-/
import Canon.CategoryTheory.Monoidal.Spherical.GraphEvaluation

/-!
# Rows of a drawing that meet a family of colours

A drawing cut into layers passes through a sequence of rows. For a property `A` of objects we
say that a row is coloured by `A` when some end of it has a colour with that property, and that
a drawing has a coloured row when it factors at such a row. Two factorisations of a drawing are
comparable (`CategoryTheory.Paths.comp_eq_comp`), which makes this predicate additive under
composition and compatible with parallel strands.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w t v u

/-- Two factorisations of a path are comparable. -/
theorem CategoryTheory.Paths.comp_eq_comp {V : Type u} [Quiver.{v} V] {a b b' c : Paths V}
    (f : a ⟶ b) (g : b ⟶ c) (f' : a ⟶ b') (g' : b' ⟶ c) (h : f ≫ g = f' ≫ g') :
    (∃ m, f' = f ≫ m ∧ g = m ≫ g') ∨ ∃ m, f = f' ≫ m ∧ g' = m ≫ g := by
  induction g generalizing b' with
  | nil => exact .inr ⟨g', h, rfl⟩
  | cons g l ih =>
    cases g' with
    | nil => exact .inl ⟨_, h.symm, rfl⟩
    | cons g' l' =>
      change Quiver.Path.cons (V := V) (Quiver.Path.comp (V := V) f g) l =
        Quiver.Path.cons (V := V) (Quiver.Path.comp (V := V) f' g') l' at h
      obtain rfl := Quiver.Path.obj_eq_of_cons_eq_cons h
      have hp := eq_of_heq (Quiver.Path.heq_of_cons_eq_cons h)
      obtain rfl := eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons h)
      obtain ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ := ih f' g' hp
      · exact .inl ⟨m, rfl, rfl⟩
      · exact .inr ⟨m, rfl, rfl⟩

namespace ModifiedTrace

open PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {X : Type w} {K : X → SignedCoupon obj}

variable (obj) in
/-- Some end of the row has a colour in `A`. -/
def IsColoredRow (A : ObjectProperty C) (r : List (L × Bool)) : Prop :=
  ∃ e ∈ r, A (obj e.1)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A row made of two parts is coloured when one of the parts is. -/
theorem isColoredRow_append {A : ObjectProperty C} {p q : List (L × Bool)} :
    IsColoredRow obj A (p ++ q) ↔ IsColoredRow obj A p ∨ IsColoredRow obj A q := by
  simp [IsColoredRow, or_and_right, exists_or]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The empty row is not coloured. -/
theorem not_isColoredRow_nil {A : ObjectProperty C} : ¬ IsColoredRow obj A [] := by
  simp [IsColoredRow]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A row of one end. -/
theorem isColoredRow_singleton {A : ObjectProperty C} {e : L × Bool} :
    IsColoredRow obj A [e] ↔ A (obj e.1) := by
  simp [IsColoredRow]

/-- The drawing factors at a coloured row. -/
def HasColoredRow (A : ObjectProperty C) {a b : Drawings K} (d : a ⟶ b) : Prop :=
  ∃ (r : List (L × Bool)) (f : a ⟶ drawingRow K r) (g : drawingRow K r ⟶ b),
    d = f ≫ g ∧ IsColoredRow obj A r

variable {A : ObjectProperty C} {a b c : Drawings K}

/-- A coloured first row. -/
theorem hasColoredRow_of_left (h : IsColoredRow obj A a) (d : a ⟶ b) : HasColoredRow A d :=
  ⟨a, 𝟙 _, d, (Category.id_comp d).symm, h⟩

/-- A coloured last row. -/
theorem hasColoredRow_of_right (h : IsColoredRow obj A b) (d : a ⟶ b) : HasColoredRow A d :=
  ⟨b, d, 𝟙 _, (Category.comp_id d).symm, h⟩

/-- A composite has a coloured row when one of its two parts has one. -/
theorem hasColoredRow_comp (f : a ⟶ b) (g : b ⟶ c) :
    HasColoredRow A (f ≫ g) ↔ HasColoredRow A f ∨ HasColoredRow A g := by
  constructor
  · rintro ⟨r, f', g', h, hr⟩
    obtain ⟨m, hf, hg⟩ | ⟨m, hf, hg⟩ := Paths.comp_eq_comp f g f' g' h
    · exact .inr ⟨r, m, g', hg, hr⟩
    · exact .inl ⟨r, f', m, hf, hr⟩
  · rintro (⟨r, f', g', rfl, hr⟩ | ⟨r, f', g', rfl, hr⟩)
    · exact ⟨r, f', g' ≫ g, Category.assoc _ _ _, hr⟩
    · exact ⟨r, f ≫ f', g', (Category.assoc _ _ _).symm, hr⟩

/-- An empty drawing has only its row. -/
theorem hasColoredRow_id : HasColoredRow A (𝟙 a) ↔ IsColoredRow obj A a := by
  refine ⟨fun ⟨r, f, g, h, hr⟩ => ?_, fun h => hasColoredRow_of_left h _⟩
  cases g with
  | nil => exact hr
  | cons g l =>
    exact absurd h (Quiver.Path.nil_ne_cons (V := Rows (pieceDom K) (pieceCod K)) _ l)

/-- One layer has only its two rows. -/
theorem hasColoredRow_map_of {x y : Rows (pieceDom K) (pieceCod K)} (l : x ⟶ y) :
    HasColoredRow A ((Paths.of _).map l) ↔ IsColoredRow obj A x ∨ IsColoredRow obj A y := by
  refine ⟨?_, ?_⟩
  · rintro ⟨r, f, g, h, hr⟩
    cases g with
    | nil => exact .inr hr
    | cons g l' =>
      change Quiver.Path.cons (V := Rows (pieceDom K) (pieceCod K)) Quiver.Path.nil l =
        Quiver.Path.cons (Quiver.Path.comp (V := Rows (pieceDom K) (pieceCod K)) f g) l' at h
      obtain rfl := Quiver.Path.obj_eq_of_cons_eq_cons h
      have hp : HasColoredRow A (𝟙 ((Paths.of (Rows (pieceDom K) (pieceCod K))).obj x)) :=
        ⟨r, f, g, eq_of_heq (Quiver.Path.heq_of_cons_eq_cons h), hr⟩
      exact .inl (hasColoredRow_id.1 hp)
  · rintro (h | h)
    · exact hasColoredRow_of_left h _
    · exact hasColoredRow_of_right h _

/-- The rows of a drawing with the strands `p` on its left. -/
theorem hasColoredRow_leftStrands (p : List (L × Bool)) (d : a ⟶ b) :
    HasColoredRow A ((leftStrands p).map d) ↔ IsColoredRow obj A p ∨ HasColoredRow A d := by
  refine Paths.induction (fun {a b} d => HasColoredRow (K := K) A ((leftStrands p).map d) ↔
    IsColoredRow obj A p ∨ HasColoredRow A d) ?_ ?_ d
  · intro v
    rw [CategoryTheory.Functor.map_id]
    exact (hasColoredRow_id.trans (isColoredRow_append (obj := obj))).trans
      (or_congr Iff.rfl hasColoredRow_id.symm)
  · intro x y z d l ih
    rw [Functor.map_comp, hasColoredRow_comp, hasColoredRow_comp, ih, hasColoredRow_map_of]
    refine (or_congr Iff.rfl ((hasColoredRow_map_of (leftStrandsHom p l)).trans
      (or_congr isColoredRow_append isColoredRow_append))).trans ?_
    tauto

/-- The rows of a drawing with the strands `q` on its right. -/
theorem hasColoredRow_rightStrands (q : List (L × Bool)) (d : a ⟶ b) :
    HasColoredRow A ((rightStrands q).map d) ↔ HasColoredRow A d ∨ IsColoredRow obj A q := by
  refine Paths.induction (fun {a b} d => HasColoredRow (K := K) A ((rightStrands q).map d) ↔
    HasColoredRow A d ∨ IsColoredRow obj A q) ?_ ?_ d
  · intro v
    rw [CategoryTheory.Functor.map_id]
    exact (hasColoredRow_id.trans (isColoredRow_append (obj := obj))).trans
      (or_congr hasColoredRow_id.symm Iff.rfl)
  · intro x y z d l ih
    rw [Functor.map_comp, hasColoredRow_comp, hasColoredRow_comp, ih, hasColoredRow_map_of]
    refine (or_congr Iff.rfl ((hasColoredRow_map_of (rightStrandsHom q l)).trans
      (or_congr isColoredRow_append isColoredRow_append))).trans ?_
    tauto

end ModifiedTrace
