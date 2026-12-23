/-
Sequences of non-identity morphisms of the category `2^n_+` and of the cube.
-/
import Canon.Lemmas.Burnside.CubeFace
import Canon.Lemmas.Burnside.CubePlusOrder
import Canon.Lemmas.StatementNotions.KhovanovFlow.ChainExists

/-!
# Sequences of morphisms of the category `2^n_+` and of the cube

The functor from the category `2^n_+` to the cube category sends the further object `∗` to the
vertex `(0, …, 0)`. So the sequences of non-identity morphisms of `2^n_+` from a vertex `u` to an
object `z` other than `u` are the same as the sequences of non-identity morphisms of the cube from
`u` to the vertex under `z`.

## Main results

* `StatementNotions.KhovanovFlow.noIdentity_mapPath`, `StatementNotions.KhovanovFlow.eq_of_mapPath_eq`,
  `StatementNotions.KhovanovFlow.exists_mapPath_eq`: the sequences of the two categories.
-/

open CategoryTheory Burnside Burnside.CubePlus

namespace StatementNotions.KhovanovFlow

variable {n : ℕ}

/-- The vertex `(0, …, 0)` of the cube. -/
abbrev bottom (n : ℕ) : Cube n :=
  ⟨fun _ => false⟩

/-- The morphism of the cube from a vertex to `(0, …, 0)`. -/
def toBottom (u : Cube n) : u ⟶ bottom n :=
  ⟨⟨fun _ => Bool.false_le _⟩⟩

/-- An object of `2^n_+` with a morphism to a different object is a vertex. -/
theorem exists_eq_vertex {y z : CubePlus n} (f : y ⟶ z) (hf : ∀ h, f ≠ eqToHom h) :
    ∃ w, y = vertex w := by
  cases y with
  | vertex w => exact ⟨w, rfl⟩
  | star =>
    cases z with
    | vertex v => exact f.down.down.elim
    | star => exact absurd (Subsingleton.elim _ _) (hf rfl)

/-- A non-identity morphism of `2^n_+` lies over a non-identity morphism of the cube. -/
theorem map_toCube_ne_eqToHom {y z : CubePlus n} (f : y ⟶ z) (hf : ∀ h, f ≠ eqToHom h) (h) :
    (toCube n).map f ≠ eqToHom h := by
  obtain ⟨w, rfl⟩ := exists_eq_vertex f hf
  intro _
  cases z with
  | vertex v => exact hf (congrArg vertex h) (Subsingleton.elim _ _)
  | star => exact f.down.down h

/-- A sequence of non-identity morphisms of `2^n_+` lies over such a sequence of the cube. -/
theorem noIdentity_mapPath {x z : CubePlus n} (p : Quiver.Path x z) (hp : NoIdentity p) :
    NoIdentity ((toCube n).toPrefunctor.mapPath p) := by
  induction p with
  | nil => exact noIdentity_nil _
  | cons p f ih =>
    rw [noIdentity_cons] at hp
    exact (noIdentity_cons _ _).mpr ⟨ih hp.1, map_toCube_ne_eqToHom f hp.2⟩

/-- Two sequences of non-identity morphisms of `2^n_+` with the same ends over the same sequence of
the cube are equal. -/
theorem eq_of_mapPath_eq {x z : CubePlus n} (p : Quiver.Path x z) : ∀ p' : Quiver.Path x z,
    NoIdentity p → NoIdentity p' →
    (toCube n).toPrefunctor.mapPath p = (toCube n).toPrefunctor.mapPath p' → p = p' := by
  induction p with
  | nil =>
    intro p' _ _ h
    have := congrArg Quiver.Path.length h
    rw [length_mapPath, length_mapPath] at this
    exact (Quiver.Path.eq_nil_of_length_zero p' this.symm).symm
  | @cons y z p f ih =>
    intro p' hp hp' h
    cases p' with
    | nil =>
      have := congrArg Quiver.Path.length h
      rw [length_mapPath, length_mapPath] at this
      exact absurd this (Nat.succ_ne_zero _)
    | @cons y' _ p' f' =>
      rw [noIdentity_cons] at hp hp'
      obtain ⟨w, rfl⟩ := exists_eq_vertex f hp.2
      obtain ⟨w', rfl⟩ := exists_eq_vertex f' hp'.2
      rw [Prefunctor.mapPath_cons, Prefunctor.mapPath_cons] at h
      obtain rfl : w = w' := Quiver.Path.obj_eq_of_cons_eq_cons h
      obtain rfl : f = f' := Subsingleton.elim _ _
      rw [ih p' hp.1 hp'.1 (eq_of_heq (Quiver.Path.heq_of_cons_eq_cons h))]

/-- Every sequence of non-identity morphisms of the cube lies under such a sequence of `2^n_+`
between two vertices. -/
theorem exists_mapPath_eq_vertex {u v : Cube n} (p : Quiver.Path u v) (hp : NoIdentity p) :
    ∃ q : Quiver.Path (vertex u) (vertex v), NoIdentity q ∧
      (toCube n).toPrefunctor.mapPath q = p := by
  induction p with
  | nil => exact ⟨Quiver.Path.nil, noIdentity_nil _, rfl⟩
  | @cons v w p f ih =>
    rw [noIdentity_cons] at hp
    obtain ⟨q, hq, rfl⟩ := ih hp.1
    refine ⟨q.cons (⟨⟨⟨f⟩⟩⟩ : vertex v ⟶ vertex w), (noIdentity_cons _ _).mpr ⟨hq, ?_⟩, ?_⟩
    · intro h _
      obtain rfl : v = w := Option.some.inj h
      exact hp.2 rfl (Subsingleton.elim _ _)
    · exact congrArg (Quiver.Path.cons _) (Subsingleton.elim _ _)

/-- Every nonempty sequence of non-identity morphisms of the cube from `u` to the vertex under an
object `z` of `2^n_+` lies under such a sequence from `u` to `z`. -/
theorem exists_mapPath_eq {u : Cube n} {z : CubePlus n} (p : Quiver.Path u (toVertex z))
    (hp : NoIdentity p) (h0 : 0 < p.length) :
    ∃ q : Quiver.Path (vertex u) z, NoIdentity q ∧ (toCube n).toPrefunctor.mapPath q = p := by
  cases z with
  | vertex v => exact exists_mapPath_eq_vertex p hp
  | star =>
    cases p with
    | nil => exact absurd h0 (lt_irrefl 0)
    | @cons v _ p f =>
      rw [noIdentity_cons] at hp
      obtain ⟨q, hq, rfl⟩ := exists_mapPath_eq_vertex p hp.1
      refine ⟨q.cons (⟨⟨fun h => hp.2 h (Subsingleton.elim _ _)⟩⟩ : vertex v ⟶ star),
        (noIdentity_cons _ _).mpr ⟨hq, fun h => nomatch h⟩, ?_⟩
      exact congrArg (Quiver.Path.cons _) (Subsingleton.elim _ _)

end StatementNotions.KhovanovFlow
