/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.State

/-!
# Deleting and filling points of a state

A family of point sets of the tetrahedra that respects the gluing can be deleted from a state and
can be filled in.  Filling is deleting from the other side.

* `NormalSurfaces.IsGlueInvariant`: a family of point sets respects the gluing.
* `NormalSurfaces.pointClass`: the points glued to a given one.
* `NormalSurfaces.State.restrict`, `NormalSurfaces.State.fill`: deleting and filling.
* `NormalSurfaces.State.fill_le_iff`: filling gives the least larger state with the points
  coloured.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- A family of point sets of the tetrahedra respects the gluing. -/
def IsGlueInvariant (g : TetrahedralGluing τ) (P : τ → Set (Point N)) : Prop :=
  ∀ (f : τ × Fin 4) (p : Point N), p.OnFace f.2 →
    (p ∈ P f.1 ↔ p.map (g.vertexMap f) ∈ P (g.partner f).1)

/-- One identification of the points of two tetrahedra. -/
def PointGlued (g : TetrahedralGluing τ) (x y : τ × Point N) : Prop :=
  ∃ a, x.2.OnFace a ∧ y = ((g.partner (x.1, a)).1, x.2.map (g.vertexMap (x.1, a)))

/-- The points glued to a given point of a tetrahedron, as a family of point sets. -/
def pointClass (g : TetrahedralGluing τ) (x : τ × Point N) (t : τ) : Set (Point N) :=
  {p | Relation.EqvGen (PointGlued g) x (t, p)}

/-- A point lies in its class. -/
theorem mem_pointClass_self (x : τ × Point N) : x.2 ∈ pointClass g x x.1 :=
  Relation.EqvGen.refl x

/-- A class respects the gluing. -/
theorem isGlueInvariant_pointClass (x : τ × Point N) : IsGlueInvariant g (pointClass g x) :=
  fun f p hp =>
    have h : PointGlued g (f.1, p) ((g.partner f).1, p.map (g.vertexMap f)) := ⟨f.2, hp, rfl⟩
    ⟨fun e => Relation.EqvGen.trans _ _ _ e (Relation.EqvGen.rel _ _ h),
      fun e => Relation.EqvGen.trans _ _ _ e
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h))⟩

/-- A union of families that respect the gluing respects it. -/
theorem IsGlueInvariant.iUnion {ι : Sort*} {P : ι → τ → Set (Point N)}
    (h : ∀ i, IsGlueInvariant g (P i)) : IsGlueInvariant g fun t => ⋃ i, P i t := fun f p hp => by
  simp only [Set.mem_iUnion]
  exact exists_congr fun i => h i f p hp

namespace State

variable (Q : State g N) {P : τ → Set (Point N)}

/-- A state with some of its points deleted. -/
def restrict (P : τ → Set (Point N)) (hP : IsGlueInvariant g P) : State g N where
  pts t := Q.pts t \ P t
  rel f p q := Q.rel f p q ∧ p ∉ P f.1 ∧ q ∉ P f.1
  mem_map f p hp := and_congr (Q.mem_map f p hp) (not_congr (hP f p hp))
  rel_map f p q h := ⟨Q.rel_map f p q h.1, fun e => h.2.1 ((hP f p (Q.rel_mem' h.1).1).2 e),
    fun e => h.2.2 ((hP f q (Q.rel_mem' h.1).2.1).2 e)⟩
  rel_mem f p q h := ⟨(Q.rel_mem f p q h.1).1, (Q.rel_mem f p q h.1).2, h.2.1⟩
  rel_refl f p hp h := ⟨Q.rel_refl f p hp h.1, h.2, h.2⟩
  rel_symm f p q h := ⟨Q.rel_symm f p q h.1, h.2.2, h.2.1⟩
  rel_trans f p q r h h' := ⟨Q.rel_trans f p q r h.1 h'.1, h.2.1, h'.2.2⟩
  rel_adj f p q hp hq ha h h' := ⟨Q.rel_adj f p q hp hq ha h.1 h'.1, h.2, h'.2⟩
  noncrossing f p q r s h h' hc := ⟨Q.noncrossing f p q r s h.1 h'.1 hc, h.2.1, h'.2.1⟩

/-- Deleting points makes a state smaller. -/
theorem restrict_le (hP : IsGlueInvariant g P) : Q.restrict P hP ≤ Q :=
  ⟨fun _ _ h => h.1, fun _ _ _ h => h.1⟩

/-- The greatest smaller state without the deleted points is the restriction. -/
theorem le_restrict_iff (hP : IsGlueInvariant g P) {R : State g N} :
    R ≤ Q.restrict P hP ↔ R ≤ Q ∧ ∀ t, Disjoint (R.pts t) (P t) := by
  refine ⟨fun h => ⟨h.trans (Q.restrict_le hP),
    fun t => Set.disjoint_left.2 fun p hp => (h.1 t hp).2⟩, fun h => ⟨fun t p hp => ?_, ?_⟩⟩
  · exact ⟨h.1.1 t hp, Set.disjoint_left.1 (h.2 t) hp⟩
  · exact fun f p q e => ⟨h.1.2 f p q e, Set.disjoint_left.1 (h.2 f.1) (R.rel_mem' e).2.2.1,
      Set.disjoint_left.1 (h.2 f.1) (R.rel_mem' e).2.2.2⟩

/-- A state with some uncoloured points filled in. -/
def fill (P : τ → Set (Point N)) (hP : IsGlueInvariant g P) : State g N :=
  (Q.dual.restrict P hP).dual

/-- The coloured points after filling. -/
@[simp]
theorem mem_fill_pts (hP : IsGlueInvariant g P) {t : τ} {p : Point N} :
    p ∈ (Q.fill P hP).pts t ↔ p ∈ Q.pts t ∨ p ∈ P t := by
  change p ∈ ((Q.pts t)ᶜ \ P t)ᶜ ↔ _
  simp only [Set.mem_compl_iff, Set.mem_sdiff]
  tauto

/-- The other side after filling is the other side without the filled points. -/
theorem dual_fill (hP : IsGlueInvariant g P) : (Q.fill P hP).dual = Q.dual.restrict P hP :=
  dual_dual _

/-- Filling gives the least larger state in which the points are coloured. -/
theorem fill_le_iff (hP : IsGlueInvariant g P) {R : State g N} :
    Q.fill P hP ≤ R ↔ Q ≤ R ∧ ∀ t, P t ⊆ R.pts t := by
  have h : Q.fill P hP ≤ R ↔ R.dual ≤ Q.dual.restrict P hP := by
    constructor
    · exact fun h => by simpa [dual_fill] using dual_anti h
    · exact fun h => by simpa [fill] using dual_anti h
  have h' : R.dual ≤ Q.dual ↔ Q ≤ R :=
    ⟨fun h => by simpa using dual_anti h, fun h => dual_anti h⟩
  have h'' : ∀ t, Disjoint (R.dual.pts t) (P t) ↔ P t ⊆ R.pts t := fun t =>
    Set.disjoint_compl_left_iff_subset
  rw [h, le_restrict_iff, h', forall_congr' h'']

/-- Filling makes a state larger. -/
theorem le_fill (hP : IsGlueInvariant g P) : Q ≤ Q.fill P hP :=
  ((Q.fill_le_iff hP).1 le_rfl).1

end State

end NormalSurfaces
