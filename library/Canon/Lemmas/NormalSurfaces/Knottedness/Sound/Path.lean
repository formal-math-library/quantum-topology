/-
Walks in the lakes with their two ends.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Trivial
import Mathlib.Data.List.Rotate

/-!
# Paths

A path is a list of crossed darts with the regions where it begins and ends. The closed walks are
the paths that come back; paths are joined and reversed, and going round a vertex is a path whose
value telescopes.

## Main definitions

* `PatternedComplex.IsPath`, `PatternedComplex.revPath`, `PatternedComplex.turnPath`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable (C : PatternedComplex) {H : Type*} [Group H]

/-- The listed crossings lead from the region of `x` to that of `y`. -/
def IsPath : Fin C.size → List (Fin C.size) → Fin C.size → Prop
  | x, [], y => C.SameRegion x y
  | x, d :: l, y => C.SameRegion x d ∧ IsPath (C.boundaryMate d) l y

/-- The crossings of a path taken backwards. -/
noncomputable def revPath (l : List (Fin C.size)) : List (Fin C.size) :=
  (l.map C.boundaryMate).reverse

/-- The crossings round a vertex from a corner, `n` of them. -/
noncomputable def turnPath (x : Fin C.size) : ℕ → List (Fin C.size)
  | 0 => []
  | n + 1 => x :: turnPath (C.turn x) n

variable {C}

/-- The empty path stays in a region. -/
@[simp]
theorem isPath_nil {x y : Fin C.size} : C.IsPath x [] y ↔ C.SameRegion x y :=
  Iff.rfl

/-- A path goes on from the dart across. -/
@[simp]
theorem isPath_cons {x y d : Fin C.size} {l : List (Fin C.size)} :
    C.IsPath x (d :: l) y ↔ C.SameRegion x d ∧ C.IsPath (C.boundaryMate d) l y :=
  Iff.rfl

/-- A path may begin anywhere in its first region. -/
theorem IsPath.congr_left {x x' y : Fin C.size} {l : List (Fin C.size)}
    (h : C.SameRegion x' x) (hl : C.IsPath x l y) : C.IsPath x' l y := by
  cases l with
  | nil => exact h.trans hl
  | cons d l => exact ⟨h.trans hl.1, hl.2⟩

/-- A path may end anywhere in its last region. -/
theorem IsPath.congr_right {x y y' : Fin C.size} {l : List (Fin C.size)}
    (h : C.SameRegion y y') (hl : C.IsPath x l y) : C.IsPath x l y' := by
  induction l generalizing x with
  | nil => exact hl.trans h
  | cons d l ih => exact ⟨hl.1, ih hl.2⟩

/-- Two paths one after the other. -/
theorem isPath_append {x y : Fin C.size} {l m : List (Fin C.size)} :
    C.IsPath x (l ++ m) y ↔ ∃ z, C.IsPath x l z ∧ C.IsPath z m y := by
  induction l generalizing x with
  | nil =>
    exact ⟨fun h => ⟨x, Perm.SameCycle.refl _ _, h⟩, fun ⟨_, hxz, h⟩ => h.congr_left hxz⟩
  | cons d l ih =>
    simp only [List.cons_append, isPath_cons, ih]
    exact ⟨fun ⟨h, z, hl, hm⟩ => ⟨z, ⟨h, hl⟩, hm⟩, fun ⟨z, ⟨h, hl⟩, hm⟩ => ⟨h, z, hl, hm⟩⟩

/-- Two paths one after the other. -/
theorem IsPath.append {x y z : Fin C.size} {l m : List (Fin C.size)} (hl : C.IsPath x l z)
    (hm : C.IsPath z m y) : C.IsPath x (l ++ m) y :=
  isPath_append.2 ⟨z, hl, hm⟩

/-- A closed path may begin at any of its crossings. -/
theorem exists_isPath_append_comm {x : Fin C.size} {l m : List (Fin C.size)}
    (h : C.IsPath x (l ++ m) x) : ∃ z, C.IsPath z (m ++ l) z := by
  obtain ⟨z, hl, hm⟩ := isPath_append.1 h
  exact ⟨z, hm.append hl⟩

/-- The path backwards. -/
theorem IsPath.reverse {x y : Fin C.size} {l : List (Fin C.size)} (hl : C.IsPath x l y) :
    C.IsPath y (C.revPath l) x := by
  induction l generalizing x with
  | nil => exact hl.symm
  | cons d l ih =>
    refine IsPath.congr_right hl.1.symm ?_
    simp only [revPath, List.map_cons, List.reverse_cons]
    exact (ih hl.2).append ⟨Perm.SameCycle.refl _ _, by
      rw [boundaryMate_boundaryMate]
      exact Perm.SameCycle.refl _ _⟩

/-- The walks are the closed paths in the lakes. -/
theorem isWalk_iff {l : List (Fin C.size)} :
    C.IsWalk l ↔ (∀ d ∈ l, C.kind d = .lake) ∧ (l = [] ∨ ∃ x, C.IsPath x l x) := by
  have key : ∀ (d y : Fin C.size) (t : List (Fin C.size)),
      (∀ p ∈ (d :: t).zip (t ++ [y]), C.SameRegion (C.boundaryMate p.1) p.2) ↔
        C.IsPath (C.boundaryMate d) t y := by
    intro d y t
    induction t generalizing d with
    | nil => simp
    | cons e t ih =>
      simp only [List.cons_append, List.zip_cons_cons, List.forall_mem_cons, ih, isPath_cons]
  refine and_congr_right fun _ => ?_
  cases l with
  | nil => simp
  | cons d t =>
    rw [List.rotate_cons_succ, List.rotate_zero, key]
    refine ⟨fun h => Or.inr ⟨d, Perm.SameCycle.refl _ _, h⟩, ?_⟩
    rintro (h | ⟨x, hxd, h⟩)
    · simp at h
    · exact h.congr_right hxd

/-- Walks may begin at any of their crossings. -/
theorem IsWalk.rotate {l : List (Fin C.size)} (hl : C.IsWalk l) (n : ℕ) :
    C.IsWalk (l.rotate n) := by
  rcases eq_or_ne l [] with rfl | hne
  · simpa using hl
  obtain ⟨hk, h⟩ := isWalk_iff.1 hl
  obtain ⟨x, hx⟩ := h.resolve_left hne
  refine isWalk_iff.2 ⟨fun d hd => hk d (List.mem_rotate.1 hd), Or.inr ?_⟩
  rw [← List.rotate_mod, List.rotate_eq_drop_append_take (Nat.mod_lt _
    (List.length_pos_of_ne_nil hne)).le]
  exact exists_isPath_append_comm (by rwa [List.take_append_drop])

/-- A path backwards has the inverse value. -/
theorem walkValue_revPath (q : Fin C.size → H) {l : List (Fin C.size)}
    (hl : ∀ d ∈ l, C.crossing q (C.boundaryMate d) * C.crossing q d = 1) :
    C.walkValue q (C.revPath l) = (C.walkValue q l)⁻¹ := by
  induction l with
  | nil => simp [revPath]
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    have e : C.revPath (d :: l) = C.revPath l ++ [C.boundaryMate d] := by simp [revPath]
    rw [e, walkValue_append, ih hl.2, walkValue_cons, walkValue_cons, walkValue_nil, mul_one,
      mul_inv_rev, eq_inv_of_mul_eq_one_left hl.1]

/-- The path round a vertex leads to the corner where it stops. -/
theorem isPath_turnPath (x : Fin C.size) (n : ℕ) :
    C.IsPath x (C.turnPath x n) ((C.turn ^ n) x) := by
  induction n generalizing x with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih =>
    refine ⟨Perm.SameCycle.refl _ _, IsPath.congr_left ?_ ?_ (x := C.turn x)⟩
    · exact ⟨1, by simp [turn_apply]⟩
    · rw [pow_succ, Perm.mul_apply]
      exact ih _

/-- Round a vertex the value telescopes. -/
theorem walkValue_turnPath (q : Fin C.size → H) (x : Fin C.size) (n : ℕ) :
    C.walkValue q (C.turnPath x n) = q x * (q ((C.turn ^ n) x))⁻¹ := by
  induction n generalizing x with
  | zero => simp [turnPath]
  | succ n ih =>
    rw [turnPath, walkValue_cons, ih, pow_succ, Perm.mul_apply, crossing]
    group

/-- The crossings round a vertex. -/
theorem mem_turnPath {x d : Fin C.size} {n : ℕ} :
    d ∈ C.turnPath x n ↔ ∃ i < n, d = (C.turn ^ i) x := by
  induction n generalizing x with
  | zero => simp [turnPath]
  | succ n ih =>
    simp only [turnPath, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨i + 1, by omega, by rw [pow_succ, Perm.mul_apply]⟩
    · rintro ⟨_ | i, hi, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, by omega, by rw [pow_succ, Perm.mul_apply]⟩

/-- The corners of the boundary go round to corners of the boundary. -/
theorem kind_turn_ne_iff (d : Fin C.size) : C.kind (C.turn d) ≠ .glued ↔ C.kind d ≠ .glued := by
  rw [turn_apply, kind_next_ne_iff]
  refine ⟨fun h hd => h (by rw [boundaryMate_of_glued hd, hd]), kind_boundaryMate_ne⟩

end NormalSurfaces.Knottedness.PatternedComplex
