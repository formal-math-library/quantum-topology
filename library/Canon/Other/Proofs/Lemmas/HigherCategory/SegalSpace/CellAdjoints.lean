import Canon.Other.Proofs.HigherCategory.SegalSpace.Adjoint

/-!
# Cells with adjoints

A vertex at the index `([1], …, [1], [0], …, [0])` with `k` ones is a `k`-morphism with ends given
only up to paths. It has a right, or a left, adjoint when some morphism of an iterated space of
morphisms in its component has one there.

## Main definitions

* `Canon.MultiSimplex.cell`: the index of `k`-morphisms.
* `Canon.MultiSimplicialSpace.HasRightAdjointAt`, `HasLeftAdjointAt`, `HasAdjointsAt`: cells with
  a right, a left adjoint, with both.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

/-- The index of `k`-morphisms: `[1]` in the first `k` directions and `[0]` in the others. -/
def MultiSimplex.cell : ℕ → (n : ℕ) → MultiSimplex n
  | 0, n => MultiSimplex.zero n
  | _ + 1, 0 => MultiSimplex.zero 0
  | k + 1, n + 1 => (MultiSimplex.cons n).obj (⦋1⦌, MultiSimplex.cell k n)

/-- The entries of the index of `k`-morphisms. -/
theorem MultiSimplex.cell_len (k n : ℕ) (i : Fin n) :
    (MultiSimplex.cell k n i).len = if (i : ℕ) < k then 1 else 0 := by
  induction k generalizing n with
  | zero => simp [MultiSimplex.cell, MultiSimplex.zero]
  | succ k ih =>
    cases n with
    | zero => exact i.elim0
    | succ n =>
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · rfl
      · rw [show MultiSimplex.cell (k + 1) (n + 1) i.succ = MultiSimplex.cell k n i from rfl, ih]
        simp

namespace MultiSimplicialSpace

/-- A property of 1-morphisms, asked of the `k`-morphism `c`: some 1-morphism in its component has
it, or, for `k ≥ 2`, some `(k - 1)`-morphism of a space of morphisms in its component. There is no
condition for `k = 0` and for `k ≥ n`, where adjoints are not defined. -/
def HoldsAt (P : ∀ {m : ℕ} {X : MultiSimplicialSpace.{u} (m + 2)} {x y : X.Object},
      (Hom x y).Object → Prop) :
    ∀ (k : ℕ) {n : ℕ} (X : MultiSimplicialSpace.{u} n),
      (X.obj (op (MultiSimplex.cell k n))) _⦋0⦌ → Prop
  | 0, _, _, _ => True
  | _ + 1, 0, _, _ => True
  | 1, 1, _, _ => True
  | 1, _ + 2, X, c => ∃ (x y : X.Object) (f : (Hom x y).Object),
      SSet.π₀.mk f.1 = SSet.π₀.mk c ∧ P f
  | k + 2, _ + 1, X, c => ∃ (x y : X.Object)
      (d : ((Hom x y).obj (op (MultiSimplex.cell (k + 1) _))) _⦋0⦌),
      SSet.π₀.mk (((homι x y).app _).app _ d) = SSet.π₀.mk c ∧ HoldsAt P (k + 1) (Hom x y) d

/-- A property asked of a `k`-morphism only depends on its component. -/
theorem HoldsAt.congr {P : ∀ {m : ℕ} {X : MultiSimplicialSpace.{u} (m + 2)} {x y : X.Object},
      (Hom x y).Object → Prop} {k n : ℕ} {X : MultiSimplicialSpace.{u} n}
    {c c' : (X.obj (op (MultiSimplex.cell k n))) _⦋0⦌}
    (e : SSet.π₀.mk c = SSet.π₀.mk c') (h : HoldsAt P k X c) : HoldsAt P k X c' := by
  match k, n with
  | 0, _ => exact trivial
  | 1, 0 => exact trivial
  | 1, 1 => exact trivial
  | _ + 2, 0 => exact trivial
  | 1, _ + 2 =>
    rw [HoldsAt] at h ⊢
    obtain ⟨x, y, f, hf, h⟩ := h
    exact ⟨x, y, f, hf.trans e, h⟩
  | _ + 2, _ + 1 =>
    rw [HoldsAt] at h ⊢
    obtain ⟨x, y, d, hd, h⟩ := h
    exact ⟨x, y, d, hd.trans e, h⟩

/-- The `k`-morphism `c` has a right adjoint. -/
abbrev HasRightAdjointAt (k : ℕ) {n : ℕ} (X : MultiSimplicialSpace.{u} n)
    (c : (X.obj (op (MultiSimplex.cell k n))) _⦋0⦌) : Prop :=
  HoldsAt (fun f ↦ ∃ g, IsAdjointPair f g) k X c

/-- The `k`-morphism `c` has a left adjoint. -/
abbrev HasLeftAdjointAt (k : ℕ) {n : ℕ} (X : MultiSimplicialSpace.{u} n)
    (c : (X.obj (op (MultiSimplex.cell k n))) _⦋0⦌) : Prop :=
  HoldsAt (fun f ↦ ∃ g, IsAdjointPair g f) k X c

/-- The `k`-morphism `c` has both adjoints. -/
abbrev HasAdjointsAt (k : ℕ) {n : ℕ} (X : MultiSimplicialSpace.{u} n)
    (c : (X.obj (op (MultiSimplex.cell k n))) _⦋0⦌) : Prop :=
  HasRightAdjointAt k X c ∧ HasLeftAdjointAt k X c

end MultiSimplicialSpace

end Canon
