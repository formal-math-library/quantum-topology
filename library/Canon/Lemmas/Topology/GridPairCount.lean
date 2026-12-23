import Canon.Topology.Knot.Grid.Grading
import Mathlib.Tactic.Linarith

/-!
# Pair counts of grid states and markings

The counts `Grid.countI` between the point sets of a grid state and of the `O`-markings, which
have rational coordinates, are rewritten as counts of pairs of columns, on which `decide` works.
-/

namespace Grid

variable {n : ℕ}

/-- The pair count of two injective families of points indexed by `Fin n` is the number of pairs
of indices `(i, j)` for which the point `f i` lies strictly below and to the left of `g j`. -/
theorem countI_image (f g : Fin n → ℚ × ℚ) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    countI (Finset.univ.image f) (Finset.univ.image g) =
      (Finset.univ.filter fun p : Fin n × Fin n =>
        (f p.1).1 < (g p.2).1 ∧ (f p.1).2 < (g p.2).2).card := by
  classical
  rw [countI, ← Finset.prodMap_image_product, Finset.filter_image,
    Finset.card_image_of_injective _ (hf.prodMap hg), Finset.univ_product_univ]
  rfl

/-- The points `(i, x i)` of a grid state are distinct. -/
theorem statePoint_injective (x : Equiv.Perm (Fin n)) :
    Function.Injective fun i : Fin n => (((i : ℕ) : ℚ), ((x i : ℕ) : ℚ)) := fun i j h => by
  have h1 := congrArg Prod.fst h
  exact Fin.ext (Nat.cast_injective h1)

/-- The centres `(i + 1/2, O i + 1/2)` of the squares marked `O` are distinct. -/
theorem oPoint_injective (G : GridDiagram n) :
    Function.Injective fun i : Fin n => (((i : ℕ) : ℚ) + 1 / 2, ((G.O i : ℕ) : ℚ) + 1 / 2) :=
  fun i j h => by
  have h1 := congrArg Prod.fst h
  exact Fin.ext (Nat.cast_injective (add_right_cancel h1))

/-- `I(x, y)` for two grid states counts the pairs of columns `i < j` with `x i < y j`. -/
theorem countI_statePoints_statePoints (x y : Equiv.Perm (Fin n)) :
    countI (statePoints x) (statePoints y) =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ x p.1 < y p.2).card := by
  rw [statePoints, statePoints, countI_image _ _ (statePoint_injective x) (statePoint_injective y)]
  refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
  simp only [Nat.cast_lt, Fin.lt_def]

/-- `I(x, O)` counts the pairs `(i, j)` with `i ≤ j` and `x i ≤ O j`: a lattice point lies
strictly below and to the left of the centre of a unit square exactly when it lies weakly below
and to the left of the lower left corner of that square. -/
theorem countI_statePoints_oPoints (G : GridDiagram n) (x : Equiv.Perm (Fin n)) :
    countI (statePoints x) (oPoints G) =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2 ∧ x p.1 ≤ G.O p.2).card := by
  rw [statePoints, oPoints, countI_image _ _ (statePoint_injective x) (oPoint_injective G)]
  refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
  have key : ∀ a b : ℕ, ((a : ℚ) < (b : ℚ) + 1 / 2) ↔ a ≤ b := fun a b => by
    constructor
    · intro h
      by_contra hlt
      have h2 : ((b : ℚ) + 1) ≤ (a : ℚ) := by exact_mod_cast Nat.lt_of_not_le hlt
      linarith
    · intro h
      have h2 : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast h
      linarith
  simp only [key, Fin.le_def]

/-- `I(O, x)` counts the pairs `(i, j)` with `i < j` and `O i < x j`. -/
theorem countI_oPoints_statePoints (G : GridDiagram n) (x : Equiv.Perm (Fin n)) :
    countI (oPoints G) (statePoints x) =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.O p.1 < x p.2).card := by
  rw [statePoints, oPoints, countI_image _ _ (oPoint_injective G) (statePoint_injective x)]
  refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
  have key : ∀ a b : ℕ, ((a : ℚ) + 1 / 2 < (b : ℚ)) ↔ a < b := fun a b => by
    constructor
    · intro h
      by_contra hlt
      have h2 : (b : ℚ) ≤ (a : ℚ) := by exact_mod_cast Nat.le_of_not_lt hlt
      linarith
    · intro h
      have h2 : (a : ℚ) + 1 ≤ (b : ℚ) := by exact_mod_cast h
      linarith
  simp only [key, Fin.lt_def]

/-- `I(O, O)` counts the pairs of columns `i < j` with `O i < O j`. -/
theorem countI_oPoints_oPoints (G : GridDiagram n) :
    countI (oPoints G) (oPoints G) =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.O p.1 < G.O p.2).card := by
  rw [oPoints, countI_image _ _ (oPoint_injective G) (oPoint_injective G)]
  refine congrArg Finset.card (Finset.filter_congr fun p _ => ?_)
  simp only [add_lt_add_iff_right, Nat.cast_lt, Fin.lt_def]

end Grid

namespace GridDiagram

/-- The grid diagram of grid number `2` with `O` on the diagonal and `X` off it, a diagram of the
unknot. -/
def diagonalTwo : GridDiagram 2 where
  O := 1
  X := Equiv.swap 0 1
  ne := by decide

end GridDiagram

namespace Grid

open GridDiagram

/-- On two columns, `I(x, x) = 1` for the identity state `x`. -/
theorem countI_statePoints_one_two :
    countI (statePoints (1 : Equiv.Perm (Fin 2))) (statePoints (1 : Equiv.Perm (Fin 2))) = 1 := by
  rw [countI_statePoints_statePoints]
  decide

/-- On two columns, `I(x, x) = 0` for the state `x` that exchanges the two rows. -/
theorem countI_statePoints_swap_two :
    countI (statePoints (Equiv.swap (0 : Fin 2) 1)) (statePoints (Equiv.swap (0 : Fin 2) 1)) =
      0 := by
  rw [countI_statePoints_statePoints]
  decide

/-- `I(x, O) = 3` for the identity state on `GridDiagram.diagonalTwo`. -/
theorem countI_statePoints_one_oPoints_diagonalTwo :
    countI (statePoints (1 : Equiv.Perm (Fin 2))) (oPoints diagonalTwo) = 3 := by
  rw [countI_statePoints_oPoints]
  decide

/-- `I(O, x) = 1` for the identity state on `GridDiagram.diagonalTwo`. -/
theorem countI_oPoints_diagonalTwo_statePoints_one :
    countI (oPoints diagonalTwo) (statePoints (1 : Equiv.Perm (Fin 2))) = 1 := by
  rw [countI_oPoints_statePoints]
  decide

/-- `I(x, O) = 2` for the exchanging state on `GridDiagram.diagonalTwo`. -/
theorem countI_statePoints_swap_oPoints_diagonalTwo :
    countI (statePoints (Equiv.swap (0 : Fin 2) 1)) (oPoints diagonalTwo) = 2 := by
  rw [countI_statePoints_oPoints]
  decide

/-- `I(O, x) = 0` for the exchanging state on `GridDiagram.diagonalTwo`. -/
theorem countI_oPoints_diagonalTwo_statePoints_swap :
    countI (oPoints diagonalTwo) (statePoints (Equiv.swap (0 : Fin 2) 1)) = 0 := by
  rw [countI_oPoints_statePoints]
  decide

/-- `I(O, O) = 1` on `GridDiagram.diagonalTwo`. -/
theorem countI_oPoints_oPoints_diagonalTwo :
    countI (oPoints diagonalTwo) (oPoints diagonalTwo) = 1 := by
  rw [countI_oPoints_oPoints]
  decide

end Grid
