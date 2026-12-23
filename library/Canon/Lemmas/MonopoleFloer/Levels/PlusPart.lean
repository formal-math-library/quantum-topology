/-
The part of a complex with levels that belongs to a Heegaard diagram.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Counterpart

/-!
# The part of a complex that belongs to a Heegaard diagram

The plus complex of a Heegaard diagram is spanned by pairs of a generator and a number, and its
action lowers the number by one. For a large perturbation these pairs correspond to the generators
of a monopole complex of bounded levels, with their differential and action.

## Main definitions

* `MonopoleFloer.LevelComplex.IsPlusCounterpart A c d S a η K w ε`: the map `w` identifies the pairs
  of action at most `a` with generators of `K`, with their differential.
* `MonopoleFloer.LevelComplex.IsPlusPart A c d S a η K w ε`: the map `w` identifies the pairs of
  action at most `a` with generators of `K`, with their differential and action.
-/

open Finsupp

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R]

/-- The map `w` identifies the pairs `(x, i)` of action `A x + i` at most `a` with the generators of
the complex `K` of levels at most `a`, up to an error `η` in the degrees of `S`. Up to the signs `ε`
the differential takes `(x, i)` to `(y, j)` with the coefficient `c x y (i - j)`. -/
abbrev IsPlusCounterpart {G : Type*} (A : G → ℝ) (c : G → G → ℤ → R) (d : G × ℕ → ZMod N)
    (S : Set ℤ) (a η : ℝ) (K : LevelComplex N R) (w : G × ℕ → K.Generator) (ε : G × ℕ → Rˣ) :
    Prop :=
  IsCounterpart (fun p : G × ℕ => A p.1 + p.2) (fun p m => c p.1 m.1 (p.2 - m.2)) d S a η K w ε

/-- The map `w` identifies pairs `(x, i)` with generators of the complex `K`, and the action takes
`(x, i + 1)` to `(x, i)`, up to the signs `ε`. -/
structure IsPlusPart {G : Type*} (A : G → ℝ) (c : G → G → ℤ → R) (d : G × ℕ → ZMod N) (S : Set ℤ)
    (a η : ℝ) (K : LevelComplex N R) (w : G × ℕ → K.Generator) (ε : G × ℕ → Rˣ) : Prop extends
    IsCounterpart (fun p : G × ℕ => A p.1 + p.2) (fun p m => c p.1 m.1 (p.2 - m.2)) d S a η K w ε
    where
  action_zero {x : G} (hx : A x ≤ a) : K.action (single (w (x, 0)) 1) = 0
  action_succ {x : G} {i : ℕ} (hx : A x + (i + 1) ≤ a) :
    K.action (single (w (x, i + 1)) 1) = single (w (x, i)) (ε (x, i + 1) * ε (x, i) : R)

end MonopoleFloer.LevelComplex
