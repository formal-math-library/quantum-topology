/-
A matrix on generators with an action, and the part of a complex with levels that it describes.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Basic
import Canon.Lemmas.MonopoleFloer.Levels.SignUnits

/-!
# The part of a complex with given matrix

The generators of embedded contact homology have an action, and their matrix counts holomorphic
curves.  For a large perturbation they correspond to the generators of a monopole complex of bounded
levels, and the matrix is that of its differential, up to signs of the generators.

## Main definitions

* `MonopoleFloer.LevelComplex.withoutAction K`: the complex `K` with the action zero.
* `MonopoleFloer.LevelComplex.IsCounterpart A n d S a η K w ε`: the map `w` identifies the
  generators of action at most `a` with those of `K`.
-/

open Finsupp

noncomputable section

namespace MonopoleFloer.LevelComplex

variable {N : ℕ} {R : Type*} [CommRing R]

/-- The complex `K` with the action zero. -/
def withoutAction (K : LevelComplex N R) : LevelComplex N R where
  __ := K
  action := 0
  action_mem _ := zero_mem _
  action_differential _ := (map_zero _).symm

/-- The map `w` identifies the generators of action `A m` at most `a` with those of the complex `K`,
up to an error `η` in the levels in the degrees of `S`.  Up to the signs `ε` the differential has
the matrix `n`. -/
structure IsCounterpart {G : Type*} (A : G → ℝ) (n : G → G → R) (d : G → ZMod N) (S : Set ℤ)
    (a η : ℝ) (K : LevelComplex N R) (w : G → K.Generator) (ε : G → Rˣ) : Prop where
  injOn : Set.InjOn w {m | A m ≤ a}
  degree_eq {m} (hm : A m ≤ a) : K.degree (w m) = d m
  abs_level_sub_le {m} (hm : A m ≤ a) {k} (hk : k ∈ S) (hd : d m = k) : |K.level (w m) k - A m| ≤ η
  exists_eq {k} (hk : k ∈ S) {x} (hx : K.degree x = k) (h : K.level x k ≤ a - η) :
    ∃ m, A m ≤ a ∧ w m = x
  differential_apply {p m} (hp : A p ≤ a) (hm : A m ≤ a) :
    K.differential (single (w p) 1) (w m) = ε p * ε m * n p m
  differential_eq_zero {p} (hp : A p ≤ a) {x} (hx : ∀ m, A m ≤ a → w m ≠ x) :
    K.differential (single (w p) 1) x = 0

end MonopoleFloer.LevelComplex
