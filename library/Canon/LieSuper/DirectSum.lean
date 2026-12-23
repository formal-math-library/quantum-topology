import Canon.LieSuper.Basic
import Canon.Lemmas.LieSuper.Pi

/-!
# Direct sums of Lie superalgebras

The product of a family of Lie superalgebras, with degrees and brackets taken componentwise, is a
Lie superalgebra; for a finite family it is their direct sum.  A Lie superalgebra is a direct sum
of simple ones if it is isomorphic to the direct sum of a finite, nonempty family of simple Lie
superalgebras.

## Main definitions

* `LieSuperalgebraB.pi`: the product of a family of Lie superalgebras.
* `LieSuperalgebraB.IsDirectSumOfSimple`: being simple or a direct sum of simple Lie superalgebras.
-/

universe u v

namespace LieSuperalgebraB

variable {R : Type u} [CommRing R]

/-- The product of a family of Lie superalgebras `s k` on modules `V k`: a family `(x k)` is
homogeneous of degree `i` when every `x k` is, and `[x, y] k = [x k, y k]`.  For a finite index
type this is the direct sum of the `s k`. -/
def pi {ι : Type*} {V : ι → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)]
    (s : ∀ k, LieSuperalgebraB R (V k)) : LieSuperalgebraB R (∀ k, V k) where
  part := fun i => Submodule.pi Set.univ fun k => (s k).part i
  isCompl := isCompl_pi_univ fun k => (s k).isCompl
  bracket := LinearMap.mk₂ R (fun x y k => (s k).bracket (x k) (y k))
    (fun x x' y => funext fun k => by simp)
    (fun c x y => funext fun k => by simp)
    (fun x y y' => funext fun k => by simp)
    (fun c x y => funext fun k => by simp)
  bracket_mem := fun i j x y hx hy k _ =>
    (s k).bracket_mem i j (x k) (y k) (hx k (Set.mem_univ k)) (hy k (Set.mem_univ k))
  bracket_skew := fun i j x y hx hy => funext fun k =>
    (s k).bracket_skew i j (x k) (y k) (hx k (Set.mem_univ k)) (hy k (Set.mem_univ k))
  jacobi := fun i j k x y z hx hy hz => funext fun l =>
    (s l).jacobi i j k (x l) (y l) (z l) (hx l (Set.mem_univ l)) (hy l (Set.mem_univ l))
      (hz l (Set.mem_univ l))

/-- A Lie superalgebra is **simple or a direct sum of simple Lie superalgebras** if it is
isomorphic to the direct sum of a finite, nonempty family of simple Lie superalgebras; a family
with one member gives the simple Lie superalgebras themselves.  The scalars may form any
commutative ring; over a field this is the usual notion, and for purely even superalgebras it is
the one for Lie algebras.

See more: standard textbooks
Convention: the family is nonempty, so that the zero Lie superalgebra is not counted as a direct sum of simple Lie superalgebras. -/
def IsDirectSumOfSimple {L : Type v} [AddCommGroup L] [Module R L] (g : LieSuperalgebraB R L) :
    Prop :=
  ∃ (n : ℕ) (V : Fin (n + 1) → Type v) (_ : ∀ k, AddCommGroup (V k)) (_ : ∀ k, Module R (V k))
    (s : ∀ k, LieSuperalgebraB R (V k)), (∀ k, (s k).IsSimple) ∧ g.IsIsomorphic (pi s)

end LieSuperalgebraB
