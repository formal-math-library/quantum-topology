import Canon.Lemmas.ToricCode.Trail
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two

/-!
# Chains modulo two of a finite multigraph

A chain gives a number modulo two to every edge; its boundary at a vertex is the sum over the
edges that end there.  The cycles of `Canon.Lemmas.ToricCode.Trail` are the supports of the
chains without boundary.
-/

open Finset

namespace EdgeTrail

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι] [Fintype ι] (s t : ι → V)

/-- The chain of an edge set. -/
def chain (S : Finset ι) (e : ι) : ZMod 2 := if e ∈ S then 1 else 0

/-- The edges on which a chain is not zero. -/
def support (z : ι → ZMod 2) : Finset ι := univ.filter fun e => z e = 1

/-- The boundary of a chain at a vertex. -/
def boundary (z : ι → ZMod 2) (v : V) : ZMod 2 :=
  ∑ e, z e * ((if s e = v then 1 else 0) + if t e = v then 1 else 0)

omit [DecidableEq V] in
/-- The chain of the support of a chain is that chain. -/
theorem chain_support (z : ι → ZMod 2) : chain (support z) = z := by
  funext e
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (z e) with h | h <;>
    simp [chain, support, h]

omit [DecidableEq V] in
/-- The support of the chain of an edge set is that set. -/
theorem support_chain (S : Finset ι) : support (chain S) = S := by
  ext e
  simp [chain, support]

omit [DecidableEq V] [Fintype ι] in
/-- The chain of a symmetric difference is the sum of the chains. -/
theorem chain_symmDiff (A B : Finset ι) : chain (symmDiff A B) = chain A + chain B := by
  funext e
  simp only [chain, Pi.add_apply, mem_symmDiff]
  by_cases hA : e ∈ A <;> by_cases hB : e ∈ B <;> simp [hA, hB, CharTwo.add_self_eq_zero]

variable {s t}

omit [DecidableEq ι] in
/-- The boundary is additive. -/
theorem boundary_add (x y : ι → ZMod 2) (v : V) :
    boundary s t (x + y) v = boundary s t x v + boundary s t y v := by
  simp [boundary, add_mul, sum_add_distrib]

/-- The boundary of the chain of an edge set counts the degree modulo two. -/
theorem boundary_chain (S : Finset ι) (v : V) :
    boundary s t (chain S) v = (degree s t S v : ZMod 2) := by
  simp only [boundary, degree, chain, mul_add, sum_add_distrib, ite_mul, one_mul, zero_mul,
    sum_ite_mem, univ_inter, Nat.cast_add, sum_boole]

/-- An edge set is a cycle exactly when its chain has no boundary. -/
theorem isCycle_iff_boundary_eq_zero {S : Finset ι} :
    IsCycle s t S ↔ ∀ v, boundary s t (chain S) v = 0 := by
  simp [IsCycle, boundary_chain, ZMod.natCast_eq_zero_iff_even]

omit [DecidableEq V] in
/-- A functional on an edge set is the pairing with its chain. -/
theorem sum_eq_sum_chain_mul (φ : ι → ZMod 2) (S : Finset ι) :
    ∑ e ∈ S, φ e = ∑ e, chain S e * φ e := by
  simp [chain, sum_ite_mem]

end EdgeTrail
