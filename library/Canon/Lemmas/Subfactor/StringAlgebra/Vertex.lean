/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.StringAlgebra.Path
import Canon.Lemmas.Subfactor.StringAlgebra.Trace

/-!
# The vertex projections of the string algebra

For a vertex `v` of a `Subfactor.StringGraph` `K`, the projection `K.vertexProj v` of the string
algebra is the projection onto the paths that start at `v`.  This file gives it as an element
`K.startProj n v` of every level.

## Main definitions

* `Subfactor.StringGraph.startProj K n v`: the projection as an element of the `n`-th level.

## Main results

* `Subfactor.StringGraph.ofLevel_startProj`.
-/

open Matrix
open scoped ComplexConjugate

namespace Subfactor

namespace StringGraph

variable (K : StringGraph)

/-- The projection of the `n`-th level onto the paths that start at `v`. -/
def startProj (n : ℕ) (v : K.V) : K.Level n :=
  ⟨Matrix.of fun p q => if p = q ∧ p.1 0 = v then 1 else 0,
    fun _ _ h => if_neg fun hpq => h (by rw [hpq.1])⟩

/-- The entries of `K.startProj n v`: `1` on the diagonal at the paths that start at `v`, and `0`
elsewhere. -/
@[simp] theorem startProj_apply (n : ℕ) (v : K.V) (p q : K.Path n) :
    (K.startProj n v).1 p q = if p = q ∧ p.1 0 = v then 1 else 0 :=
  rfl

/-- Left multiplication by `K.startProj n v` keeps the rows of the paths that start at `v` and kills
the others. -/
theorem startProj_mul_apply (n : ℕ) (v : K.V) (x : K.Level n) (p q : K.Path n) :
    (K.startProj n v * x).1 p q = if p.1 0 = v then x.1 p q else 0 := by
  show ((K.startProj n v).1 * x.1) p q = _
  rw [Matrix.mul_apply, Finset.sum_eq_single p]
  · rw [startProj_apply]
    by_cases h : p.1 0 = v
    · rw [if_pos ⟨rfl, h⟩, if_pos h, one_mul]
    · rw [if_neg fun hh => h hh.2, if_neg h, zero_mul]
  · intro r _ hr
    rw [startProj_apply, if_neg fun hh => hr hh.1.symm, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Right multiplication by `K.startProj n v` keeps the columns of the paths that start at `v` and
kills the others. -/
theorem mul_startProj_apply (n : ℕ) (v : K.V) (x : K.Level n) (p q : K.Path n) :
    (x * K.startProj n v).1 p q = if q.1 0 = v then x.1 p q else 0 := by
  show (x.1 * (K.startProj n v).1) p q = _
  rw [Matrix.mul_apply, Finset.sum_eq_single q]
  · rw [startProj_apply]
    by_cases h : q.1 0 = v
    · rw [if_pos ⟨rfl, h⟩, if_pos h, mul_one]
    · rw [if_neg fun hh => h hh.2, if_neg h, mul_zero]
  · intro r _ hr
    rw [startProj_apply, if_neg fun hh => hr hh.1, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The inclusion of a level in the next sends `K.startProj n v` to `K.startProj (n + 1) v`. -/
theorem inclSucc_startProj (n : ℕ) (v : K.V) :
    K.inclSucc n (K.startProj n v) = K.startProj (n + 1) v := by
  refine Subtype.ext ?_
  ext p q
  show (if p.last = q.last then (if p.init = q.init ∧ p.init.1 0 = v then (1 : ℂ) else 0) else 0) =
    if p = q ∧ p.1 0 = v then 1 else 0
  by_cases h : p = q
  · subst h
    simp
  · have h1 : ¬ (p = q ∧ p.1 0 = v) := fun hh => h hh.1
    rw [if_neg h1]
    by_cases hl : p.last = q.last
    · have h2 : ¬ (p.init = q.init ∧ p.init.1 0 = v) := fun hh =>
        h (Path.eq_iff_init_last.mpr ⟨hh.1, hl⟩)
      rw [if_pos hl, if_neg h2]
    · rw [if_neg hl]

/-- The image of `K.startProj n v` in the string algebra is the vertex projection at `v`. -/
theorem ofLevel_startProj (n : ℕ) (v : K.V) : K.ofLevel n (K.startProj n v) = K.vertexProj v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← inclSucc_startProj, ofLevel_inclSucc, ih]

end StringGraph

end Subfactor
