import Canon.Lemmas.TopologicalTheories.Subfactor.TableConnection.Coding
import Canon.Lemmas.Subfactor.StringAlgebra.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# String graphs from tables

A bipartite graph on `0, …, n - 1` given by lists of neighbours, with exact numbers `w` such that
the sum of `w` over the neighbours of `a` is `U * w a` at an even and `w a` at an odd vertex,
is a string graph of eigenvalue `√U`, with the weight `w` at the even and `w / √U` at the odd
vertices. Either class may be the class of the initial vertices.

## Main definitions

* `FarTopology.Subfactor.GraphTable`: the table and its test `GraphTable.check`.
* `FarTopology.Subfactor.GraphTable.toGraph`: the string graph.

## Main results

* `FarTopology.Subfactor.GraphTable.sum_μ_of_sumRange`: sums of weights from exact sums.
-/

open SmallIndexSubfactors Subfactor
open scoped ComplexOrder

namespace FarTopology.Subfactor

/-- A table of a bipartite graph with an eigenvector. -/
structure GraphTable (C : Type) where
  /-- The number of vertices. -/
  n : ℕ
  /-- The neighbours. -/
  nb : ℕ → List ℕ
  /-- The vertices of the even class. -/
  even : ℕ → Bool
  /-- The eigenvector, times the eigenvalue on the odd class. -/
  w : ℕ → C
  /-- The square of the eigenvalue. -/
  U : C

namespace GraphTable

variable {C : Type} [Zero C] [One C] [Add C] [Neg C] [Mul C] (P : Coding C) (T : GraphTable C)

/-- The value that the sum over the neighbours of `a` must have. -/
def target (a : ℕ) : C :=
  bif T.even a then T.U * T.w a else T.w a

/-- The test of a table. -/
noncomputable def check : Bool :=
  P.isPos T.U && (List.range T.n).all fun a =>
    P.isPos (T.w a) && decide (T.nb a).Nodup &&
      ((T.nb a).all fun b => decide (b < T.n) && (T.nb b).contains a && (T.even b == !T.even a)) &&
      P.isZero (Coding.sumRange T.n (fun b => (T.nb a).contains b) T.w + -T.target a)

variable {P T}

/-- The square of the eigenvalue is positive. -/
theorem check_U (h : T.check P = true) : P.isPos T.U = true := by
  rw [check, Bool.and_eq_true] at h
  exact h.1

/-- The weights are positive. -/
theorem check_w (h : T.check P = true) {a : ℕ} (ha : a < T.n) : P.isPos (T.w a) = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact (h.2 a ha).1.1.1

/-- The lists of neighbours have no repetitions. -/
theorem check_nodup (h : T.check P = true) {a : ℕ} (ha : a < T.n) : (T.nb a).Nodup := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact (h.2 a ha).1.1.2

/-- A neighbour is a vertex of the other class with the first one among its neighbours. -/
theorem check_nb (h : T.check P = true) {a b : ℕ} (ha : a < T.n) (hb : b ∈ T.nb a) :
    b < T.n ∧ a ∈ T.nb b ∧ T.even b = !T.even a := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    List.contains_eq_mem, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := (h.2 a ha).1.2 b hb
  exact ⟨h1, h2, h3⟩

/-- The sums over the neighbours. -/
theorem check_sum (h : T.check P = true) {a : ℕ} (ha : a < T.n) :
    P.val (Coding.sumRange T.n (fun b => (T.nb a).contains b) T.w) = P.val (T.target a) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact P.val_eq_of_isZero (h.2 a ha).2

variable (P T)

/-- The eigenvalue. -/
noncomputable def root : ℝ :=
  Real.sqrt (P.val T.U).re

/-- The weight of a vertex. -/
noncomputable def weight (a : ℕ) : ℝ :=
  if T.even a = true then (P.val (T.w a)).re else (P.val (T.w a)).re / T.root P

variable {P T}

/-- The eigenvalue is positive. -/
theorem root_pos (h : T.check P = true) : 0 < T.root P :=
  Real.sqrt_pos.2 (P.re_pos (check_U h))

/-- The square of the eigenvalue. -/
theorem root_mul_self (h : T.check P = true) : T.root P * T.root P = (P.val T.U).re :=
  Real.mul_self_sqrt (P.re_pos (check_U h)).le

/-- The weights are positive. -/
theorem weight_pos (h : T.check P = true) (a : Fin T.n) : 0 < T.weight P a := by
  have := P.re_pos (check_w h a.2)
  unfold weight
  split_ifs
  · exact this
  · exact div_pos this (root_pos h)

/-- **Sums of weights from exact sums.** If the `w (f i)` over the `i < m` with `p i`, all of the
class opposite to that of `a`, add up to the target of `a`, then the weights add up to the
eigenvalue times the weight of `a`. -/
theorem sum_μ_of_sumRange {T' : GraphTable C} (h' : T'.check P = true) (hU : T'.U = T.U)
    {a : Fin T'.n} {m : ℕ} {p : ℕ → Bool} {f : ℕ → ℕ}
    (hev : ∀ i < m, p i = true → T.even (f i) = !T'.even a)
    (hsum : P.val (Coding.sumRange m p fun i => T.w (f i)) = P.val (T'.target a)) :
    (∑ i : Fin m, if p i then T.weight P (f i) else 0) = T'.root P * T'.weight P a := by
  have hroot : T.root P = T'.root P := by rw [root, root, hU]
  have e1 : ∀ i : Fin m, (if p i then T.weight P (f i) else 0) =
      (if T'.even a = true then (T'.root P)⁻¹ else 1) *
        (if p i then P.val (T.w (f i)) else 0).re := fun i => by
    by_cases hi : p i = true
    · rw [if_pos hi, if_pos hi, weight, hev i i.2 hi, hroot]
      cases T'.even a <;> simp [div_eq_inv_mul]
    · simp [hi]
  rw [Finset.sum_congr rfl fun i _ => e1 i, ← Finset.mul_sum, ← Complex.re_sum,
    ← P.val_sumRange m p fun i => T.w (f i), hsum, target, weight]
  have hr := root_pos h'
  cases T'.even a
  · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, one_mul, cond_false]
    field_simp
  · rw [if_pos rfl, if_pos rfl, cond_true, P.isValuation.map_mul, ← P.ofReal_re (check_U h'),
      ← P.ofReal_re (check_w h' a.2), ← Complex.ofReal_mul, Complex.ofReal_re, ← root_mul_self h',
      Complex.ofReal_re]
    field_simp

variable (P T)

/-- **The string graph of a table**, the initial vertices being the class `b`. -/
@[reducible] noncomputable def toGraph (h : T.check P = true) (b : Bool) : StringGraph where
  V := Fin T.n
  adj x y := y.1 ∈ T.nb x.1
  adj_symm {x y} hxy := (check_nb h x.2 hxy).2.1
  start x := T.even x.1 = b
  start_iff_not {x y} hxy := by
    have := (check_nb h x.2 hxy).2.2
    cases hx : T.even x.1 <;> cases b <;> simp_all
  μ x := T.weight P x.1
  μ_pos := weight_pos h
  β := T.root P
  β_pos := root_pos h
  sum_μ x := by
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_)
      (sum_μ_of_sumRange (T := T) (p := fun i => (T.nb x.1).contains i) (f := fun i => i) h rfl
        (fun i _ hi => (check_nb h x.2 (by simpa using hi)).2.2) (check_sum h x.2))
    simp

end GraphTable

end FarTopology.Subfactor
