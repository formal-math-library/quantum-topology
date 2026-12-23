/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.StringAlgebra.Vertex

/-!
# Biunitary connections and their transfer matrices

A `Subfactor.Connection K L` between two `Subfactor.StringGraph`s is a finite set `E` of vertical
edges from the vertices of `K` (upper graph) to those of `L` (lower graph), with a complex number
`W e e'` for every pair of vertical edges: the value of the cell whose left edge is `e` and whose
right edge is `e'` (its upper edge joins `s e` to `s e'` in `K`, its lower edge joins `t e` to
`t e'` in `L`; the graphs are simple, so the two vertical edges name the cell).  The axioms are
Ocneanu's biunitarity: for every vertex `a` of `K` and `d` of `L` the cells with left edge out of
`a` and right edge into `d` form a unitary matrix, and the cell read from the right is the
conjugate of the cell read from the left up to the weights (renormalisation).

The amplitude `γ.amp ξ η e ê` is the entry of the transfer matrix of `n` cells that carries the
horizontal path `ξ` of `K` followed by the vertical edge `ê` to the vertical edge `e` followed by
the horizontal path `η` of `L`.

## Main definitions

* `Subfactor.Connection K L`.
* `Subfactor.Connection.amp`.
-/

open scoped ComplexConjugate

namespace Subfactor

/-- A biunitary connection from the graph `K` (upper) to the graph `L` (lower).  A cell is named by
its two vertical edges: `W e e'` is the cell with left edge `e` and right edge `e'`. -/
structure Connection (K L : StringGraph) where
  /-- The vertical edges. -/
  E : Type
  [fintype : Fintype E]
  [decEq : DecidableEq E]
  /-- The upper end of a vertical edge. -/
  s : E → K.V
  /-- The lower end of a vertical edge. -/
  t : E → L.V
  start_iff : ∀ e, K.start (s e) ↔ L.start (t e)
  /-- The value of the cell with left edge `e` and right edge `e'`. -/
  W : E → E → ℂ
  W_eq_zero : ∀ e e', ¬ (K.adj (s e) (s e') ∧ L.adj (t e) (t e')) → W e e' = 0
  /-- Unitarity, rows: the left edges start at one vertex, the right edges end at one vertex. -/
  unitary_left : ∀ (e₁ e₂ : E) (d : L.V), s e₁ = s e₂ → L.adj (t e₁) d → L.adj (t e₂) d →
    ∑ e', (if t e' = d then W e₁ e' * conj (W e₂ e') else 0) = if e₁ = e₂ then 1 else 0
  /-- Unitarity, columns. -/
  unitary_right : ∀ (e₁ e₂ : E) (a : K.V), t e₁ = t e₂ → K.adj a (s e₁) → K.adj a (s e₂) →
    ∑ e, (if s e = a then conj (W e e₁) * W e e₂ else 0) = if e₁ = e₂ then 1 else 0
  /-- Renormalisation: the cell read from the right. -/
  flip : ∀ e e', W e' e =
    (Real.sqrt (K.μ (s e) * L.μ (t e') / (K.μ (s e') * L.μ (t e))) : ℂ) * conj (W e e')
  /-- The dimension: the eigenvalue of the vertical graph. -/
  dim : ℝ
  dim_pos : 0 < dim
  sum_μ_t : ∀ a, ∑ e, (if s e = a then L.μ (t e) else 0) = dim * K.μ a
  sum_μ_s : ∀ b, ∑ e, (if t e = b then K.μ (s e) else 0) = dim * L.μ b
  β_eq : K.β = L.β

namespace Connection

variable {K L : StringGraph} (γ : Connection K L)

/-- The edge type of a connection is finite. -/
instance : Fintype γ.E :=
  γ.fintype

/-- Equality of edges of a connection is decidable. -/
instance : DecidableEq γ.E :=
  γ.decEq

/-- A non-zero weight `γ.W e e'` forces the sources of `e` and `e'` to be adjacent in `K`. -/
theorem adj_s_of_W_ne_zero {e e' : γ.E} (h : γ.W e e' ≠ 0) : K.adj (γ.s e) (γ.s e') := by
  by_contra hh
  exact h (γ.W_eq_zero e e' fun h' => hh h'.1)

/-- A non-zero weight `γ.W e e'` forces the targets of `e` and `e'` to be adjacent in `L`. -/
theorem adj_t_of_W_ne_zero {e e' : γ.E} (h : γ.W e e' ≠ 0) : L.adj (γ.t e) (γ.t e') := by
  by_contra hh
  exact h (γ.W_eq_zero e e' fun h' => hh h'.2)

/-- The amplitude of the transfer matrix of `n` cells: the horizontal path `ξ` followed by the
vertical edge `ê`, against the vertical edge `e` followed by the horizontal path `η`. -/
def amp : ∀ {n : ℕ}, K.Path n → L.Path n → γ.E → γ.E → ℂ
  | 0, ξ, η, e, ê => if e = ê ∧ γ.s e = ξ.last ∧ γ.t e = η.last then 1 else 0
  | _ + 1, ξ, η, e, ê =>
    if γ.s ê = ξ.last ∧ γ.t ê = η.last then ∑ f, amp ξ.init η.init e f * γ.W f ê else 0

/-- The amplitude along paths of length zero is `1` when the two edges coincide and sit at the ends
of the paths, and `0` otherwise. -/
theorem amp_zero (ξ : K.Path 0) (η : L.Path 0) (e ê : γ.E) :
    γ.amp ξ η e ê = if e = ê ∧ γ.s e = ξ.last ∧ γ.t e = η.last then 1 else 0 :=
  rfl

/-- The amplitude along paths of length `n + 1` is obtained from that along their initial segments
by one multiplication with the weights `γ.W`. -/
theorem amp_succ {n : ℕ} (ξ : K.Path (n + 1)) (η : L.Path (n + 1)) (e ê : γ.E) :
    γ.amp ξ η e ê =
      if γ.s ê = ξ.last ∧ γ.t ê = η.last then ∑ f, γ.amp ξ.init η.init e f * γ.W f ê else 0 :=
  rfl

/-- The amplitude vanishes unless the source of the final edge is the end of the path in `K`. -/
theorem amp_eq_zero_of_s_ne {n : ℕ} {ξ : K.Path n} {ê : γ.E} (h : γ.s ê ≠ ξ.last) (η : L.Path n)
    (e : γ.E) : γ.amp ξ η e ê = 0 := by
  cases n with
  | zero =>
    rw [amp_zero]
    refine if_neg fun hh => h ?_
    rw [← hh.1]
    exact hh.2.1
  | succ n => rw [amp_succ, if_neg fun hh => h hh.1]

/-- The amplitude vanishes unless the target of the final edge is the end of the path in `L`. -/
theorem amp_eq_zero_of_t_ne {n : ℕ} {η : L.Path n} {ê : γ.E} (h : γ.t ê ≠ η.last) (ξ : K.Path n)
    (e : γ.E) : γ.amp ξ η e ê = 0 := by
  cases n with
  | zero =>
    rw [amp_zero]
    refine if_neg fun hh => h ?_
    rw [← hh.1]
    exact hh.2.2
  | succ n => rw [amp_succ, if_neg fun hh => h hh.2]

/-- The amplitude vanishes unless the target of the initial edge is the start of the path in `L`. -/
theorem amp_eq_zero_of_t_ne_zero {n : ℕ} {η : L.Path n} {e : γ.E} (h : γ.t e ≠ η.1 0)
    (ξ : K.Path n) (ê : γ.E) : γ.amp ξ η e ê = 0 := by
  induction n generalizing ê with
  | zero =>
    rw [amp_zero]
    exact if_neg fun hh => h hh.2.2
  | succ n ih =>
    rw [amp_succ]
    by_cases hc : γ.s ê = ξ.last ∧ γ.t ê = η.last
    · rw [if_pos hc]
      exact Finset.sum_eq_zero fun f _ => by
        rw [ih (η := η.init) h ξ.init f, zero_mul]
    · rw [if_neg hc]

end Connection

end Subfactor
