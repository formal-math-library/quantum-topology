/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Flat

/-!
# Connections in a scaled gauge

The cells of a biunitary connection are in general square roots of algebraic numbers, but in a
suitable gauge they read

`W e e' = S e e' * √(Δ e * Δ e' * ν (t e) * ν (s e')) / k`

with `S` symmetric and `S`, `Δ`, `ν`, `k` in a subring of the real numbers in which equalities
can be decided.  This file works over a commutative ring `R` with a ring homomorphism
`φ : R →+* ℝ`.

## Main definitions

* `Subfactor.Connection.Scaling φ νK νL γ`: a scaled presentation over `R` of the connection
  `γ`, with respect to weights `νK`, `νL` of the vertices of the two graphs; it is stable under
  products (`Scaling.comp`), conjugates (`Scaling.dual`) and holds for the connections of
  automorphisms (`Scaling.ofAut`).
* `Subfactor.Connection.ScaledData φ K L`: scaled data over `R`, with the two unitarity
  conditions in polynomial form; `ScaledData.toConnection` is their connection,
  `ScaledData.scaling` and `ScaledData.dualScaling` the scaled presentations of the connection
  and of its conjugate.

## Main results

* `Subfactor.Connection.flat_of_scaling`: a field is flat as soon as its rescaled form
  intertwines the matrices `S D` over `R`.
-/

open Matrix
open scoped ComplexConjugate

namespace Subfactor

namespace Connection

variable {K L M : StringGraph}

section Scaled

variable {R : Type} [CommRing R] (φ : R →+* ℝ)

/-- A scaled presentation over `R` of a connection, with respect to weights `νK`, `νL` of the
vertices of the two graphs:
`W e e' = φ (S e e') * √(φ (D e)) * √(φ (D e')) * √(νK (s e') / νL (t e')) / φ κ`. -/
structure Scaling (νK : K.V → ℝ) (νL : L.V → ℝ) (γ : Connection K L) where
  /-- The rational part of the cells. -/
  S : γ.E → γ.E → R
  /-- The squared scale of a vertical edge. -/
  D : γ.E → R
  D_pos : ∀ e, 0 < φ (D e)
  /-- The constant. -/
  κ : R
  κ_pos : 0 < φ κ
  W_eq : ∀ e e', γ.W e e' =
    ((φ (S e e') * Real.sqrt (φ (D e)) * Real.sqrt (φ (D e')) *
      Real.sqrt (νK (γ.s e') / νL (γ.t e')) / φ κ : ℝ) : ℂ)

namespace Scaling

variable {φ} {νK : K.V → ℝ} {νL : L.V → ℝ} {νM : M.V → ℝ}

/-- The ratio of the weights at the two ends of a vertical edge of a scaled connection is
positive: otherwise all the cells with this right edge would vanish, against the unitarity of
the columns. -/
theorem ratio_pos {γ : Connection K L} (σ : Scaling φ νK νL γ) (e' : γ.E) :
    0 < νK (γ.s e') / νL (γ.t e') := by
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨a, ha⟩ := K.exists_adj (γ.s e')
  have h1 := γ.unitary_right e' e' a rfl (K.adj_symm ha) (K.adj_symm ha)
  have h0 : ∀ e, γ.W e e' = 0 := fun e => by
    rw [σ.W_eq, Real.sqrt_eq_zero'.2 hcon, mul_zero, zero_div, Complex.ofReal_zero]
  rw [if_pos rfl, Finset.sum_eq_zero fun e _ => by rw [h0 e, mul_zero, ite_self]] at h1
  exact zero_ne_one h1

/-- The presentation of a product: the rational parts, the scales and the constants multiply. -/
def comp {γ : Connection K L} {δ : Connection L M} (hνL : ∀ b, 0 < νL b)
    (σ : Scaling φ νK νL γ) (τ : Scaling φ νL νM δ) : Scaling φ νK νM (γ.comp δ) where
  S p q := σ.S p.1.1 q.1.1 * τ.S p.1.2 q.1.2
  D p := σ.D p.1.1 * τ.D p.1.2
  D_pos p := by
    rw [map_mul]
    exact mul_pos (σ.D_pos _) (τ.D_pos _)
  κ := σ.κ * τ.κ
  κ_pos := by
    rw [map_mul]
    exact mul_pos σ.κ_pos τ.κ_pos
  W_eq p q := by
    have hsq : Real.sqrt (νK (γ.s q.1.1) / νM (δ.t q.1.2)) =
        Real.sqrt (νK (γ.s q.1.1) / νL (γ.t q.1.1)) *
          Real.sqrt (νL (δ.s q.1.2) / νM (δ.t q.1.2)) := by
      rw [← Real.sqrt_mul (σ.ratio_pos q.1.1).le, ← q.2]
      congr 1
      have := (hνL (γ.t q.1.1)).ne'
      field_simp
    have hκ := σ.κ_pos.ne'
    have hκ' := τ.κ_pos.ne'
    change γ.W p.1.1 q.1.1 * δ.W p.1.2 q.1.2 = _
    rw [σ.W_eq, τ.W_eq, hsq, map_mul, map_mul, map_mul, map_mul, Real.sqrt_mul (σ.D_pos _).le,
      Real.sqrt_mul (σ.D_pos _).le, ← Complex.ofReal_mul]
    congr 1
    field_simp

/-- The presentation of the conjugate connection: the rational part is transposed; the scale of
an edge gets the factor `νK (s e) / νL (t e)`, which has to be given in `R`. -/
def dual {γ : Connection K L} (hνK : ∀ a, 0 < νK a) (hνL : ∀ b, 0 < νL b)
    (σ : Scaling φ νK νL γ) (D' : γ.E → R)
    (hD' : ∀ e, φ (D' e) = φ (σ.D e) * (νK (γ.s e) / νL (γ.t e))) : Scaling φ νL νK γ.dual where
  S e e' := σ.S e' e
  D := D'
  D_pos e := by
    rw [hD']
    exact mul_pos (σ.D_pos e) (div_pos (hνK _) (hνL _))
  κ := σ.κ
  κ_pos := σ.κ_pos
  W_eq e e' := by
    have h1 : Real.sqrt (νK (γ.s e') / νL (γ.t e')) * Real.sqrt (νL (γ.t e') / νK (γ.s e')) =
        1 := by
      rw [← Real.sqrt_mul (div_pos (hνK _) (hνL _)).le, div_mul_div_comm, mul_comm,
        div_self (mul_pos (hνL _) (hνK _)).ne', Real.sqrt_one]
    change γ.W e' e = ((φ (σ.S e' e) * Real.sqrt (φ (D' e)) * Real.sqrt (φ (D' e')) *
      Real.sqrt (νL (γ.t e') / νK (γ.s e')) / φ σ.κ : ℝ) : ℂ)
    rw [σ.W_eq, hD', hD', Real.sqrt_mul (σ.D_pos e).le, Real.sqrt_mul (σ.D_pos e').le]
    congr 1
    linear_combination (-(φ (σ.S e' e) * Real.sqrt (φ (σ.D e)) * Real.sqrt (φ (σ.D e')) *
      Real.sqrt (νK (γ.s e) / νL (γ.t e)) / φ σ.κ)) * h1

/-- The presentation of the connection of an automorphism that preserves the weight `νK`. -/
def ofAut (θ : K.V ≃ K.V) (hadj : ∀ a b, K.adj (θ a) (θ b) ↔ K.adj a b)
    (hstart : ∀ a, K.start (θ a) ↔ K.start a) (hμ : ∀ a, K.μ (θ a) = K.μ a)
    (hν : ∀ a, νK (θ a) = νK a) (hνK : ∀ a, 0 < νK a) :
    Scaling φ νK νK (Connection.ofAut θ hadj hstart hμ) where
  S a b := if K.adj a b then 1 else 0
  D _ := 1
  D_pos _ := by
    rw [map_one]
    exact one_pos
  κ := 1
  κ_pos := by
    rw [map_one]
    exact one_pos
  W_eq a b := by
    change (if K.adj a b then (1 : ℂ) else 0) =
      ((φ (if K.adj a b then 1 else 0) * Real.sqrt (φ 1) * Real.sqrt (φ 1) *
        Real.sqrt (νK b / νK (θ b)) / φ 1 : ℝ) : ℂ)
    rw [hν, div_self (hνK b).ne', map_one, Real.sqrt_one, mul_one, mul_one, mul_one, div_one]
    split_ifs
    · rw [map_one, Complex.ofReal_one]
    · rw [map_zero, Complex.ofReal_zero]

end Scaling

/-- **Flat fields in a scaled gauge.** If `ĉ`, supported on the pairs of parallel edges,
intertwines the matrices `S D` over `R` of two scaled connections (up to their constants), then
`φ (ĉ f e) * √(φ (D' f)) / √(φ (D e))` is a flat field. -/
theorem flat_of_scaling {νK : K.V → ℝ} {νL : L.V → ℝ} {γ γ' : Connection K L}
    (σ : Scaling φ νK νL γ) (σ' : Scaling φ νK νL γ') (ĉ : γ'.E → γ.E → R)
    (hsupp : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → ĉ f e = 0)
    (h : ∀ f e', σ'.κ * ((∑ e, ĉ f e * σ.S e e') * σ.D e') =
      σ.κ * ∑ f', σ'.S f f' * σ'.D f' * ĉ f' e') :
    (Matrix.of fun f e =>
      ((φ (ĉ f e) * Real.sqrt (φ (σ'.D f)) / Real.sqrt (φ (σ.D e)) : ℝ) : ℂ)) ∈
      Flat γ γ' := by
  refine ⟨fun f e hfe => ?_, ?_⟩
  · rw [Matrix.of_apply, hsupp f e hfe, map_zero, zero_mul, zero_div, Complex.ofReal_zero]
  · ext f e'
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    have hκ := σ.κ_pos.ne'
    have hκ' := σ'.κ_pos.ne'
    have hD := (Real.sqrt_pos.2 (σ.D_pos e')).ne'
    have hL : ∀ e, ((φ (ĉ f e) * Real.sqrt (φ (σ'.D f)) / Real.sqrt (φ (σ.D e)) : ℝ) : ℂ) *
        γ.W e e' = ((Real.sqrt (φ (σ'.D f)) * Real.sqrt (φ (σ.D e')) *
          Real.sqrt (νK (γ.s e') / νL (γ.t e')) / φ σ.κ * φ (ĉ f e * σ.S e e') : ℝ) : ℂ) := by
      intro e
      have := (Real.sqrt_pos.2 (σ.D_pos e)).ne'
      rw [σ.W_eq, ← Complex.ofReal_mul, map_mul]
      congr 1
      field_simp
    have hR : ∀ f', γ'.W f f' *
        ((φ (ĉ f' e') * Real.sqrt (φ (σ'.D f')) / Real.sqrt (φ (σ.D e')) : ℝ) : ℂ) =
        ((Real.sqrt (φ (σ'.D f)) * Real.sqrt (νK (γ.s e') / νL (γ.t e')) /
          (φ σ'.κ * Real.sqrt (φ (σ.D e'))) * φ (σ'.S f f' * σ'.D f' * ĉ f' e') : ℝ) : ℂ) := by
      intro f'
      by_cases hp : γ'.s f' = γ.s e' ∧ γ'.t f' = γ.t e'
      · have h1 := Real.mul_self_sqrt (σ'.D_pos f').le
        rw [σ'.W_eq, ← Complex.ofReal_mul, map_mul, map_mul, hp.1, hp.2]
        congr 1
        field_simp
        linear_combination (φ (σ'.S f f') * φ (ĉ f' e') * Real.sqrt (φ (σ'.D f)) *
          Real.sqrt (νK (γ.s e') / νL (γ.t e'))) * h1
      · rw [hsupp f' e' hp, map_zero, zero_mul, zero_div, mul_zero, map_zero, mul_zero,
          Complex.ofReal_zero, mul_zero]
    rw [Finset.sum_congr rfl fun e _ => hL e, Finset.sum_congr rfl fun f' _ => hR f',
      ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← map_sum, ← map_sum]
    congr 1
    have key := congrArg φ (h f e')
    rw [map_mul, map_mul, map_mul] at key
    have h2 := Real.mul_self_sqrt (σ.D_pos e').le
    field_simp
    linear_combination (Real.sqrt (φ (σ'.D f)) * Real.sqrt (νK (γ.s e') / νL (γ.t e'))) * key +
      (Real.sqrt (φ (σ'.D f)) * Real.sqrt (νK (γ.s e') / νL (γ.t e')) * φ σ'.κ *
        φ (∑ e, ĉ f e * σ.S e e')) * h2

/-- The field of `flat_of_scaling` is not zero when `ĉ` is not zero under `φ`. -/
theorem flat_of_scaling_ne_zero {νK : K.V → ℝ} {νL : L.V → ℝ} {γ γ' : Connection K L}
    (σ : Scaling φ νK νL γ) (σ' : Scaling φ νK νL γ') (ĉ : γ'.E → γ.E → R) (f : γ'.E) (e : γ.E)
    (h : φ (ĉ f e) ≠ 0) :
    (Matrix.of fun f e =>
      ((φ (ĉ f e) * Real.sqrt (φ (σ'.D f)) / Real.sqrt (φ (σ.D e)) : ℝ) : ℂ)) ≠ 0 := by
  intro h0
  have h1 := congrFun (congrFun h0 f) e
  rw [Matrix.of_apply, Matrix.zero_apply, Complex.ofReal_eq_zero, div_eq_zero_iff,
    mul_eq_zero] at h1
  rcases h1 with (h1 | h1) | h1
  · exact h h1
  · exact (Real.sqrt_pos.2 (σ'.D_pos f)).ne' h1
  · exact (Real.sqrt_pos.2 (σ.D_pos e)).ne' h1

/-- Scaled data over `R` for a connection from `K` to `L`: a symmetric matrix `S` supported on
the cells, positive scales `Δ`, weights `νK`, `νL` proportional to `μ` on each class in a way
compatible with the cells, a constant `k`, and the two unitarity conditions in polynomial form. -/
structure ScaledData (K L : StringGraph) where
  /-- The vertical edges. -/
  E : Type
  [fintype : Fintype E]
  [decEq : DecidableEq E]
  /-- The upper end. -/
  s : E → K.V
  /-- The lower end. -/
  t : E → L.V
  start_iff : ∀ e, K.start (s e) ↔ L.start (t e)
  /-- The rational part of the cells. -/
  S : E → E → R
  /-- The scales of the edges. -/
  Δ : E → R
  /-- The weights of the vertices of `K`. -/
  νK : K.V → R
  /-- The weights of the vertices of `L`. -/
  νL : L.V → R
  /-- The constant. -/
  k : R
  Δ_pos : ∀ e, 0 < φ (Δ e)
  νK_pos : ∀ a, 0 < φ (νK a)
  νL_pos : ∀ b, 0 < φ (νL b)
  k_pos : 0 < φ k
  symm : ∀ e e', S e e' = S e' e
  supp : ∀ e e', ¬ (K.adj (s e) (s e') ∧ L.adj (t e) (t e')) → S e e' = 0
  hν : ∀ e e', K.adj (s e) (s e') → L.adj (t e) (t e') →
    φ (νL (t e')) * φ (νK (s e)) * (K.μ (s e') * L.μ (t e)) =
      K.μ (s e) * L.μ (t e') * (φ (νL (t e)) * φ (νK (s e')))
  left : ∀ (e₁ e₂ : E) (d : L.V), s e₁ = s e₂ → L.adj (t e₁) d → L.adj (t e₂) d →
    (∑ e', if t e' = d then S e₁ e' * S e₂ e' * (Δ e' * νK (s e')) else 0) *
      (Δ e₁ * νL (t e₁)) = if e₁ = e₂ then k * k else 0
  right : ∀ (e₁ e₂ : E) (a : K.V), t e₁ = t e₂ → K.adj a (s e₁) → K.adj a (s e₂) →
    (∑ e, if s e = a then S e e₁ * S e e₂ * (Δ e * νL (t e)) else 0) *
      (Δ e₁ * νK (s e₁)) = if e₁ = e₂ then k * k else 0
  /-- The dimension. -/
  dim : ℝ
  dim_pos : 0 < dim
  sum_μ_t : ∀ a, ∑ e, (if s e = a then L.μ (t e) else 0) = dim * K.μ a
  sum_μ_s : ∀ b, ∑ e, (if t e = b then K.μ (s e) else 0) = dim * L.μ b
  β_eq : K.β = L.β

/-- The unitarity sums of cells in a scaled gauge: if the cells of two rows read
`x e = φ (u₁ e) * √(φ (P₁ * g e)) / φ k` and `y e = φ (u₂ e) * √(φ (P₂ * g e)) / φ k` and
`(∑ e, u₁ e * u₂ e * g e) * P₁` is `k * k` when the rows are equal and `0` otherwise, the sum
taken over the indices `e` that satisfy `p`, then the rows are orthonormal. -/
theorem sum_mul_eq_ite_of_scaled {E : Type} [Fintype E] (p : E → Prop) [DecidablePred p]
    (u₁ u₂ g : E → R) (hg : ∀ e, 0 < φ (g e)) {P₁ P₂ k : R} (hP₁ : 0 < φ P₁)
    (hP₂ : 0 < φ P₂) (hk : 0 < φ k) {q : Prop} [Decidable q] (hq : q → P₂ = P₁)
    (hsum : (∑ e, if p e then u₁ e * u₂ e * g e else 0) * P₁ = if q then k * k else 0) :
    ∑ e, (if p e then (φ (u₁ e) * Real.sqrt (φ (P₁ * g e)) / φ k) *
      (φ (u₂ e) * Real.sqrt (φ (P₂ * g e)) / φ k) else 0) = if q then 1 else 0 := by
  have hterm : ∀ e, (if p e then (φ (u₁ e) * Real.sqrt (φ (P₁ * g e)) / φ k) *
      (φ (u₂ e) * Real.sqrt (φ (P₂ * g e)) / φ k) else 0) =
      φ (if p e then u₁ e * u₂ e * g e else 0) *
        (Real.sqrt (φ P₁) * Real.sqrt (φ P₂) / (φ k * φ k)) := by
    intro e
    split_ifs
    · have h1 := Real.mul_self_sqrt (hg e).le
      rw [map_mul, map_mul, map_mul, map_mul, Real.sqrt_mul hP₁.le, Real.sqrt_mul hP₂.le]
      field_simp
      linear_combination (φ (u₁ e) * φ (u₂ e)) * h1
    · rw [map_zero, zero_mul]
  rw [Finset.sum_congr rfl fun e _ => hterm e, ← Finset.sum_mul, ← map_sum]
  have key := congrArg φ hsum
  rw [map_mul] at key
  by_cases hq' : q
  · rw [if_pos hq'] at key ⊢
    rw [hq hq', Real.mul_self_sqrt hP₁.le, map_mul] at *
    have := hk.ne'
    field_simp
    linear_combination key
  · rw [if_neg hq', map_zero] at key
    rw [if_neg hq', (mul_eq_zero.1 key).resolve_right hP₁.ne', zero_mul]

namespace ScaledData

variable {φ} (A : ScaledData φ K L)

/-- The edge type `A.E` is finite. -/
instance : Fintype A.E :=
  A.fintype

/-- Equality on the edge type `A.E` is decidable. -/
instance : DecidableEq A.E :=
  A.decEq

/-- The connection of scaled data:
`W e e' = φ (S e e') * √(φ (Δ e * Δ e' * (νL (t e) * νK (s e')))) / φ k`. -/
@[reducible] noncomputable def toConnection : Connection K L where
  E := A.E
  s := A.s
  t := A.t
  start_iff := A.start_iff
  W e e' := ((φ (A.S e e') *
    Real.sqrt (φ (A.Δ e * A.Δ e' * (A.νL (A.t e) * A.νK (A.s e')))) / φ A.k : ℝ) : ℂ)
  W_eq_zero e e' h := by
    rw [A.supp e e' h, map_zero, zero_mul, zero_div, Complex.ofReal_zero]
  unitary_left e₁ e₂ d h h₁ h₂ := by
    have hpos : ∀ e, 0 < φ (A.Δ e * A.νL (A.t e)) := fun e => by
      rw [map_mul]
      exact mul_pos (A.Δ_pos e) (A.νL_pos _)
    have key := sum_mul_eq_ite_of_scaled φ (fun e' => A.t e' = d) (A.S e₁) (A.S e₂)
      (fun e' => A.Δ e' * A.νK (A.s e'))
      (fun e' => by
        rw [map_mul]
        exact mul_pos (A.Δ_pos e') (A.νK_pos _))
      (hpos e₁) (hpos e₂) A.k_pos (q := e₁ = e₂) (fun h => by rw [h])
      (A.left e₁ e₂ d h h₁ h₂)
    have hcast := congrArg (fun x : ℝ => (x : ℂ)) key
    simp only [Complex.ofReal_sum] at hcast
    refine (Finset.sum_congr rfl fun e' _ => ?_).trans (hcast.trans ?_)
    · split_ifs
      · rw [Complex.conj_ofReal, ← Complex.ofReal_mul,
          show A.Δ e₁ * A.Δ e' * (A.νL (A.t e₁) * A.νK (A.s e')) =
            A.Δ e₁ * A.νL (A.t e₁) * (A.Δ e' * A.νK (A.s e')) by ring,
          show A.Δ e₂ * A.Δ e' * (A.νL (A.t e₂) * A.νK (A.s e')) =
            A.Δ e₂ * A.νL (A.t e₂) * (A.Δ e' * A.νK (A.s e')) by ring]
      · rw [Complex.ofReal_zero]
    · split_ifs
      · rw [Complex.ofReal_one]
      · rw [Complex.ofReal_zero]
  unitary_right e₁ e₂ a h h₁ h₂ := by
    have hpos : ∀ e, 0 < φ (A.Δ e * A.νK (A.s e)) := fun e => by
      rw [map_mul]
      exact mul_pos (A.Δ_pos e) (A.νK_pos _)
    have key := sum_mul_eq_ite_of_scaled φ (fun e => A.s e = a) (fun e => A.S e e₁)
      (fun e => A.S e e₂) (fun e => A.Δ e * A.νL (A.t e))
      (fun e => by
        rw [map_mul]
        exact mul_pos (A.Δ_pos e) (A.νL_pos _))
      (hpos e₁) (hpos e₂) A.k_pos (q := e₁ = e₂) (fun h => by rw [h])
      (A.right e₁ e₂ a h h₁ h₂)
    have hcast := congrArg (fun x : ℝ => (x : ℂ)) key
    simp only [Complex.ofReal_sum] at hcast
    refine (Finset.sum_congr rfl fun e _ => ?_).trans (hcast.trans ?_)
    · split_ifs
      · rw [Complex.conj_ofReal, ← Complex.ofReal_mul,
          show A.Δ e * A.Δ e₁ * (A.νL (A.t e) * A.νK (A.s e₁)) =
            A.Δ e₁ * A.νK (A.s e₁) * (A.Δ e * A.νL (A.t e)) by ring,
          show A.Δ e * A.Δ e₂ * (A.νL (A.t e) * A.νK (A.s e₂)) =
            A.Δ e₂ * A.νK (A.s e₂) * (A.Δ e * A.νL (A.t e)) by ring]
      · rw [Complex.ofReal_zero]
    · split_ifs
      · rw [Complex.ofReal_one]
      · rw [Complex.ofReal_zero]
  flip e e' := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    by_cases hc : K.adj (A.s e) (A.s e') ∧ L.adj (A.t e) (A.t e')
    · have hr : 0 ≤ K.μ (A.s e) * L.μ (A.t e') / (K.μ (A.s e') * L.μ (A.t e)) :=
        div_nonneg (mul_nonneg (K.μ_pos _).le (L.μ_pos _).le)
          (mul_nonneg (K.μ_pos _).le (L.μ_pos _).le)
      have hν := A.hν e e' hc.1 hc.2
      have hμ := (K.μ_pos (A.s e')).ne'
      have hμ' := (L.μ_pos (A.t e)).ne'
      have hsq : φ (A.Δ e' * A.Δ e * (A.νL (A.t e') * A.νK (A.s e))) =
          K.μ (A.s e) * L.μ (A.t e') / (K.μ (A.s e') * L.μ (A.t e)) *
            φ (A.Δ e * A.Δ e' * (A.νL (A.t e) * A.νK (A.s e'))) := by
        rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
        field_simp
        linear_combination (φ (A.Δ e) * φ (A.Δ e')) * hν
      rw [hsq, Real.sqrt_mul hr, A.symm e' e]
      ring
    · rw [A.supp e e' hc, A.symm e' e, A.supp e e' hc, map_zero, zero_mul, zero_div, zero_mul,
        zero_div, mul_zero]
  dim := A.dim
  dim_pos := A.dim_pos
  sum_μ_t := A.sum_μ_t
  sum_μ_s := A.sum_μ_s
  β_eq := A.β_eq

/-- The scaled presentation of the connection of scaled data. -/
noncomputable def scaling :
    Scaling φ (fun a => φ (A.νK a)) (fun b => φ (A.νL b)) A.toConnection where
  S := A.S
  D e := A.Δ e * A.νL (A.t e)
  D_pos e := by
    rw [map_mul]
    exact mul_pos (A.Δ_pos e) (A.νL_pos _)
  κ := A.k
  κ_pos := A.k_pos
  W_eq e e' := by
    have h1 := (A.Δ_pos e).le
    have h2 := (A.Δ_pos e').le
    have h3 := (A.νL_pos (A.t e)).le
    have h4 := A.νL_pos (A.t e')
    have h5 := (A.νK_pos (A.s e')).le
    have hsq : Real.sqrt (φ (A.Δ e * A.Δ e' * (A.νL (A.t e) * A.νK (A.s e')))) =
        Real.sqrt (φ (A.Δ e * A.νL (A.t e))) * Real.sqrt (φ (A.Δ e' * A.νL (A.t e'))) *
          Real.sqrt (φ (A.νK (A.s e')) / φ (A.νL (A.t e'))) := by
      rw [← Real.sqrt_mul (by rw [map_mul]; exact mul_nonneg h1 h3),
        ← Real.sqrt_mul (mul_nonneg (by rw [map_mul]; exact mul_nonneg h1 h3)
          (by rw [map_mul]; exact mul_nonneg h2 h4.le))]
      congr 1
      simp only [map_mul]
      have := h4.ne'
      field_simp
    change ((φ (A.S e e') *
      Real.sqrt (φ (A.Δ e * A.Δ e' * (A.νL (A.t e) * A.νK (A.s e')))) / φ A.k : ℝ) : ℂ) = _
    rw [hsq]
    congr 1
    ring

/-- The scaled presentation of the conjugate of the connection of scaled data. -/
noncomputable def dualScaling :
    Scaling φ (fun b => φ (A.νL b)) (fun a => φ (A.νK a)) A.toConnection.dual where
  S e e' := A.S e' e
  D e := A.Δ e * A.νK (A.s e)
  D_pos e := by
    rw [map_mul]
    exact mul_pos (A.Δ_pos e) (A.νK_pos _)
  κ := A.k
  κ_pos := A.k_pos
  W_eq := (A.scaling.dual A.νK_pos A.νL_pos (fun e => A.Δ e * A.νK (A.s e)) fun e => by
    have := (A.νL_pos (A.t e)).ne'
    change φ (A.Δ e * A.νK (A.s e)) =
      φ (A.Δ e * A.νL (A.t e)) * (φ (A.νK (A.s e)) / φ (A.νL (A.t e)))
    rw [map_mul, map_mul]
    field_simp).W_eq

end ScaledData

end Scaled

end Connection

end Subfactor
