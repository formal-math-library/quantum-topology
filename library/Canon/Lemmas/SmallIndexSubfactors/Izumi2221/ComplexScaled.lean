/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Flat
import Mathlib.Analysis.Complex.Order

/-!
# Connections with complex cells in a scaled gauge

`Subfactor.Connection.Scaled` presents connections whose cells are real in a suitable gauge. The
connection on the two `2221` graphs is not of this kind, so this file gives the presentation over
a commutative ring `R` with a ring homomorphism `ψ : R →+* ℂ`:

`W e e' = ψ (S e e') * √(D e * D e' * νK (s e') / νL (t e')) / κ`,

where `D` and `κ` are elements of `R` with positive image. In scaled data the matrix `S` is
Hermitian under `ψ`, so that no conjugation of `R` enters the polynomial identities.

## Main definitions

* `SmallIndexSubfactors.ComplexScaling`: a presentation of a connection, stable under products
  (`ComplexScaling.comp`) and valid for the connections of automorphisms (`ComplexScaling.ofAut`).
* `SmallIndexSubfactors.ComplexScaledData`: the data, with the two unitarity conditions in
  polynomial form; `toConnection`, `scaling` and `dualScaling`.

## Main results

* `SmallIndexSubfactors.flat_of_complexScaling`: a field is flat as soon as its rescaled form
  intertwines the matrices `S D` over `R`.
-/

open Matrix Subfactor
open scoped ComplexConjugate ComplexOrder

namespace SmallIndexSubfactors

variable {K L M : StringGraph} {R : Type} [CommRing R] (ψ : R →+* ℂ)

/-- An element with positive image has real image. -/
theorem ofReal_re_of_pos {x : R} (h : 0 < ψ x) : ((ψ x).re : ℂ) = ψ x :=
  Complex.ext rfl (Complex.pos_iff.1 h).2

/-- The real part of a positive image is positive. -/
theorem re_pos_of_pos {x : R} (h : 0 < ψ x) : 0 < (ψ x).re :=
  (Complex.pos_iff.1 h).1

/-- The images of a product of elements with positive images multiply in their real parts. -/
theorem re_map_mul {x : R} (y : R) (h : 0 < ψ x) : (ψ (x * y)).re = (ψ x).re * (ψ y).re := by
  rw [map_mul, ← ofReal_re_of_pos ψ h, Complex.re_ofReal_mul, Complex.ofReal_re]

/-- A scaled presentation over `R` of a connection with complex cells, with respect to weights
`νK`, `νL` of the vertices of the two graphs. -/
structure ComplexScaling (νK : K.V → ℝ) (νL : L.V → ℝ) (γ : Connection K L) where
  /-- The cells without their scales. -/
  S : γ.E → γ.E → R
  /-- The squared scale of a vertical edge. -/
  D : γ.E → R
  D_pos : ∀ e, 0 < ψ (D e)
  /-- The constant. -/
  κ : R
  κ_pos : 0 < ψ κ
  W_eq : ∀ e e', γ.W e e' = ψ (S e e') * ((Real.sqrt (ψ (D e)).re * Real.sqrt (ψ (D e')).re *
    Real.sqrt (νK (γ.s e') / νL (γ.t e')) / (ψ κ).re : ℝ) : ℂ)

namespace ComplexScaling

variable {ψ} {νK : K.V → ℝ} {νL : L.V → ℝ} {νM : M.V → ℝ}

/-- The presentation of a product. -/
def comp {γ : Connection K L} {δ : Connection L M} (hνK : ∀ a, 0 < νK a) (hνL : ∀ b, 0 < νL b)
    (σ : ComplexScaling ψ νK νL γ) (τ : ComplexScaling ψ νL νM δ) :
    ComplexScaling ψ νK νM (γ.comp δ) where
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
      rw [← Real.sqrt_mul (div_pos (hνK _) (hνL _)).le, ← q.2]
      congr 1
      have := (hνL (γ.t q.1.1)).ne'
      field_simp
    change γ.W p.1.1 q.1.1 * δ.W p.1.2 q.1.2 = _
    rw [σ.W_eq, τ.W_eq, hsq, map_mul, re_map_mul ψ _ (σ.D_pos _), re_map_mul ψ _ (σ.D_pos _),
      re_map_mul ψ _ σ.κ_pos, Real.sqrt_mul (re_pos_of_pos ψ (σ.D_pos _)).le,
      Real.sqrt_mul (re_pos_of_pos ψ (σ.D_pos _)).le]
    push_cast
    ring

/-- The presentation of the connection of an automorphism that preserves the weight `νK`. -/
def ofAut (θ : K.V ≃ K.V) (hadj : ∀ a b, K.adj (θ a) (θ b) ↔ K.adj a b)
    (hstart : ∀ a, K.start (θ a) ↔ K.start a) (hμ : ∀ a, K.μ (θ a) = K.μ a)
    (hν : ∀ a, νK (θ a) = νK a) (hνK : ∀ a, 0 < νK a) :
    ComplexScaling ψ νK νK (Connection.ofAut θ hadj hstart hμ) where
  S a b := if K.adj a b then 1 else 0
  D _ := 1
  D_pos _ := by
    rw [map_one]
    exact zero_lt_one
  κ := 1
  κ_pos := by
    rw [map_one]
    exact zero_lt_one
  W_eq a b := by
    change (if K.adj a b then (1 : ℂ) else 0) = ψ (if K.adj a b then 1 else 0) *
      ((Real.sqrt (ψ 1).re * Real.sqrt (ψ 1).re * Real.sqrt (νK b / νK (θ b)) / (ψ 1).re : ℝ) : ℂ)
    rw [hν, div_self (hνK b).ne', map_one, Complex.one_re, Real.sqrt_one, mul_one, mul_one,
      div_one, Complex.ofReal_one, mul_one]
    split_ifs <;> simp

end ComplexScaling

/-- **Flat fields in a complex scaled gauge.** If `ĉ`, supported on the pairs of parallel edges,
intertwines the matrices `S D` over `R` of two scaled connections (up to their constants), then
`ψ (ĉ f e) * √(D' f) / √(D e)` is a flat field. -/
theorem flat_of_complexScaling {νK : K.V → ℝ} {νL : L.V → ℝ} {γ γ' : Connection K L}
    (σ : ComplexScaling ψ νK νL γ) (σ' : ComplexScaling ψ νK νL γ') (ĉ : γ'.E → γ.E → R)
    (hsupp : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → ĉ f e = 0)
    (h : ∀ f e', σ'.κ * ((∑ e, ĉ f e * σ.S e e') * σ.D e') =
      σ.κ * ∑ f', σ'.S f f' * σ'.D f' * ĉ f' e') :
    (Matrix.of fun f e => ψ (ĉ f e) *
      ((Real.sqrt (ψ (σ'.D f)).re / Real.sqrt (ψ (σ.D e)).re : ℝ) : ℂ)) ∈
      Connection.Flat γ γ' := by
  refine ⟨fun f e hfe => ?_, ?_⟩
  · rw [Matrix.of_apply, hsupp f e hfe, map_zero, zero_mul]
  · ext f e'
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    set w : ℂ := ((Real.sqrt (ψ (σ'.D f)).re * Real.sqrt (νK (γ.s e') / νL (γ.t e')) : ℝ) : ℂ)
    have hs : ∀ x, 0 < ψ x → (Real.sqrt (ψ x).re : ℂ) ≠ 0 := fun x hx =>
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (re_pos_of_pos ψ hx)).ne'
    have hsq : ∀ x, 0 < ψ x → (Real.sqrt (ψ x).re : ℂ) * Real.sqrt (ψ x).re = ψ x :=
      fun x hx => by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (re_pos_of_pos ψ hx).le,
          ofReal_re_of_pos ψ hx]
    have hκ := σ.κ_pos.ne'
    have hκ' := σ'.κ_pos.ne'
    have hD := hs _ (σ.D_pos e')
    have hL : ∀ e, ψ (ĉ f e) *
        ((Real.sqrt (ψ (σ'.D f)).re / Real.sqrt (ψ (σ.D e)).re : ℝ) : ℂ) * γ.W e e' =
        w * Real.sqrt (ψ (σ.D e')).re / ψ σ.κ * ψ (ĉ f e * σ.S e e') := by
      intro e
      have := hs _ (σ.D_pos e)
      rw [σ.W_eq, map_mul]
      push_cast [w, ofReal_re_of_pos ψ σ.κ_pos]
      field_simp
    have hR : ∀ f', γ'.W f f' * (ψ (ĉ f' e') *
        ((Real.sqrt (ψ (σ'.D f')).re / Real.sqrt (ψ (σ.D e')).re : ℝ) : ℂ)) =
        w / (ψ σ'.κ * Real.sqrt (ψ (σ.D e')).re) * ψ (σ'.S f f' * σ'.D f' * ĉ f' e') := by
      intro f'
      by_cases hp : γ'.s f' = γ.s e' ∧ γ'.t f' = γ.t e'
      · have h1 := hsq _ (σ'.D_pos f')
        rw [σ'.W_eq, map_mul, map_mul, hp.1, hp.2]
        push_cast [w, ofReal_re_of_pos ψ σ'.κ_pos]
        field_simp
        linear_combination (ψ (σ'.S f f') * (Real.sqrt (ψ (σ'.D f)).re : ℂ) *
          (Real.sqrt (νK (γ.s e') / νL (γ.t e')) : ℂ) * ψ (ĉ f' e')) * h1
      · rw [hsupp f' e' hp, map_zero, zero_mul, mul_zero, mul_zero, map_zero, mul_zero]
    rw [Finset.sum_congr rfl fun e _ => hL e, Finset.sum_congr rfl fun f' _ => hR f',
      ← Finset.mul_sum, ← Finset.mul_sum, ← map_sum, ← map_sum]
    have key := congrArg ψ (h f e')
    rw [map_mul, map_mul, map_mul] at key
    have h2 := hsq _ (σ.D_pos e')
    field_simp
    linear_combination w * key + (w * ψ σ'.κ * ψ (∑ e, ĉ f e * σ.S e e')) * h2

/-- The field of `flat_of_complexScaling` is not zero when `ĉ` is not zero under `ψ`. -/
theorem flat_of_complexScaling_ne_zero {νK : K.V → ℝ} {νL : L.V → ℝ} {γ γ' : Connection K L}
    (σ : ComplexScaling ψ νK νL γ) (σ' : ComplexScaling ψ νK νL γ') (ĉ : γ'.E → γ.E → R)
    (f : γ'.E) (e : γ.E) (h : ψ (ĉ f e) ≠ 0) :
    (Matrix.of fun f e => ψ (ĉ f e) *
      ((Real.sqrt (ψ (σ'.D f)).re / Real.sqrt (ψ (σ.D e)).re : ℝ) : ℂ)) ≠ 0 := by
  intro h0
  have h1 := congrFun (congrFun h0 f) e
  rw [Matrix.of_apply, Matrix.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at h1
  exact h1.elim h (div_pos (Real.sqrt_pos.2 (re_pos_of_pos ψ (σ'.D_pos f)))
    (Real.sqrt_pos.2 (re_pos_of_pos ψ (σ.D_pos e)))).ne'

/-- **Flat fields from equations on enumerated edges.** The field of `flat_of_complexScaling`,
non-zero when one entry of `ĉ` is non-zero under `ψ`, from the intertwining equations along
enumerations `a`, `b` of the edges, with the sums taken over a relation `P` outside which `ĉ`
vanishes. -/
theorem exists_mem_flat_ne_zero_of_complexScaling {νK : K.V → ℝ} {νL : L.V → ℝ}
    {γ γ' : Connection K L} (σ : ComplexScaling ψ νK νL γ) (σ' : ComplexScaling ψ νK νL γ')
    (ĉ : γ'.E → γ.E → R)
    (hsupp : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → ĉ f e = 0) {ι ι' : Type} [Fintype ι]
    [Fintype ι'] (a : ι → γ.E) (b : ι' → γ'.E) (ha : Function.Bijective a)
    (hb : Function.Bijective b) (P : ι' → ι → Prop) [∀ i k, Decidable (P i k)]
    (hP : ∀ i k, ¬ P i k → ĉ (b i) (a k) = 0)
    (h : ∀ i j, σ'.κ * ((∑ k ∈ Finset.univ.filter (P i), ĉ (b i) (a k) * σ.S (a k) (a j)) *
        σ.D (a j)) = σ.κ * ∑ l ∈ Finset.univ.filter (fun l => P l j),
          σ'.S (b i) (b l) * σ'.D (b l) * ĉ (b l) (a j))
    (f₀ : γ'.E) (e₀ : γ.E) (h₀ : ψ (ĉ f₀ e₀) ≠ 0) :
    ∃ c, c ∈ Connection.Flat γ γ' ∧ c ≠ 0 := by
  refine ⟨_, flat_of_complexScaling ψ σ σ' ĉ hsupp fun f e' => ?_,
    flat_of_complexScaling_ne_zero ψ σ σ' ĉ f₀ e₀ h₀⟩
  obtain ⟨i, rfl⟩ := hb.2 f
  obtain ⟨j, rfl⟩ := ha.2 e'
  rw [← ha.sum_comp, ← hb.sum_comp,
    ← Finset.sum_filter_of_ne (s := Finset.univ) (p := P i) fun k _ hk => ?_,
    ← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun l => P l j) fun l _ hl => ?_]
  · exact h i j
  · by_contra hn
    exact hl (by rw [hP l j hn, mul_zero])
  · by_contra hn
    exact hk (by rw [hP i k hn, zero_mul])

/-- The unitarity sums of cells in a complex scaled gauge: rows `ψ (u₁ e) * √(P₁ * g e) / k` and
`ψ (u₂ e) * √(P₂ * g e) / k`, where `v₂` is the conjugate of `u₂`, are orthonormal when
`(∑ e, u₁ e * v₂ e * g e) * P` is `k * k` or `0` as the rows are equal or not, with `P` equal to
`P₁` and `P₂` for equal rows. -/
theorem sum_mul_conj_eq_ite_of_scaled {E : Type} [Fintype E] (p : E → Prop) [DecidablePred p]
    (u₁ u₂ v₂ g : E → R) (hv : ∀ e, conj (ψ (u₂ e)) = ψ (v₂ e)) (hg : ∀ e, 0 < ψ (g e))
    {P P₁ P₂ k : R} (hP : 0 < ψ P) (hP₁ : 0 < ψ P₁) (hP₂ : 0 < ψ P₂) (hk : 0 < ψ k) {q : Prop}
    [Decidable q] (hq : q → P₁ = P ∧ P₂ = P)
    (hsum : (∑ e, if p e then u₁ e * v₂ e * g e else 0) * P = if q then k * k else 0) :
    ∑ e, (if p e then (ψ (u₁ e) * ((Real.sqrt (ψ (P₁ * g e)).re / (ψ k).re : ℝ) : ℂ)) *
      conj (ψ (u₂ e) * ((Real.sqrt (ψ (P₂ * g e)).re / (ψ k).re : ℝ) : ℂ)) else 0) =
      if q then 1 else 0 := by
  have hterm : ∀ e, (if p e then (ψ (u₁ e) *
      ((Real.sqrt (ψ (P₁ * g e)).re / (ψ k).re : ℝ) : ℂ)) *
      conj (ψ (u₂ e) * ((Real.sqrt (ψ (P₂ * g e)).re / (ψ k).re : ℝ) : ℂ)) else 0) =
      ψ (if p e then u₁ e * v₂ e * g e else 0) *
        ((Real.sqrt (ψ P₁).re * Real.sqrt (ψ P₂).re : ℝ) / (ψ k * ψ k) : ℂ) := by
    intro e
    split_ifs
    · have h1 : (Real.sqrt (ψ (g e)).re : ℂ) * Real.sqrt (ψ (g e)).re = ψ (g e) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (re_pos_of_pos ψ (hg e)).le,
          ofReal_re_of_pos ψ (hg e)]
      rw [map_mul (starRingEnd ℂ), hv, Complex.conj_ofReal, re_map_mul ψ _ hP₁,
        re_map_mul ψ _ hP₂, Real.sqrt_mul (re_pos_of_pos ψ hP₁).le,
        Real.sqrt_mul (re_pos_of_pos ψ hP₂).le, map_mul, map_mul]
      push_cast [ofReal_re_of_pos ψ hk]
      linear_combination (ψ (u₁ e) * (Real.sqrt (ψ P₁).re : ℂ) * (Real.sqrt (ψ P₂).re : ℂ) *
        ψ (v₂ e) / (ψ k * ψ k)) * h1
    · rw [map_zero, zero_mul]
  rw [Finset.sum_congr rfl fun e _ => hterm e, ← Finset.sum_mul, ← map_sum]
  have key := congrArg ψ hsum
  rw [map_mul] at key
  by_cases hq' : q
  · rw [if_pos hq'] at key ⊢
    rw [(hq hq').1, (hq hq').2, Real.mul_self_sqrt (re_pos_of_pos ψ hP).le, ofReal_re_of_pos ψ hP]
    rw [map_mul] at key
    have := hk.ne'
    field_simp
    linear_combination key
  · rw [if_neg hq', map_zero] at key
    rw [if_neg hq', (mul_eq_zero.1 key).resolve_right hP.ne', zero_mul]

/-- Scaled data over `R` for a connection from `K` to `L` with complex cells: a matrix `S`,
Hermitian under `ψ` and supported on the cells, positive scales `Δ`, weights `νK`, `νL`
compatible with `μ` on the cells, a constant `k`, and the two unitarity conditions in polynomial
form. -/
structure ComplexScaledData (K L : StringGraph) where
  /-- The vertical edges. -/
  E : Type
  /-- The edges are finite in number. -/
  [fintype : Fintype E]
  /-- Equality of edges is decidable. -/
  [decEq : DecidableEq E]
  /-- The upper end. -/
  s : E → K.V
  /-- The lower end. -/
  t : E → L.V
  start_iff : ∀ e, K.start (s e) ↔ L.start (t e)
  /-- The cells without their scales. -/
  S : E → E → R
  /-- The scales of the edges. -/
  Δ : E → R
  /-- The weights of the vertices of `K`. -/
  νK : K.V → R
  /-- The weights of the vertices of `L`. -/
  νL : L.V → R
  /-- The constant. -/
  k : R
  Δ_pos : ∀ e, 0 < ψ (Δ e)
  νK_pos : ∀ a, 0 < ψ (νK a)
  νL_pos : ∀ b, 0 < ψ (νL b)
  k_pos : 0 < ψ k
  herm : ∀ e e', conj (ψ (S e e')) = ψ (S e' e)
  supp : ∀ e e', ¬ (K.adj (s e) (s e') ∧ L.adj (t e) (t e')) → S e e' = 0
  hν : ∀ e e', K.adj (s e) (s e') → L.adj (t e) (t e') →
    (ψ (νL (t e'))).re * (ψ (νK (s e))).re * (K.μ (s e') * L.μ (t e)) =
      K.μ (s e) * L.μ (t e') * ((ψ (νL (t e))).re * (ψ (νK (s e'))).re)
  left : ∀ (e₁ e₂ : E) (d : L.V), s e₁ = s e₂ → L.adj (t e₁) d → L.adj (t e₂) d →
    (∑ e', if t e' = d then S e₁ e' * S e' e₂ * (Δ e' * νK (s e')) else 0) *
      (Δ e₁ * νL (t e₁)) = if e₁ = e₂ then k * k else 0
  right : ∀ (e₁ e₂ : E) (a : K.V), t e₁ = t e₂ → K.adj a (s e₁) → K.adj a (s e₂) →
    (∑ e, if s e = a then S e₁ e * S e e₂ * (Δ e * νL (t e)) else 0) *
      (Δ e₁ * νK (s e₁)) = if e₁ = e₂ then k * k else 0
  /-- The dimension. -/
  dim : ℝ
  dim_pos : 0 < dim
  sum_μ_t : ∀ a, ∑ e, (if s e = a then L.μ (t e) else 0) = dim * K.μ a
  sum_μ_s : ∀ b, ∑ e, (if t e = b then K.μ (s e) else 0) = dim * L.μ b
  β_eq : K.β = L.β

namespace ComplexScaledData

variable {ψ} (A : ComplexScaledData ψ K L)

/-- The edge type is finite. -/
instance : Fintype A.E :=
  A.fintype

/-- Equality on the edge type is decidable. -/
instance : DecidableEq A.E :=
  A.decEq

/-- The connection of complex scaled data. -/
@[reducible] noncomputable def toConnection : Connection K L where
  E := A.E
  s := A.s
  t := A.t
  start_iff := A.start_iff
  W e e' := ψ (A.S e e') *
    ((Real.sqrt (ψ (A.Δ e * A.νL (A.t e) * (A.Δ e' * A.νK (A.s e')))).re / (ψ A.k).re : ℝ) : ℂ)
  W_eq_zero e e' h := by
    rw [A.supp e e' h, map_zero, zero_mul]
  unitary_left e₁ e₂ d h h₁ h₂ := by
    have hpos : ∀ e, 0 < ψ (A.Δ e * A.νL (A.t e)) := fun e => by
      rw [map_mul]
      exact mul_pos (A.Δ_pos e) (A.νL_pos _)
    exact sum_mul_conj_eq_ite_of_scaled ψ (fun e' => A.t e' = d) (A.S e₁) (A.S e₂)
      (fun e' => A.S e' e₂) (fun e' => A.Δ e' * A.νK (A.s e')) (fun e' => A.herm e₂ e')
      (fun e' => by
        rw [map_mul]
        exact mul_pos (A.Δ_pos e') (A.νK_pos _))
      (hpos e₁) (hpos e₁) (hpos e₂) A.k_pos (q := e₁ = e₂) (fun h => ⟨rfl, by rw [h]⟩)
      (A.left e₁ e₂ d h h₁ h₂)
  unitary_right e₁ e₂ a h h₁ h₂ := by
    have hpos : ∀ e, 0 < ψ (A.Δ e * A.νK (A.s e)) := fun e => by
      rw [map_mul]
      exact mul_pos (A.Δ_pos e) (A.νK_pos _)
    refine (Finset.sum_congr rfl fun e _ => ?_).trans
      (sum_mul_conj_eq_ite_of_scaled ψ (fun e => A.s e = a) (fun e => A.S e e₂)
        (fun e => A.S e e₁) (A.S e₁) (fun e => A.Δ e * A.νL (A.t e)) (fun e => A.herm e e₁)
        (fun e => by
          rw [map_mul]
          exact mul_pos (A.Δ_pos e) (A.νL_pos _))
        (hpos e₁) (hpos e₂) (hpos e₁) A.k_pos (q := e₁ = e₂) (fun h => ⟨by rw [h], rfl⟩)
        (.trans (by simp only [mul_comm (A.S e₁ _)]) (A.right e₁ e₂ a h h₁ h₂)))
    split_ifs
    · simp only [mul_comm (A.Δ e * A.νL (A.t e))]
      ring
    · rfl
  flip e e' := by
    rw [map_mul (starRingEnd ℂ), A.herm, Complex.conj_ofReal]
    by_cases hc : K.adj (A.s e) (A.s e') ∧ L.adj (A.t e) (A.t e')
    · have hr : 0 ≤ K.μ (A.s e) * L.μ (A.t e') / (K.μ (A.s e') * L.μ (A.t e)) :=
        div_nonneg (mul_nonneg (K.μ_pos _).le (L.μ_pos _).le)
          (mul_nonneg (K.μ_pos _).le (L.μ_pos _).le)
      have hν := A.hν e e' hc.1 hc.2
      have hμ := (K.μ_pos (A.s e')).ne'
      have hμ' := (L.μ_pos (A.t e)).ne'
      have hpL : ∀ f, 0 < ψ (A.Δ f * A.νL (A.t f)) := fun f => by
        rw [map_mul]
        exact mul_pos (A.Δ_pos f) (A.νL_pos _)
      have hsq : (ψ (A.Δ e' * A.νL (A.t e') * (A.Δ e * A.νK (A.s e)))).re =
          K.μ (A.s e) * L.μ (A.t e') / (K.μ (A.s e') * L.μ (A.t e)) *
            (ψ (A.Δ e * A.νL (A.t e) * (A.Δ e' * A.νK (A.s e')))).re := by
        simp only [re_map_mul ψ _ (hpL _), re_map_mul ψ _ (A.Δ_pos _)]
        field_simp
        linear_combination ((ψ (A.Δ e)).re * (ψ (A.Δ e')).re) * hν
      rw [hsq, Real.sqrt_mul hr]
      push_cast
      ring
    · rw [A.supp e' e fun h => hc ⟨K.adj_symm h.1, L.adj_symm h.2⟩, map_zero, zero_mul, zero_mul,
        mul_zero]
  dim := A.dim
  dim_pos := A.dim_pos
  sum_μ_t := A.sum_μ_t
  sum_μ_s := A.sum_μ_s
  β_eq := A.β_eq

/-- The scaled presentation of the connection of complex scaled data. -/
noncomputable def scaling :
    ComplexScaling ψ (fun a => (ψ (A.νK a)).re) (fun b => (ψ (A.νL b)).re) A.toConnection where
  S := A.S
  D e := A.Δ e * A.νL (A.t e)
  D_pos e := by
    rw [map_mul]
    exact mul_pos (A.Δ_pos e) (A.νL_pos _)
  κ := A.k
  κ_pos := A.k_pos
  W_eq e e' := by
    have hd : ∀ f, 0 < ψ (A.Δ f * A.νL (A.t f)) := fun f => by
      rw [map_mul]
      exact mul_pos (A.Δ_pos f) (A.νL_pos _)
    have h4 := (re_pos_of_pos ψ (A.νL_pos (A.t e')))
    change ψ (A.S e e') * _ = ψ (A.S e e') * _
    rw [re_map_mul ψ _ (hd e), ← Real.sqrt_mul (re_pos_of_pos ψ (hd e)).le,
      ← Real.sqrt_mul (mul_pos (re_pos_of_pos ψ (hd e)) (re_pos_of_pos ψ (hd e'))).le,
      re_map_mul ψ _ (A.Δ_pos e'), re_map_mul ψ _ (A.Δ_pos e')]
    congr 4
    have := h4.ne'
    field_simp

/-- The scaled presentation of the conjugate of the connection of complex scaled data. -/
noncomputable def dualScaling :
    ComplexScaling ψ (fun b => (ψ (A.νL b)).re) (fun a => (ψ (A.νK a)).re)
      A.toConnection.dual where
  S e e' := A.S e' e
  D e := A.Δ e * A.νK (A.s e)
  D_pos e := by
    rw [map_mul]
    exact mul_pos (A.Δ_pos e) (A.νK_pos _)
  κ := A.k
  κ_pos := A.k_pos
  W_eq e e' := by
    have hL : ∀ f, 0 < ψ (A.Δ f * A.νL (A.t f)) := fun f => by
      rw [map_mul]
      exact mul_pos (A.Δ_pos f) (A.νL_pos _)
    have hK : ∀ f, 0 < ψ (A.Δ f * A.νK (A.s f)) := fun f => by
      rw [map_mul]
      exact mul_pos (A.Δ_pos f) (A.νK_pos _)
    have h5 := (re_pos_of_pos ψ (A.νK_pos (A.s e')))
    change ψ (A.S e' e) * _ = ψ (A.S e' e) * _
    rw [re_map_mul ψ _ (hL e'), ← Real.sqrt_mul (re_pos_of_pos ψ (hK e)).le,
      ← Real.sqrt_mul (mul_pos (re_pos_of_pos ψ (hK e)) (re_pos_of_pos ψ (hK e'))).le,
      re_map_mul ψ (A.νK (A.s e')) (A.Δ_pos e'), re_map_mul ψ (A.νL (A.t e')) (A.Δ_pos e')]
    congr 4
    have := h5.ne'
    field_simp

end ComplexScaledData

end SmallIndexSubfactors
