/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Sector

/-!
# The intertwiners of a level are the fields on the vertical edges

For two biunitary connections `γ`, `γ'` from `K` to `L`, a field `c` on the pairs of vertical
edges and a level `n`, the matrix `Subfactor.Connection.fieldMat γ γ' n c` is `T' (1 ⊗ c) T⋆`,
with `T`, `T'` the transfer matrices of `n` cells.  Conversely a matrix `Ξ` on the pairs
(vertical edge, path of `L` of length `n`) that intertwines the transports of the `n`-th level of
the string algebra of `K`, that is cut down by the two projections `startSupp` and that vanishes
between paths with different end points, is the matrix of a field on the pairs of parallel
vertical edges: conjugated by the transfer matrices it commutes with the matrix units of the
level.

## Main definitions

* `Subfactor.Connection.fieldMat`.

## Main results

* `Subfactor.Connection.fieldMat_apply`: the entries.
* `Subfactor.Connection.exists_field_of_transportMat`.
-/

open Matrix
open scoped ComplexConjugate Kronecker

namespace Subfactor

namespace Connection

variable {K L : StringGraph} (γ γ' : Connection K L) (n : ℕ)

/-- The projection `endSupp` is self-adjoint. -/
theorem conjTranspose_endSupp : (γ.endSupp n)ᴴ = γ.endSupp n := by
  rw [← conjTranspose_ampMat_mul_ampMat, conjTranspose_mul, conjTranspose_conjTranspose]

/-- The projection `startSupp` is self-adjoint. -/
theorem conjTranspose_startSupp : (γ.startSupp n)ᴴ = γ.startSupp n := by
  rw [← ampMat_mul_conjTranspose_ampMat, conjTranspose_mul, conjTranspose_conjTranspose]

/-- The adjoint of the transfer matrix absorbs the projection `endSupp` on its left. -/
theorem endSupp_mul_conjTranspose_ampMat : γ.endSupp n * (γ.ampMat n)ᴴ = (γ.ampMat n)ᴴ := by
  conv_rhs => rw [← γ.ampMat_mul_endSupp n, conjTranspose_mul, conjTranspose_endSupp]

/-- A level matrix, amplified, passes through the adjoint of the transfer matrix as its
transport. -/
theorem kronecker_mul_conjTranspose_ampMat (b : K.Level n) :
    (b.1 ⊗ₖ (1 : Matrix γ.E γ.E ℂ)) * (γ.ampMat n)ᴴ =
      (γ.ampMat n)ᴴ * γ.transportMat n b.1 := by
  rw [transportMat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, conjTranspose_ampMat_mul_ampMat,
    endSupp_mul_kronecker, Matrix.mul_assoc, endSupp_mul_conjTranspose_ampMat]

/-- The transport of a level matrix passes through the transfer matrix as its amplification. -/
theorem transportMat_mul_ampMat (b : K.Level n) :
    γ.transportMat n b.1 * γ.ampMat n =
      γ.ampMat n * (b.1 ⊗ₖ (1 : Matrix γ.E γ.E ℂ)) := by
  rw [transportMat, Matrix.mul_assoc, conjTranspose_ampMat_mul_ampMat, Matrix.mul_assoc,
    ← endSupp_mul_kronecker, ← Matrix.mul_assoc, ampMat_mul_endSupp]

/-- The matrix `T' (1 ⊗ c) T⋆` of a field `c` on the pairs of vertical edges. -/
def fieldMat (c : Matrix γ'.E γ.E ℂ) : Matrix (γ'.E × L.Path n) (γ.E × L.Path n) ℂ :=
  γ'.ampMat n * ((1 : Matrix (K.Path n) (K.Path n) ℂ) ⊗ₖ c) * (γ.ampMat n)ᴴ

/-- The entries of the transfer matrix followed by a field. -/
theorem ampMat_mul_kronecker_apply (c : Matrix γ'.E γ.E ℂ) (q : γ'.E × L.Path n)
    (ζ : K.Path n) (e₁ : γ.E) :
    (γ'.ampMat n * ((1 : Matrix (K.Path n) (K.Path n) ℂ) ⊗ₖ c)) q (ζ, e₁) =
      ∑ f₁, γ'.amp ζ q.2 q.1 f₁ * c f₁ e₁ := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single ζ]
  · refine Finset.sum_congr rfl fun f₁ _ => ?_
    rw [kronecker_apply, Matrix.one_apply_eq, one_mul, ampMat_apply]
  · intro ζ' _ hζ'
    exact Finset.sum_eq_zero fun f₁ _ => by
      rw [kronecker_apply, Matrix.one_apply_ne hζ', zero_mul, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The entries of the matrix of a field. -/
theorem fieldMat_apply (c : Matrix γ'.E γ.E ℂ) (q : γ'.E × L.Path n) (q' : γ.E × L.Path n) :
    fieldMat γ γ' n c q q' = ∑ ζ : K.Path n, ∑ f₁, ∑ e₁,
      γ'.amp ζ q.2 q.1 f₁ * c f₁ e₁ * conj (γ.amp ζ q'.2 q'.1 e₁) := by
  rw [fieldMat, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [ampMat_mul_kronecker_apply, Finset.sum_mul]
  rfl

variable {γ γ' n}

/-- The intertwiners of level `n` of the transports of two connections are the fields on the
pairs of parallel vertical edges: `Ξ = T' (1 ⊗ c) T⋆`. -/
theorem exists_field_of_transportMat
    (Ξ : Matrix (γ'.E × L.Path n) (γ.E × L.Path n) ℂ)
    (hΞ : ∀ b : K.Level n, γ'.transportMat n b.1 * Ξ = Ξ * γ.transportMat n b.1)
    (hcut : ∀ q q', ¬ (q.2.1 0 = γ'.t q.1 ∧ q'.2.1 0 = γ.t q'.1 ∧ q.2.last = q'.2.last) →
      Ξ q q' = 0) :
    ∃ c : Matrix γ'.E γ.E ℂ,
      (∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0) ∧ Ξ = fieldMat γ γ' n c := by
  classical
  set Y : Matrix (K.Path n × γ'.E) (K.Path n × γ.E) ℂ :=
    (γ'.ampMat n)ᴴ * Ξ * γ.ampMat n with hY
  -- `Ξ` is recovered from `Y`
  have hΞY : Ξ = γ'.ampMat n * Y * (γ.ampMat n)ᴴ := by
    have h1 : γ'.startSupp n * Ξ * γ.startSupp n = Ξ := by
      ext q q'
      rw [startSupp, startSupp, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h : q.2.1 0 = γ'.t q.1 ∧ q'.2.1 0 = γ.t q'.1 ∧ q.2.last = q'.2.last
      · rw [if_pos h.1.symm, if_pos h.2.1.symm, one_mul, mul_one]
      · rw [hcut q q' h, mul_zero, zero_mul]
    rw [hY, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ampMat_mul_conjTranspose_ampMat,
      Matrix.mul_assoc _ (γ.ampMat n), ampMat_mul_conjTranspose_ampMat, h1]
  -- `Y` commutes with the amplified level
  have hcomm : ∀ b : K.Level n, (b.1 ⊗ₖ (1 : Matrix γ'.E γ'.E ℂ)) * Y =
      Y * (b.1 ⊗ₖ (1 : Matrix γ.E γ.E ℂ)) := by
    intro b
    rw [hY, ← Matrix.mul_assoc, ← Matrix.mul_assoc, kronecker_mul_conjTranspose_ampMat,
      Matrix.mul_assoc ((γ'.ampMat n)ᴴ), hΞ b, Matrix.mul_assoc, Matrix.mul_assoc,
      transportMat_mul_ampMat]
    simp only [Matrix.mul_assoc]
  -- the entries of the two products
  have hleft : ∀ (x : Matrix (K.Path n) (K.Path n) ℂ) (ζ : K.Path n) (f₁ : γ'.E)
      (p' : K.Path n × γ.E), ((x ⊗ₖ (1 : Matrix γ'.E γ'.E ℂ)) * Y) (ζ, f₁) p' =
        ∑ ζ'', x ζ ζ'' * Y (ζ'', f₁) p' := by
    intro x ζ f₁ p'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ζ'' _ => ?_
    rw [Finset.sum_eq_single f₁]
    · rw [kronecker_apply, Matrix.one_apply_eq, mul_one]
    · intro f'' _ hf''
      rw [kronecker_apply, Matrix.one_apply_ne hf''.symm, mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hright : ∀ (x : Matrix (K.Path n) (K.Path n) ℂ) (p : K.Path n × γ'.E) (ζ' : K.Path n)
      (e₁ : γ.E), (Y * (x ⊗ₖ (1 : Matrix γ.E γ.E ℂ))) p (ζ', e₁) =
        ∑ ζ'', Y p (ζ'', e₁) * x ζ'' ζ' := by
    intro x p ζ' e₁
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ζ'' _ => ?_
    rw [Finset.sum_eq_single e₁]
    · rw [kronecker_apply, Matrix.one_apply_eq, mul_one]
    · intro e'' _ he''
      rw [kronecker_apply, Matrix.one_apply_ne he'', mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  -- the matrix units
  have hunit : ∀ (p q : K.Path n), p.last = q.last → ∀ (ζ ζ' : K.Path n) (f₁ : γ'.E)
      (e₁ : γ.E), (if p = ζ then Y (q, f₁) (ζ', e₁) else 0) =
        if q = ζ' then Y (ζ, f₁) (p, e₁) else 0 := by
    intro p q hpq ζ ζ' f₁ e₁
    have h := congrFun (congrFun (hcomm (StringGraph.levelUnit p q hpq)) (ζ, f₁)) (ζ', e₁)
    rw [hleft, hright] at h
    have h1 : ∑ ζ'', (StringGraph.levelUnit p q hpq).1 ζ ζ'' * Y (ζ'', f₁) (ζ', e₁) =
        if p = ζ then Y (q, f₁) (ζ', e₁) else 0 := by
      rw [Finset.sum_eq_single q]
      · show Matrix.single p q (1 : ℂ) ζ q * _ = _
        rw [Matrix.single_apply]
        by_cases hp : p = ζ
        · rw [if_pos ⟨hp, rfl⟩, if_pos hp, one_mul]
        · rw [if_neg fun hh => hp hh.1, if_neg hp, zero_mul]
      · intro ζ'' _ hζ''
        show Matrix.single p q (1 : ℂ) ζ ζ'' * _ = _
        rw [Matrix.single_apply, if_neg fun hh => hζ'' hh.2.symm, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have h2 : ∑ ζ'', Y (ζ, f₁) (ζ'', e₁) * (StringGraph.levelUnit p q hpq).1 ζ'' ζ' =
        if q = ζ' then Y (ζ, f₁) (p, e₁) else 0 := by
      rw [Finset.sum_eq_single p]
      · show _ * Matrix.single p q (1 : ℂ) p ζ' = _
        rw [Matrix.single_apply]
        by_cases hq : q = ζ'
        · rw [if_pos ⟨rfl, hq⟩, if_pos hq, mul_one]
        · rw [if_neg fun hh => hq hh.2, if_neg hq, mul_zero]
      · intro ζ'' _ hζ''
        show _ * Matrix.single p q (1 : ℂ) ζ'' ζ' = _
        rw [Matrix.single_apply, if_neg fun hh => hζ'' hh.1.symm, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [← h1, ← h2]
    exact h
  -- `Y` is diagonal in the paths, and constant along the paths with one end point
  have hdiag : ∀ (ζ ζ' : K.Path n) (f₁ : γ'.E) (e₁ : γ.E), ζ ≠ ζ' →
      Y (ζ, f₁) (ζ', e₁) = 0 := by
    intro ζ ζ' f₁ e₁ hne
    have h := hunit ζ ζ rfl ζ ζ' f₁ e₁
    rwa [if_pos rfl, if_neg hne] at h
  have hconst : ∀ (p q : K.Path n), p.last = q.last → ∀ (f₁ : γ'.E) (e₁ : γ.E),
      Y (q, f₁) (q, e₁) = Y (p, f₁) (p, e₁) := by
    intro p q hpq f₁ e₁
    have h := hunit p q hpq p q f₁ e₁
    rwa [if_pos rfl, if_pos rfl] at h
  -- `Y` vanishes between vertical edges with different lower ends
  have hYt : ∀ (p : K.Path n × γ'.E) (p' : K.Path n × γ.E), γ'.t p.2 ≠ γ.t p'.2 →
      Y p p' = 0 := by
    intro p p' hne
    rw [hY, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun q' _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [conjTranspose_apply, ampMat_apply, ampMat_apply]
    by_cases h1 : γ'.t p.2 = q.2.last
    · by_cases h2 : γ.t p'.2 = q'.2.last
      · rw [hcut q q' fun hh => hne (h1.trans (hh.2.2.trans h2.symm)), mul_zero, zero_mul]
      · rw [γ.amp_eq_zero_of_t_ne h2, mul_zero]
    · rw [γ'.amp_eq_zero_of_t_ne h1, star_zero, zero_mul, zero_mul]
  -- the field
  refine ⟨Matrix.of fun f₁ e₁ => if γ'.s f₁ = γ.s e₁ ∧ γ'.t f₁ = γ.t e₁ then
      (if h : ∃ ζ : K.Path n, ζ.last = γ.s e₁ then Y (h.choose, f₁) (h.choose, e₁) else 0)
      else 0, fun f e hfe => if_neg hfe, Matrix.ext fun q q' => ?_⟩
  rw [fieldMat_apply]
  have hfield : ∀ (ζ : K.Path n) (f₁ : γ'.E) (e₁ : γ.E), γ'.s f₁ = ζ.last → γ.s e₁ = ζ.last →
      (if γ'.s f₁ = γ.s e₁ ∧ γ'.t f₁ = γ.t e₁ then
        (if h : ∃ ζ : K.Path n, ζ.last = γ.s e₁ then Y (h.choose, f₁) (h.choose, e₁) else 0)
        else 0) = Y (ζ, f₁) (ζ, e₁) := by
    intro ζ f₁ e₁ hf he
    by_cases ht : γ'.t f₁ = γ.t e₁
    · have hex : ∃ ζ : K.Path n, ζ.last = γ.s e₁ := ⟨ζ, he.symm⟩
      rw [if_pos ⟨hf.trans he.symm, ht⟩, dif_pos hex]
      exact hconst ζ hex.choose (he.symm.trans hex.choose_spec.symm) f₁ e₁
    · rw [if_neg fun hh => ht hh.2, hYt (ζ, f₁) (ζ, e₁) ht]
  calc Ξ q q'
      = ∑ ζ' : K.Path n, ∑ e₁, ∑ ζ : K.Path n, ∑ f₁,
          γ'.amp ζ q.2 q.1 f₁ * Y (ζ, f₁) (ζ', e₁) * conj (γ.amp ζ' q'.2 q'.1 e₁) := by
        conv_lhs => rw [hΞY]
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ζ' _ => Finset.sum_congr rfl fun e₁ _ => ?_
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ζ _ => ?_
        rw [Finset.sum_mul]
        rfl
    _ = ∑ ζ' : K.Path n, ∑ e₁, ∑ f₁,
          γ'.amp ζ' q.2 q.1 f₁ * Y (ζ', f₁) (ζ', e₁) * conj (γ.amp ζ' q'.2 q'.1 e₁) := by
        refine Finset.sum_congr rfl fun ζ' _ => Finset.sum_congr rfl fun e₁ _ => ?_
        rw [Finset.sum_eq_single ζ']
        · intro ζ _ hζ
          exact Finset.sum_eq_zero fun f₁ _ => by
            rw [hdiag ζ ζ' f₁ e₁ hζ, mul_zero, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
    _ = ∑ ζ : K.Path n, ∑ f₁, ∑ e₁, γ'.amp ζ q.2 q.1 f₁ *
          (Matrix.of fun f₁ e₁ => if γ'.s f₁ = γ.s e₁ ∧ γ'.t f₁ = γ.t e₁ then
            (if h : ∃ ζ : K.Path n, ζ.last = γ.s e₁ then Y (h.choose, f₁) (h.choose, e₁) else 0)
            else 0) f₁ e₁ * conj (γ.amp ζ q'.2 q'.1 e₁) := by
        refine Finset.sum_congr rfl fun ζ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f₁ _ => Finset.sum_congr rfl fun e₁ _ => ?_
        rw [Matrix.of_apply]
        by_cases hf : γ'.s f₁ = ζ.last
        · by_cases he : γ.s e₁ = ζ.last
          · rw [hfield ζ f₁ e₁ hf he]
          · rw [γ.amp_eq_zero_of_s_ne he, map_zero, mul_zero, mul_zero]
        · rw [γ'.amp_eq_zero_of_s_ne hf, zero_mul, zero_mul, zero_mul, zero_mul]

end Connection

end Subfactor
