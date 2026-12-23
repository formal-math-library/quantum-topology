/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Field

/-!
# The fields of two consecutive levels

Let `γ`, `γ'` be biunitary connections from `K` to `L` and `c`, `c₁` two fields on the pairs of
parallel vertical edges.  If the matrix `T' (1 ⊗ c₁) T⋆` of `c₁` at the level `n + 1` is the
matrix of `c` at the level `n`, included in the level `n + 1`, then `c W = W' c₁` on the rows of
the vertical edges out of the end points of the paths of length `n`: multiply by the transfer
matrix of `γ` on the right, split off the last cell, and cancel the transfer matrix of `γ'` on
the left.

## Main results

* `Subfactor.Connection.fieldMat_mul_ampMat`: `T' (1 ⊗ c) T⋆ T = T' (1 ⊗ c)`.
* `Subfactor.Connection.sum_mul_W_eq_of_fieldMat_succ`.
-/

open Matrix
open scoped ComplexConjugate Kronecker

namespace Subfactor

namespace Connection

variable {K L : StringGraph} {γ γ' : Connection K L} {n : ℕ}

/-- A field on the pairs of vertical edges with the same upper end, amplified, commutes with the
projections `endSupp`. -/
theorem kronecker_mul_endSupp {c : Matrix γ'.E γ.E ℂ} (hc : ∀ f e, γ'.s f ≠ γ.s e → c f e = 0) :
    ((1 : Matrix (K.Path n) (K.Path n) ℂ) ⊗ₖ c) * γ.endSupp n =
      γ'.endSupp n * ((1 : Matrix (K.Path n) (K.Path n) ℂ) ⊗ₖ c) := by
  ext p p'
  rw [endSupp, endSupp, Matrix.mul_diagonal, Matrix.diagonal_mul, kronecker_apply,
    Matrix.one_apply]
  by_cases hp : p.1 = p'.1
  · rw [if_pos hp, one_mul]
    by_cases hs : γ'.s p.2 = γ.s p'.2
    · rw [hs, hp, mul_comm]
    · rw [hc _ _ hs, zero_mul, mul_zero]
  · rw [if_neg hp, zero_mul, zero_mul, mul_zero]

/-- The matrix of a field followed by the transfer matrix. -/
theorem fieldMat_mul_ampMat {c : Matrix γ'.E γ.E ℂ} (hc : ∀ f e, γ'.s f ≠ γ.s e → c f e = 0) :
    fieldMat γ γ' n c * γ.ampMat n =
      γ'.ampMat n * ((1 : Matrix (K.Path n) (K.Path n) ℂ) ⊗ₖ c) := by
  rw [fieldMat, Matrix.mul_assoc, conjTranspose_ampMat_mul_ampMat, Matrix.mul_assoc,
    kronecker_mul_endSupp hc, ← Matrix.mul_assoc, ampMat_mul_endSupp]

/-- The matrix of a field followed by the transfer matrix, entry by entry. -/
theorem sum_fieldMat_mul_amp {c : Matrix γ'.E γ.E ℂ} (hc : ∀ f e, γ'.s f ≠ γ.s e → c f e = 0)
    (q : γ'.E × L.Path n) (ζ : K.Path n) (e₁ : γ.E) :
    ∑ e, ∑ η : L.Path n, fieldMat γ γ' n c q (e, η) * γ.amp ζ η e e₁ =
      ∑ f₁, γ'.amp ζ q.2 q.1 f₁ * c f₁ e₁ := by
  rw [← ampMat_mul_kronecker_apply, ← fieldMat_mul_ampMat hc, Matrix.mul_apply,
    Fintype.sum_prod_type]
  rfl

/-- One more cell on the right: a sum against the transfer matrix of `n + 1` cells, over the
paths that end at `w`, is a sum against the transfer matrix of `n` cells and the last cell. -/
theorem sum_ite_mul_amp_succ (γ : Connection K L) (M : γ.E → L.Path n → ℂ) (w : L.V)
    (ζ : K.Path (n + 1)) (e₁ : γ.E) :
    ∑ e, ∑ η : L.Path (n + 1), (if w = η.last then M e η.init else 0) * γ.amp ζ η e e₁ =
      if γ.s e₁ = ζ.last ∧ γ.t e₁ = w then
        ∑ e₀, (∑ e, ∑ η₀ : L.Path n, M e η₀ * γ.amp ζ.init η₀ e e₀) * γ.W e₀ e₁ else 0 := by
  have h1 : ∀ e, ∑ η : L.Path (n + 1), (if w = η.last then M e η.init else 0) * γ.amp ζ η e e₁ =
      ∑ η₀ : L.Path n, M e η₀ * (if γ.s e₁ = ζ.last ∧ γ.t e₁ = w then
        ∑ f, γ.amp ζ.init η₀ e f * γ.W f e₁ else 0) := by
    intro e
    refine (StringGraph.Path.sum_init_last fun η₀ w' => (if w = w' then M e η₀ else 0) *
      (if γ.s e₁ = ζ.last ∧ γ.t e₁ = w' then ∑ f, γ.amp ζ.init η₀ e f * γ.W f e₁ else 0)).trans ?_
    refine Finset.sum_congr rfl fun η₀ _ => ?_
    rw [Finset.sum_eq_single w]
    · by_cases hadj : L.adj η₀.last w
      · rw [if_pos hadj, if_pos rfl]
      · rw [if_neg hadj]
        by_cases hcond : γ.s e₁ = ζ.last ∧ γ.t e₁ = w
        · have h0 : ∑ f, γ.amp ζ.init η₀ e f * γ.W f e₁ = 0 := Finset.sum_eq_zero fun f _ => by
            by_cases hf : γ.t f = η₀.last
            · rw [γ.W_eq_zero f e₁ fun hh => hadj (hf ▸ hcond.2 ▸ hh.2), mul_zero]
            · rw [γ.amp_eq_zero_of_t_ne hf, zero_mul]
          rw [if_pos hcond, h0, mul_zero]
        · rw [if_neg hcond, mul_zero]
    · intro w' _ hw'
      rw [if_neg (show ¬ w = w' from fun hh => hw' hh.symm), zero_mul, ite_self]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun e _ => h1 e]
  by_cases hcond : γ.s e₁ = ζ.last ∧ γ.t e₁ = w
  · simp only [if_pos hcond]
    calc ∑ e, ∑ η₀ : L.Path n, M e η₀ * ∑ f, γ.amp ζ.init η₀ e f * γ.W f e₁
        = ∑ e, ∑ η₀ : L.Path n, ∑ f, M e η₀ * γ.amp ζ.init η₀ e f * γ.W f e₁ :=
          Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun η₀ _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun f _ => (mul_assoc _ _ _).symm
      _ = ∑ e, ∑ f, ∑ η₀ : L.Path n, M e η₀ * γ.amp ζ.init η₀ e f * γ.W f e₁ :=
          Finset.sum_congr rfl fun e _ => Finset.sum_comm
      _ = ∑ f, ∑ e, ∑ η₀ : L.Path n, M e η₀ * γ.amp ζ.init η₀ e f * γ.W f e₁ := Finset.sum_comm
      _ = ∑ e₀, (∑ e, ∑ η₀ : L.Path n, M e η₀ * γ.amp ζ.init η₀ e e₀) * γ.W e₀ e₁ :=
          Finset.sum_congr rfl fun f _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun e _ => (Finset.sum_mul _ _ _).symm
  · simp only [if_neg hcond, mul_zero, Finset.sum_const_zero]

/-- Cancelling the transfer matrix on the left: a function on the vertical edges out of the end
point of a path, from its image under the transfer matrix. -/
theorem eq_sum_conj_amp_mul_sum_amp (γ : Connection K L) (A : γ.E → ℂ) (ζ₀ : K.Path n)
    {f₀ : γ.E} (hf₀ : γ.s f₀ = ζ₀.last) :
    A f₀ = ∑ f, ∑ η₀ : L.Path n, conj (γ.amp ζ₀ η₀ f f₀) * ∑ f₁, γ.amp ζ₀ η₀ f f₁ * A f₁ := by
  symm
  calc ∑ f, ∑ η₀ : L.Path n, conj (γ.amp ζ₀ η₀ f f₀) * ∑ f₁, γ.amp ζ₀ η₀ f f₁ * A f₁
      = ∑ f, ∑ η₀ : L.Path n, ∑ f₁, conj (γ.amp ζ₀ η₀ f f₀) * γ.amp ζ₀ η₀ f f₁ * A f₁ :=
        Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun η₀ _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun f₁ _ => (mul_assoc _ _ _).symm
    _ = ∑ f, ∑ f₁, ∑ η₀ : L.Path n, conj (γ.amp ζ₀ η₀ f f₀) * γ.amp ζ₀ η₀ f f₁ * A f₁ :=
        Finset.sum_congr rfl fun f _ => Finset.sum_comm
    _ = ∑ f₁, ∑ f, ∑ η₀ : L.Path n, conj (γ.amp ζ₀ η₀ f f₀) * γ.amp ζ₀ η₀ f f₁ * A f₁ :=
        Finset.sum_comm
    _ = ∑ f₁, (if f₀ = f₁ then 1 else 0) * A f₁ :=
        Finset.sum_congr rfl fun f₁ _ => by
          have h := γ.sum_conj_amp_mul_amp ζ₀ ζ₀ f₀ f₁
          rw [Finset.sum_congr rfl fun f _ => (Finset.sum_mul _ _ _).symm, ← Finset.sum_mul, h]
          by_cases hff : f₀ = f₁
          · rw [if_pos ⟨rfl, hff, hf₀⟩, if_pos hff]
          · rw [if_neg fun hh => hff hh.2.1, if_neg hff]
    _ = A f₀ := by
        simp only [ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- If the matrix of the field `c₁` at the level `n + 1` is the matrix of the field `c` at the
level `n`, included in the level `n + 1`, then `c W = W' c₁` on the rows of the vertical edges
out of the end points of the paths of length `n`. -/
theorem sum_mul_W_eq_of_fieldMat_succ {c c₁ : Matrix γ'.E γ.E ℂ}
    (hc : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c f e = 0)
    (hc₁ : ∀ f e, ¬ (γ'.s f = γ.s e ∧ γ'.t f = γ.t e) → c₁ f e = 0)
    (h : ∀ (f : γ'.E) (e : γ.E) (η η' : L.Path (n + 1)),
      fieldMat γ γ' (n + 1) c₁ (f, η) (e, η') =
        if η.last = η'.last then fieldMat γ γ' n c (f, η.init) (e, η'.init) else 0)
    (ζ₀ : K.Path n) {f₀ : γ'.E} (hf₀ : γ'.s f₀ = ζ₀.last) (e₁ : γ.E) :
    ∑ e₀, c f₀ e₀ * γ.W e₀ e₁ = ∑ f₁, γ'.W f₀ f₁ * c₁ f₁ e₁ := by
  by_cases hadj : K.adj ζ₀.last (γ.s e₁) ∧ L.adj (γ'.t f₀) (γ.t e₁)
  swap
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro f₁ _
      by_cases hp : γ'.s f₁ = γ.s e₁ ∧ γ'.t f₁ = γ.t e₁
      · rw [γ'.W_eq_zero f₀ f₁ fun hh => hadj ⟨hf₀ ▸ hp.1 ▸ hh.1, hp.2 ▸ hh.2⟩, zero_mul]
      · rw [hc₁ f₁ e₁ hp, mul_zero]
    · intro e₀ _
      by_cases hp : γ'.s f₀ = γ.s e₀ ∧ γ'.t f₀ = γ.t e₀
      · rw [γ.W_eq_zero e₀ e₁ fun hh => hadj ⟨hf₀ ▸ hp.1.symm ▸ hh.1, hp.2.symm ▸ hh.2⟩,
          mul_zero]
      · rw [hc f₀ e₀ hp, zero_mul]
  obtain ⟨hK, hL⟩ := hadj
  have hcs : ∀ f e, γ'.s f ≠ γ.s e → c f e = 0 := fun f e hh => hc f e fun hp => hh hp.1
  have hcs₁ : ∀ f e, γ'.s f ≠ γ.s e → c₁ f e = 0 := fun f e hh => hc₁ f e fun hp => hh hp.1
  -- the two sides against the transfer matrix of `γ'`
  have key : ∀ (f : γ'.E) (η₀ : L.Path n), η₀.last = γ'.t f₀ →
      ∑ f₀', γ'.amp ζ₀ η₀ f f₀' * ∑ f₁, γ'.W f₀' f₁ * c₁ f₁ e₁ =
        ∑ f₀', γ'.amp ζ₀ η₀ f f₀' * ∑ e₀, c f₀' e₀ * γ.W e₀ e₁ := by
    intro f η₀ hη₀
    have hL' : L.adj η₀.last (γ.t e₁) := hη₀ ▸ hL
    have h1 := sum_fieldMat_mul_amp hcs₁ (f, η₀.snoc (γ.t e₁) hL') (ζ₀.snoc (γ.s e₁) hK) e₁
    rw [Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun η' _ => by
        rw [h f e (η₀.snoc (γ.t e₁) hL') η'],
      sum_ite_mul_amp_succ γ (fun e η₀' => fieldMat γ γ' n c
        (f, (η₀.snoc (γ.t e₁) hL').init) (e, η₀')) (η₀.snoc (γ.t e₁) hL').last
        (ζ₀.snoc (γ.s e₁) hK) e₁] at h1
    simp only [StringGraph.Path.last_snoc, StringGraph.Path.init_snoc, and_self, if_true] at h1
    rw [Finset.sum_congr rfl fun e₀ _ => by rw [sum_fieldMat_mul_amp hcs (f, η₀) ζ₀ e₀]] at h1
    calc ∑ f₀', γ'.amp ζ₀ η₀ f f₀' * ∑ f₁, γ'.W f₀' f₁ * c₁ f₁ e₁
        = ∑ f₁, (∑ f₀', γ'.amp ζ₀ η₀ f f₀' * γ'.W f₀' f₁) * c₁ f₁ e₁ := by
          rw [Finset.sum_congr rfl fun f₀' _ => Finset.mul_sum _ _ _, Finset.sum_comm]
          refine Finset.sum_congr rfl fun f₁ _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun f₀' _ => (mul_assoc _ _ _).symm
      _ = ∑ f₁, γ'.amp (ζ₀.snoc (γ.s e₁) hK) (η₀.snoc (γ.t e₁) hL') f f₁ * c₁ f₁ e₁ :=
          Finset.sum_congr rfl fun f₁ _ => by
            by_cases hp : γ'.s f₁ = γ.s e₁ ∧ γ'.t f₁ = γ.t e₁
            · rw [amp_succ, StringGraph.Path.last_snoc, StringGraph.Path.last_snoc,
                StringGraph.Path.init_snoc, StringGraph.Path.init_snoc, if_pos hp]
            · rw [hc₁ f₁ e₁ hp, mul_zero, mul_zero]
      _ = ∑ e₀, (∑ f₀', γ'.amp ζ₀ η₀ f f₀' * c f₀' e₀) * γ.W e₀ e₁ := h1.symm
      _ = ∑ f₀', γ'.amp ζ₀ η₀ f f₀' * ∑ e₀, c f₀' e₀ * γ.W e₀ e₁ := by
          rw [Finset.sum_congr rfl fun f₀' _ => Finset.mul_sum _ _ _, Finset.sum_comm]
          refine Finset.sum_congr rfl fun e₀ _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun f₀' _ => mul_assoc _ _ _
  rw [γ'.eq_sum_conj_amp_mul_sum_amp (fun f₀' => ∑ e₀, c f₀' e₀ * γ.W e₀ e₁) ζ₀ hf₀,
    γ'.eq_sum_conj_amp_mul_sum_amp (fun f₀' => ∑ f₁, γ'.W f₀' f₁ * c₁ f₁ e₁) ζ₀ hf₀]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun η₀ _ => ?_
  by_cases hη₀ : γ'.t f₀ = η₀.last
  · rw [key f η₀ hη₀.symm]
  · rw [γ'.amp_eq_zero_of_t_ne hη₀, map_zero, zero_mul, zero_mul]

end Connection

end Subfactor
