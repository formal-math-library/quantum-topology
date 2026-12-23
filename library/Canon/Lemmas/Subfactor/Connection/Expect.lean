/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Big
import Canon.Lemmas.Subfactor.Connection.Cup
import Canon.Lemmas.Subfactor.Connection.SectorTrace

/-!
# The expectation of the large algebra of a connection

For a biunitary connection `α` from `K` to `L`, the large algebra `α.Big` consists of matrices,
indexed by the vertical edges, over the string algebra of `L`, and it contains the string algebra
of `K` through the sector of `α`.  The expectation `α.expect` onto the string algebra of `K`
applies the sector of the conjugate connection to every entry and closes the two vertical edges
with the cup of `α`:
`α.expect y = (dim α)⁻¹ ∑ f f', √(μ (t f) / μ (s f)) √(μ (t f') / μ (s f')) ᾱ(y f f') f f'`.

It is a right module map over the string algebra of `K`, because the cup is a flat field
(`Subfactor.Connection.expect_mul_ι`), and it preserves the trace, by the formula for the trace
of the entries of a sector (`Subfactor.Connection.tr_expect`).  Hence it is the expectation that
preserves the trace (`Subfactor.Connection.bigTr_expect`).

## Main definitions

* `Subfactor.Connection.expect`: the expectation of the large algebra onto the string algebra.
-/

open Matrix
open scoped ComplexConjugate

namespace Subfactor

namespace Connection

variable {K L : StringGraph} {α : Connection K L}

/-- The entries of an element of the large algebra start at the lower end of the row edge. -/
theorem Big.vertexProj_mul_val (y : α.Big) (e e' : α.E) :
    L.vertexProj (α.t e) * y.1 e e' = y.1 e e' := by
  have h1 : (Matrix.diagonal fun e => L.vertexProj (α.t e)) * y.1 = y.1 :=
    (congrArg (· * y.1) α.sector_one.symm).trans (Big.sector_one_mul y)
  have h := congrFun (congrFun h1 e) e'
  rwa [Matrix.diagonal_mul] at h

/-- The entries of an element of the large algebra start at the lower end of the column edge. -/
theorem Big.val_mul_vertexProj (y : α.Big) (e e' : α.E) :
    y.1 e e' * L.vertexProj (α.t e') = y.1 e e' := by
  have h1 : y.1 * (Matrix.diagonal fun e => L.vertexProj (α.t e)) = y.1 :=
    (congrArg (y.1 * ·) α.sector_one.symm).trans (Big.mul_sector_one y)
  have h := congrFun (congrFun h1 e) e'
  rwa [Matrix.mul_diagonal] at h

variable (α)

/-- The expectation of the large algebra onto the string algebra of `K`: the sector of the
conjugate connection on every entry, closed by the cup of `α`. -/
noncomputable def expect (y : α.Big) : K.Alg :=
  (α.dim : ℂ)⁻¹ • ∑ f, ∑ f', ((Real.sqrt (L.μ (α.t f) / K.μ (α.s f)) : ℂ) *
    (Real.sqrt (L.μ (α.t f') / K.μ (α.s f')) : ℂ)) • α.dual.sector (y.1 f f') f f'

/-- The expectation is a right module map over the string algebra of `K`. -/
theorem expect_mul_ι (y : α.Big) (b : K.Alg) : α.expect (y * α.ι b) = α.expect y * b := by
  unfold expect
  rw [smul_mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  have h1 : ∀ f', α.dual.sector ((y * α.ι b).1 f f') f f' =
      ∑ g, ∑ h, α.dual.sector (y.1 f g) f h * α.dual.sector (α.sector b g f') h f' := by
    intro f'
    rw [Big.coe_mul, coe_ι, Matrix.mul_apply, map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_mul, Matrix.mul_apply]
  calc ∑ f', ((Real.sqrt (L.μ (α.t f) / K.μ (α.s f)) : ℂ) *
        (Real.sqrt (L.μ (α.t f') / K.μ (α.s f')) : ℂ)) •
          α.dual.sector ((y * α.ι b).1 f f') f f'
      = ∑ f', ∑ g, ∑ h, (Real.sqrt (L.μ (α.t f) / K.μ (α.s f)) : ℂ) •
          (α.dual.sector (y.1 f g) f h * ((Real.sqrt (L.μ (α.t f') / K.μ (α.s f')) : ℂ) •
            α.dual.sector (α.sector b g f') h f')) := by
        refine Finset.sum_congr rfl fun f' _ => ?_
        rw [h1, Finset.smul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [mul_smul, mul_smul_comm]
    _ = ∑ g, ∑ h, (Real.sqrt (L.μ (α.t f) / K.μ (α.s f)) : ℂ) •
          (α.dual.sector (y.1 f g) f h * ∑ f', (Real.sqrt (L.μ (α.t f') / K.μ (α.s f')) : ℂ) •
            α.dual.sector (α.sector b g f') h f') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum, Finset.smul_sum]
    _ = ∑ g, ((Real.sqrt (L.μ (α.t f) / K.μ (α.s f)) : ℂ) *
          (Real.sqrt (L.μ (α.t g) / K.μ (α.s g)) : ℂ)) • α.dual.sector (y.1 f g) f g * b := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_congr rfl fun h _ => by rw [α.sum_smul_dual_sector_sector b g h],
          Finset.sum_eq_single g]
        · rw [if_pos rfl, mul_smul_comm, ← mul_assoc, smul_smul, smul_mul_assoc]
          congr 2
          exact sector_mul_vertexProj α.dual (y.1 f g) f g
        · intro h _ hh
          rw [if_neg (Ne.symm hh), mul_zero, smul_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h
    _ = (∑ g, ((Real.sqrt (L.μ (α.t f) / K.μ (α.s f)) : ℂ) *
          (Real.sqrt (L.μ (α.t g) / K.μ (α.s g)) : ℂ)) • α.dual.sector (y.1 f g) f g) * b :=
        (Finset.sum_mul _ _ _).symm

/-- The expectation preserves the trace. -/
theorem tr_expect (y : α.Big) : K.tr (α.expect y) = α.bigTr y := by
  have h1 : ∀ f, K.tr (∑ f', ((Real.sqrt (L.μ (α.t f) / K.μ (α.s f)) : ℂ) *
        (Real.sqrt (L.μ (α.t f') / K.μ (α.s f')) : ℂ)) • α.dual.sector (y.1 f f') f f') =
      ((L.mass / K.mass : ℝ) : ℂ) * L.tr (y.1 f f) := by
    intro f
    rw [map_sum, Finset.sum_eq_single f]
    · rw [map_smul, tr_sector_apply, if_pos rfl, Big.vertexProj_mul_val, smul_eq_mul,
        ← Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      have hK := K.μ_pos (α.s f)
      have hL := L.μ_pos (α.t f)
      rw [Real.mul_self_sqrt (by positivity)]
      by_cases hm : K.mass = 0
      · rw [hm, mul_zero, div_zero, div_zero, mul_zero]
      · field_simp
    · intro f' _ hf'
      rw [map_smul, tr_sector_apply, if_neg (Ne.symm hf'), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  unfold expect
  rw [map_smul, map_sum, Finset.sum_congr rfl fun f _ => h1 f, ← Finset.mul_sum, bigTr_apply,
    smul_eq_mul, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 2
  rw [mul_comm α.dim, ← div_div, div_eq_inv_mul (L.mass / K.mass)]

/-- The expectation is the expectation that preserves the trace. -/
theorem bigTr_expect (y : α.Big) (b : K.Alg) :
    α.bigTr (α.ι (α.expect y) * α.ι b) = α.bigTr (y * α.ι b) := by
  by_cases hK : Nonempty {v // K.start v}
  · rw [← map_mul, bigTr_ι, ← expect_mul_ι, tr_expect]
  · obtain ⟨n, a, rfl⟩ := K.exists_ofLevel b
    have hn : IsEmpty (K.Path n) := ⟨fun p => hK ⟨⟨p.1 0, p.2.1⟩⟩⟩
    have ha : a = 0 := Subtype.ext (Matrix.ext fun p => isEmptyElim p)
    rw [ha, map_zero, map_zero, mul_zero, mul_zero]

end Connection

end Subfactor
