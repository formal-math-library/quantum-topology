/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Expect

/-!
# The basis of the large algebra of a connection over the string algebra

For a biunitary connection `α` from `K` to `L`, the vertical strings of the large algebra
`α.Big`, one for every pair `p = (e₁, e₂)` of vertical edges with the same lower end (a vertical
edge of the product of `α` with its conjugate), scaled by `√(μ (s e₂) / μ (t e₂))`, form a basis
`α.basis p` of the large algebra over the string algebra of `K`, in the sense of Pimsner and Popa,
for the expectation `α.expect`, with dual family `dim α • α.basis p`:

* `Subfactor.Connection.sum_basis_mul`: `∑ p, q p * ι (E (star (dim • q p) * y)) = y`;
* `Subfactor.Connection.expect_star_basis_mul_basis`: the Gram matrix of the basis is the image
  of `1` under the sector of the product of `α` with its conjugate;
* `Subfactor.Connection.ι_mul_basis`: the left action of the string algebra of `K` on the basis
  is that sector.

All three follow from the zig-zag identity of the cup of the conjugate connection
(`Subfactor.Connection.sum_smul_vertexProj_mul_dual_sector_sector`).

## Main definitions

* `Subfactor.Connection.basis`: the basis of the large algebra over the string algebra of `K`.
-/

open Matrix
open scoped ComplexConjugate

namespace Subfactor

namespace Connection

variable {K L : StringGraph} (α : Connection K L)

/-- The basis of the large algebra over the small one: the vertical strings, scaled. -/
noncomputable def basis (p : (α.comp α.dual).E) : α.Big :=
  Big.mk (Matrix.of fun e e' => if e = p.1.1 ∧ e' = p.1.2 then
    (Real.sqrt (K.μ (α.s p.1.2) / L.μ (α.t p.1.2)) : ℂ) • L.vertexProj (α.t e) else 0) (by
    ext e e'
    rw [sector_one, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
    by_cases h : e = p.1.1 ∧ e' = p.1.2
    · have ht : α.t e = α.t e' := by
        rw [h.1, h.2]
        exact p.2
      rw [if_pos h, mul_smul_comm, smul_mul_assoc, L.vertexProj_mul_vertexProj, if_pos rfl,
        L.vertexProj_mul_vertexProj, if_pos ht]
    · rw [if_neg h, mul_zero, zero_mul])

/-- The entries of the matrix underlying a basis element of `α.Big`: a multiple of a vertex
projection at one position, and zero elsewhere. -/
theorem basis_val_apply (p : (α.comp α.dual).E) (e e' : α.E) :
    (α.basis p).1 e e' = if e = p.1.1 ∧ e' = p.1.2 then
      (Real.sqrt (K.μ (α.s p.1.2) / L.μ (α.t p.1.2)) : ℂ) • L.vertexProj (α.t e) else 0 :=
  rfl

/-- The two scalings of a vertical edge are inverse to each other. -/
private theorem sqrt_mul_sqrt (e : α.E) :
    (Real.sqrt (L.μ (α.t e) / K.μ (α.s e)) : ℂ) * (Real.sqrt (K.μ (α.s e) / L.μ (α.t e)) : ℂ) =
      1 := by
  have hK := K.μ_pos (α.s e)
  have hL := L.μ_pos (α.t e)
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity), div_mul_div_comm,
    mul_comm (K.μ (α.s e)), div_self (by positivity), Real.sqrt_one, Complex.ofReal_one]

/-- The entries of the product of a basis element with an element of the large algebra. -/
theorem basis_mul_val_apply (p : (α.comp α.dual).E) (y : α.Big) (e e' : α.E) :
    (α.basis p * y).1 e e' = if e = p.1.1 then
      (Real.sqrt (K.μ (α.s p.1.2) / L.μ (α.t p.1.2)) : ℂ) • y.1 p.1.2 e' else 0 := by
  have ht : α.t p.1.1 = α.t p.1.2 := p.2
  rw [Big.coe_mul, Matrix.mul_apply, Finset.sum_eq_single p.1.2]
  · rw [basis_val_apply]
    by_cases he : e = p.1.1
    · rw [if_pos ⟨he, rfl⟩, if_pos he, smul_mul_assoc, he, ht, Big.vertexProj_mul_val]
    · rw [if_neg fun h => he h.1, if_neg he, zero_mul]
  · intro g _ hg
    rw [basis_val_apply, if_neg fun h => hg h.2, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The entries of the product of the adjoint of a dual basis element with an element of the
large algebra. -/
theorem star_smul_basis_mul_val_apply (p : (α.comp α.dual).E) (y : α.Big) (e e' : α.E) :
    (star ((α.dim : ℂ) • α.basis p) * y).1 e e' = if e = p.1.2 then
      ((α.dim : ℂ) * (Real.sqrt (K.μ (α.s p.1.2) / L.μ (α.t p.1.2)) : ℂ)) • y.1 p.1.1 e'
      else 0 := by
  rw [Big.coe_mul, Big.coe_star, Big.coe_smul, Matrix.mul_apply, Finset.sum_eq_single p.1.1]
  · rw [Matrix.star_apply, Matrix.smul_apply, basis_val_apply]
    by_cases he : e = p.1.2
    · rw [if_pos ⟨rfl, he⟩, if_pos he, star_smul, star_smul, L.star_vertexProj,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, smul_mul_assoc,
        smul_mul_assoc, Big.vertexProj_mul_val, smul_smul]
    · rw [if_neg fun h => he h.2, if_neg he, smul_zero, star_zero, zero_mul]
  · intro g _ hg
    rw [Matrix.star_apply, Matrix.smul_apply, basis_val_apply, if_neg fun h => hg h.1, smul_zero,
      star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The coordinates of an element of the large algebra in the basis. -/
theorem expect_star_smul_basis_mul (p : (α.comp α.dual).E) (y : α.Big) :
    α.expect (star ((α.dim : ℂ) • α.basis p) * y) =
      ∑ f, (Real.sqrt (L.μ (α.t f) / K.μ (α.s f)) : ℂ) • α.dual.sector (y.1 p.1.1 f) p.1.2 f := by
  have hd : (α.dim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr α.dim_pos.ne'
  unfold expect
  rw [Finset.sum_eq_single p.1.2, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [star_smul_basis_mul_val_apply, if_pos rfl, map_smul, Matrix.smul_apply, smul_smul,
      smul_smul]
    congr 1
    have h := α.sqrt_mul_sqrt p.1.2
    field_simp
    linear_combination (Real.sqrt (L.μ (α.t f) / K.μ (α.s f)) : ℂ) * h
  · intro g _ hg
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [star_smul_basis_mul_val_apply, if_neg hg, map_zero, Matrix.zero_apply, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The Gram matrix of the basis.** -/
theorem expect_star_basis_mul_basis (p q : (α.comp α.dual).E) :
    α.expect (star ((α.dim : ℂ) • α.basis p) * α.basis q) =
      if p = q then K.vertexProj (α.s p.1.2) else 0 := by
  rw [expect_star_smul_basis_mul, Finset.sum_eq_single q.1.2]
  · rw [basis_val_apply]
    by_cases h1 : p.1.1 = q.1.1
    · rw [if_pos ⟨h1, rfl⟩, map_smul, Matrix.smul_apply, smul_smul, sqrt_mul_sqrt, one_smul,
        sector_vertexProj, Matrix.diagonal_apply]
      by_cases h2 : p.1.2 = q.1.2
      · have ht : α.t p.1.2 = α.t p.1.1 := p.2.symm
        rw [if_pos h2, if_pos (Subtype.ext (Prod.ext h1 h2))]
        exact if_pos ht
      · rw [if_neg h2, if_neg fun h => h2 (by rw [h])]
    · rw [if_neg fun h => h1 h.1, map_zero, Matrix.zero_apply, smul_zero,
        if_neg fun h => h1 (by rw [h])]
  · intro f _ hf
    rw [basis_val_apply, if_neg fun h => hf h.2, map_zero, Matrix.zero_apply, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The zig-zag identity of the cup of the conjugate connection, read in the large algebra. -/
theorem sum_basis_mul_ι_dual_sector_val_apply (Z : α.E → L.Alg) (r e e' : α.E) :
    (∑ p : (α.comp α.dual).E, α.basis p * α.ι (α.dual.sector (Z p.1.1) p.1.2 r)).1 e e' =
      if r = e' then (Real.sqrt (K.μ (α.s r) / L.μ (α.t r)) : ℂ) •
        (L.vertexProj (α.t e) * Z e * L.vertexProj (α.t r)) else 0 := by
  rw [Big.coe_sum, Matrix.sum_apply]
  refine ((Finset.sum_congr rfl fun p _ => by rw [basis_mul_val_apply, coe_ι]).trans
    (sum_composable α α.dual fun (f₁ : α.E) (f₂ : α.dual.E) => if e = f₁ then
      (Real.sqrt (K.μ (α.s f₂) / L.μ (α.t f₂)) : ℂ) •
        α.sector (α.dual.sector (Z f₁) f₂ r) f₂ e' else 0)).trans ?_
  rw [Finset.sum_eq_single e]
  · rw [← α.dual.sum_smul_vertexProj_mul_dual_sector_sector (Z e) (α.t e) r e']
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases ht : α.t e = α.t f
    · have ht' : α.dual.s f = α.t e := ht.symm
      rw [if_pos ht, if_pos rfl, if_pos ht']
      congr 1
      rw [ht]
      exact (vertexProj_mul_sector α _ f e').symm
    · have ht' : ¬ α.dual.s f = α.t e := fun h => ht h.symm
      rw [if_neg ht, if_neg ht']
  · intro g _ hg
    exact Finset.sum_eq_zero fun f _ => by rw [if_neg (Ne.symm hg), ite_self]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The left action on the basis.**  The string algebra of `K` acts on the basis by the sector
of the product of `α` with its conjugate. -/
theorem ι_mul_basis (b : K.Alg) (q : (α.comp α.dual).E) :
    α.ι b * α.basis q = ∑ p, α.basis p * α.ι ((α.comp α.dual).sector b p q) := by
  have ht : α.t q.1.2 = α.t q.1.1 := q.2.symm
  refine Big.ext (Matrix.ext fun e e' => ?_)
  rw [Finset.sum_congr rfl fun p _ => by rw [sector_comp α α.dual b p q],
    α.sum_basis_mul_ι_dual_sector_val_apply (fun f => α.sector b f q.1.1) q.1.2 e e',
    Big.coe_mul, coe_ι, Matrix.mul_apply, Finset.sum_eq_single q.1.1]
  · rw [basis_val_apply]
    by_cases he : q.1.2 = e'
    · rw [if_pos ⟨rfl, he.symm⟩, if_pos he, mul_smul_comm, sector_mul_vertexProj, ht,
        vertexProj_mul_sector_mul]
    · rw [if_neg fun h => he h.2.symm, if_neg he, mul_zero]
  · intro g _ hg
    rw [basis_val_apply, if_neg fun h => hg h.1, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The expansion in the basis.**  Every element of the large algebra is the combination of the
basis with its coordinates. -/
theorem sum_basis_mul (y : α.Big) :
    ∑ p, α.basis p * α.ι (α.expect (star ((α.dim : ℂ) • α.basis p) * y)) = y := by
  have h1 : ∑ p, α.basis p * α.ι (α.expect (star ((α.dim : ℂ) • α.basis p) * y)) =
      ∑ f, (Real.sqrt (L.μ (α.t f) / K.μ (α.s f)) : ℂ) •
        ∑ p : (α.comp α.dual).E, α.basis p * α.ι (α.dual.sector (y.1 p.1.1 f) p.1.2 f) := by
    rw [Finset.sum_congr rfl fun f _ => Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [expect_star_smul_basis_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_smul, mul_smul_comm]
  refine Big.ext (Matrix.ext fun e e' => ?_)
  rw [h1, Big.coe_sum, Matrix.sum_apply, Finset.sum_eq_single e']
  · rw [Big.coe_smul, Matrix.smul_apply,
      α.sum_basis_mul_ι_dual_sector_val_apply (fun g => y.1 g e') e' e e', if_pos rfl, smul_smul,
      sqrt_mul_sqrt, one_smul, Big.vertexProj_mul_val, Big.val_mul_vertexProj]
  · intro f _ hf
    rw [Big.coe_smul, Matrix.smul_apply,
      α.sum_basis_mul_ι_dual_sector_val_apply (fun g => y.1 g f) f e e', if_neg hf, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Connection

end Subfactor
