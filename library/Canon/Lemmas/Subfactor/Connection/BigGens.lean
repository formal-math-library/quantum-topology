/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.Connection.Big
import Canon.Lemmas.Subfactor.StringAlgebra.Vertex

/-!
# Generators of the large algebra of a connection

The large algebra `α.Big` of a connection `α : K → L` consists of the matrices, indexed by the
vertical edges, over the string algebra of `L`, cut down by the idempotent `α.sector 1`: the
entry `(e, e')` of such a matrix lies between the projections of the lower ends of `e` and `e'`.
It is generated, as an algebra, by the matrices with a single entry, a matrix unit of the string
algebra of `L` between two paths that start at the lower ends of the two vertical edges. These
generators are partial isometries.

## Main definitions

* `Subfactor.Connection.bigGens α`: the generators of the large algebra.

## Main results

* `Subfactor.Connection.adjoin_bigGens`: they generate the large algebra.
* `Subfactor.Connection.bigGens_idem`: they are partial isometries.
-/

open Matrix
open scoped ComplexConjugate

namespace Subfactor

namespace StringGraph

variable (K : StringGraph)

/-- Cutting a matrix unit by the projection of the paths from the start of its first path does
not change it. -/
theorem vertexProj_mul_ofLevel_levelUnit {n : ℕ} (p q : K.Path n) (h : p.last = q.last) {v : K.V}
    (hv : p.1 0 = v) :
    K.vertexProj v * K.ofLevel n (levelUnit p q h) = K.ofLevel n (levelUnit p q h) := by
  rw [← K.ofLevel_startProj n, ← map_mul]
  congr 1
  refine Subtype.ext (Matrix.ext fun p' q' => ?_)
  rw [startProj_mul_apply]
  by_cases hp : p'.1 0 = v
  · rw [if_pos hp]
  · rw [if_neg hp]
    change (0 : ℂ) = Matrix.single p q (1 : ℂ) p' q'
    rw [Matrix.single_apply, if_neg fun hh => hp (by rw [← hh.1, hv])]

/-- Cutting a matrix unit by the projection of the paths from the start of its second path does
not change it. -/
theorem ofLevel_levelUnit_mul_vertexProj {n : ℕ} (p q : K.Path n) (h : p.last = q.last) {w : K.V}
    (hw : q.1 0 = w) :
    K.ofLevel n (levelUnit p q h) * K.vertexProj w = K.ofLevel n (levelUnit p q h) := by
  rw [← K.ofLevel_startProj n, ← map_mul]
  congr 1
  refine Subtype.ext (Matrix.ext fun p' q' => ?_)
  rw [mul_startProj_apply]
  by_cases hq : q'.1 0 = w
  · rw [if_pos hq]
  · rw [if_neg hq]
    change (0 : ℂ) = Matrix.single p q (1 : ℂ) p' q'
    rw [Matrix.single_apply, if_neg fun hh => hq (by rw [← hh.2, hw])]

/-- An element of the string algebra cut down by two vertex projections is a combination of the
matrix units between the paths from the two vertices. -/
theorem exists_vertexProj_mul_mul_vertexProj_eq_sum (v w : K.V) (u : K.Alg) :
    ∃ (n : ℕ) (c : K.Path n → K.Path n → ℂ), K.vertexProj v * u * K.vertexProj w =
      ∑ p, ∑ q, if h : p.last = q.last ∧ p.1 0 = v ∧ q.1 0 = w then
        c p q • K.ofLevel n (levelUnit p q h.1) else 0 := by
  obtain ⟨n, x, rfl⟩ := K.exists_ofLevel u
  refine ⟨n, x.1, ?_⟩
  rw [← K.ofLevel_startProj n, ← K.ofLevel_startProj n, ← map_mul, ← map_mul]
  have hx : K.startProj n v * x * K.startProj n w =
      ∑ p, ∑ q, if h : p.last = q.last ∧ p.1 0 = v ∧ q.1 0 = w then
        x.1 p q • levelUnit p q h.1 else 0 := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    conv_lhs => rw [Matrix.matrix_eq_sum_single (K.startProj n v * x * K.startProj n w).1]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_startProj_apply, startProj_mul_apply]
    by_cases h : p.last = q.last ∧ p.1 0 = v ∧ q.1 0 = w
    · rw [dif_pos h, if_pos h.2.2, if_pos h.2.1]
      change Matrix.single p q (x.1 p q) = x.1 p q • Matrix.single p q (1 : ℂ)
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    · rw [dif_neg h]
      change _ = (0 : Matrix (K.Path n) (K.Path n) ℂ)
      by_cases hq : q.1 0 = w
      · by_cases hp : p.1 0 = v
        · rw [if_pos hq, if_pos hp, mem_Level.mp x.2 p q fun hl => h ⟨hl, hp, hq⟩,
            Matrix.single_zero]
        · rw [if_pos hq, if_neg hp, Matrix.single_zero]
      · rw [if_neg hq, Matrix.single_zero]
  rw [hx, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : p.last = q.last ∧ p.1 0 = v ∧ q.1 0 = w
  · rw [dif_pos h, dif_pos h, map_smul]
  · rw [dif_neg h, dif_neg h, map_zero]

end StringGraph

namespace Connection

variable {K L : StringGraph} (α : Connection K L)

/-- The generators of the large algebra: a matrix unit of the string algebra of `L`, between two
paths that start at the lower ends of two vertical edges, in the entry of these two edges. -/
def bigGens : Set α.Big :=
  {y | ∃ (e e' : α.E) (n : ℕ) (p q : L.Path n) (h : p.last = q.last), p.1 0 = α.t e ∧
    q.1 0 = α.t e' ∧ y.1 = Matrix.single e e' (L.ofLevel n (StringGraph.levelUnit p q h))}

/-- The generators are partial isometries. -/
theorem bigGens_idem {x : α.Big} (hx : x ∈ α.bigGens) :
    star x * x * (star x * x) = star x * x := by
  obtain ⟨e, e', n, p, q, h, -, -, hx⟩ := hx
  refine Big.ext ?_
  rw [Big.coe_mul, Big.coe_mul, Big.coe_star, hx, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_single, Matrix.single_mul_single_same, Matrix.single_mul_single_same,
    L.units_idem ⟨n, p, q, h, rfl⟩]

/-- The matrix of an element of the large algebra, as a linear map. -/
noncomputable def Big.valLinear : α.Big →ₗ[ℂ] Matrix α.E α.E L.Alg where
  toFun y := y.1
  map_add' := Big.coe_add
  map_smul' := Big.coe_smul

/-- A matrix with one entry, cut down by the projections of the two vertical edges, is the matrix
of an element of the subalgebra generated by the generators. -/
theorem single_mem_map_adjoin_bigGens (e e' : α.E) (u : L.Alg) :
    Matrix.single e e' (L.vertexProj (α.t e) * u * L.vertexProj (α.t e')) ∈
      (Subalgebra.toSubmodule (Algebra.adjoin ℂ α.bigGens)).map (Big.valLinear α) := by
  obtain ⟨n, c, hc⟩ := L.exists_vertexProj_mul_mul_vertexProj_eq_sum (α.t e) (α.t e') u
  rw [hc, ← Matrix.singleLinearMap_apply ℂ e e', map_sum]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun q _ => ?_
  by_cases h : p.last = q.last ∧ p.1 0 = α.t e ∧ q.1 0 = α.t e'
  · rw [dif_pos h, map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hcut : α.sector 1 * Matrix.single e e' (L.ofLevel n (StringGraph.levelUnit p q h.1)) *
        α.sector 1 = Matrix.single e e' (L.ofLevel n (StringGraph.levelUnit p q h.1)) := by
      rw [sector_one]
      refine Matrix.ext fun f f' => ?_
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply]
      by_cases hf : e = f ∧ e' = f'
      · obtain ⟨rfl, rfl⟩ := hf
        rw [if_pos ⟨rfl, rfl⟩, L.vertexProj_mul_ofLevel_levelUnit p q h.1 h.2.1,
          L.ofLevel_levelUnit_mul_vertexProj p q h.1 h.2.2]
      · rw [if_neg hf, mul_zero, zero_mul]
    exact ⟨Big.mk _ hcut, Algebra.subset_adjoin ⟨e, e', n, p, q, h.1, h.2.1, h.2.2,
      Big.mk_val _ hcut⟩, Big.mk_val _ hcut⟩
  · rw [dif_neg h, map_zero]
    exact Submodule.zero_mem _

/-- The generators generate the large algebra. -/
theorem adjoin_bigGens : Algebra.adjoin ℂ α.bigGens = ⊤ := by
  refine eq_top_iff.mpr fun y _ => ?_
  have hy : y.1 ∈
      (Subalgebra.toSubmodule (Algebra.adjoin ℂ α.bigGens)).map (Big.valLinear α) := by
    rw [Matrix.matrix_eq_sum_single y.1]
    refine Submodule.sum_mem _ fun e _ => Submodule.sum_mem _ fun e' _ => ?_
    have hcut : y.1 e e' = L.vertexProj (α.t e) * y.1 e e' * L.vertexProj (α.t e') := by
      have h1 : (Matrix.diagonal (fun e => L.vertexProj (α.t e)) * y.1) e e' = y.1 e e' := by
        rw [← α.sector_one]
        exact congrFun (congrFun (Big.sector_one_mul y) e) e'
      have h2 : (y.1 * Matrix.diagonal fun e => L.vertexProj (α.t e)) e e' = y.1 e e' := by
        rw [← α.sector_one]
        exact congrFun (congrFun (Big.mul_sector_one y) e) e'
      rw [Matrix.diagonal_mul] at h1
      rw [Matrix.mul_diagonal] at h2
      rw [h1, h2]
    rw [hcut]
    exact α.single_mem_map_adjoin_bigGens e e' _
  obtain ⟨s, hs, hsy⟩ := hy
  rw [← Big.ext hsy]
  exact hs

end Connection

end Subfactor
