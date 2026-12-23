/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumGroup.LaurentSubalgebra
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The value of a rational function at a parameter

Let `x` be an element of a field `F` that is transcendental over `ℤ`, and `q` a unit of a field `k`.
A rational function of `x` with integral coefficients has a value at `q` if it is a fraction of
Laurent polynomials of which the denominator does not vanish at `q`.

## Main definitions and results

* `QuantumGroup.valueGraph x q`: the ring of the pairs `(r, r(q))` of a rational function and its
  value.
* `QuantumGroup.eq_zero_of_mem_valueGraph`: the value is determined by the function.
* `QuantumGroup.span_eq_top_of_mem_valueGraph`: vectors of rational functions span a space if their
  values do.
-/

noncomputable section

namespace QuantumGroup

variable {F k : Type*} [Field F] [Field k]

/-- The ring of the pairs `(a(x) / b(x), a(q) / b(q))` for Laurent polynomials `a` and `b` with
integral coefficients, of which `b` vanishes neither at `x` nor at `q`.  If `x` is transcendental
over `ℤ`, it is the graph of the evaluation at `x = q`. -/
def valueGraph (x : Fˣ) (q : kˣ) : Subring (F × k) where
  carrier := {z | ∃ a b : LaurentPolynomial ℤ, laurentAEval x b ≠ 0 ∧ laurentAEval q b ≠ 0 ∧
    z = (laurentAEval x a / laurentAEval x b, laurentAEval q a / laurentAEval q b)}
  zero_mem' := ⟨0, 1, by simp, by simp, by simp [Prod.ext_iff]⟩
  one_mem' := ⟨1, 1, by simp, by simp, by simp [Prod.ext_iff]⟩
  add_mem' := by
    rintro _ _ ⟨a, b, hx, hq, rfl⟩ ⟨a', b', hx', hq', rfl⟩
    refine ⟨a * b' + b * a', b * b', ?_, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hx hx'
    · rw [map_mul]; exact mul_ne_zero hq hq'
    · simp only [map_add, map_mul, Prod.mk_add_mk, div_add_div _ _ hx hx', div_add_div _ _ hq hq']
  mul_mem' := by
    rintro _ _ ⟨a, b, hx, hq, rfl⟩ ⟨a', b', hx', hq', rfl⟩
    refine ⟨a * a', b * b', ?_, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hx hx'
    · rw [map_mul]; exact mul_ne_zero hq hq'
    · simp only [map_mul, Prod.mk_mul_mk, div_mul_div_comm]
  neg_mem' := by
    rintro _ ⟨a, b, hx, hq, rfl⟩
    exact ⟨-a, b, hx, hq, by simp [neg_div]⟩

variable {x : Fˣ} {q : kˣ}

/-- The powers of `x` have the powers of `q` as values. -/
theorem zpow_mem_valueGraph (n : ℤ) : (((x ^ n : Fˣ) : F), ((q ^ n : kˣ) : k)) ∈ valueGraph x q :=
  ⟨LaurentPolynomial.T n, 1, by simp, by simp, by simp⟩

variable (hx : Transcendental ℤ (x : F))
include hx

omit q in
/-- The inverse of a transcendental element is transcendental. -/
theorem transcendental_inv : Transcendental ℤ ((x⁻¹ : Fˣ) : F) := by
  rw [Units.val_inv_eq_inv_val]
  exact fun h => hx (IsAlgebraic.inv_iff.1 h)

/-- A Laurent polynomial that does not vanish at `q` does not vanish at `x`. -/
theorem laurentAEval_ne_zero {a : LaurentPolynomial ℤ} (ha : laurentAEval q a ≠ 0) :
    laurentAEval x a ≠ 0 := fun h =>
  ha (by rw [(map_eq_zero_iff _ (laurentAEval_injective x hx)).1 h, map_zero])

/-- The value of the function `0` is `0`. -/
theorem eq_zero_of_mem_valueGraph {z : F × k} (hz : z ∈ valueGraph x q) (h : z.1 = 0) :
    z.2 = 0 := by
  obtain ⟨a, b, hb, -, rfl⟩ := hz
  by_contra h0
  exact div_ne_zero (laurentAEval_ne_zero hx (div_ne_zero_iff.1 h0).1) hb h

/-- A function is not a root of unity if its value is none. -/
theorem pow_ne_one_of_mem_valueGraph {v : Fˣ} {p : kˣ} (h : ((v : F), (p : k)) ∈ valueGraph x q)
    (hp : ∀ n : ℕ, n ≠ 0 → p ^ n ≠ 1) (n : ℕ) (hn : n ≠ 0) : v ^ n ≠ 1 := fun h1 =>
  hp n hn (Units.ext (sub_eq_zero.1 (eq_zero_of_mem_valueGraph hx
    (sub_mem (pow_mem h n) (one_mem _)) (sub_eq_zero.2 (congrArg Units.val h1)))))

/-- The inverse of a function with a value that is not zero has the inverse value. -/
theorem inv_mem_valueGraph {z : F × k} (hz : z ∈ valueGraph x q) (h : z.2 ≠ 0) :
    (z.1⁻¹, z.2⁻¹) ∈ valueGraph x q := by
  obtain ⟨a, b, hb, hb', rfl⟩ := hz
  have ha : laurentAEval q a ≠ 0 := (div_ne_zero_iff.1 h).1
  exact ⟨b, a, laurentAEval_ne_zero hx ha, ha, by simp⟩

/-- If the values at `q` of a family of vectors span the space of vectors, so does the family. -/
theorem span_eq_top_of_mem_valueGraph {W J : Type*} [Finite W] {u : J → W → F} {v : J → W → k}
    (h : ∀ j w, (u j w, v j w) ∈ valueGraph x q) (hv : Submodule.span k (Set.range v) = ⊤) :
    Submodule.span F (Set.range u) = ⊤ := by
  classical
  cases nonempty_fintype W
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent k (Set.range v)
  rw [hv] at hspan
  let e : W ≃ b := (Pi.basisFun k W).indexEquiv
    (Module.Basis.mk hli (by rw [Subtype.range_coe, hspan]))
  choose f hf using fun w => hb (e w).2
  have hvf : LinearIndependent k fun w => v (f w) := by
    simp_rw [hf]
    exact hli.comp e e.injective
  let M : Matrix W W (valueGraph x q) := fun i j => ⟨(u (f i) j, v (f i) j), h _ _⟩
  have h1 : (M.map ((RingHom.fst F k).comp (valueGraph x q).subtype)).det ≠ 0 := by
    refine fun h0 => ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit
      (A := M.map ((RingHom.snd F k).comp (valueGraph x q).subtype)).1 hvf)).ne_zero ?_
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h0 ⊢
    exact eq_zero_of_mem_valueGraph hx M.det.2 h0
  have huf : LinearIndependent F fun w => u (f w) := Matrix.linearIndependent_rows_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 h1.isUnit)
  rw [← top_le_iff,
    ← huf.span_eq_top_of_card_eq_finrank' (Module.finrank_fintype_fun_eq_card F).symm]
  exact Submodule.span_mono (Set.range_comp_subset_range f u)

end QuantumGroup
