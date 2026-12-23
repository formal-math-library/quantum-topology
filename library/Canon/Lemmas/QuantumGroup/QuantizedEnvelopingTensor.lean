/-
Relations in a tensor square between elements of the form `x ⊗ g + g' ⊗ x`.
-/
import Canon.Lemmas.QuantumGroup.SerreTwisted
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.Presentation
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Relations satisfied by a symmetric coproduct on generators

Let `U` be an algebra over a commutative ring `k`.  The comultiplication of a quantized
enveloping algebra in the symmetric form sends a Cartan element `a` to `a ⊗ 1 + 1 ⊗ a` and a root
vector `x` to `x ⊗ g + g' ⊗ x`, where `g` and `g'` are mutually inverse group-like elements.
This file proves, in the tensor square of `U` over `k`, the relations between such elements
that follow from commutation relations in `U`; no completeness is involved.

## Main statements

* `QuantumGroup.quantizedEnveloping.sum_range_serre_eq`: the quantum Serre element with the
  powers of `x` in the other order is `(-1)^n` times `QuantumGroup.qSerre`.
* `QuantumGroup.quantizedEnveloping.tensor_cartan_mul_comm`: the images of two commuting
  elements commute.
* `QuantumGroup.quantizedEnveloping.tensor_cartan_mul_sub`: if `a x - x a = c x` and `a`
  commutes with `g` and `g'`, then the commutator of `a ⊗ 1 + 1 ⊗ a` with `x ⊗ g + g' ⊗ x`
  is `c` times the latter.
* `QuantumGroup.quantizedEnveloping.tensor_mul_sub`: the commutator of `x ⊗ g + g' ⊗ x` and
  `y ⊗ l + l' ⊗ y` is `[x, y] ⊗ g l + g' l' ⊗ [x, y]` when the cross terms cancel.
* `QuantumGroup.quantizedEnveloping.qSerre_tensor_eq_zero`: the quantum Serre relation passes
  from `(x, z)` to `(x ⊗ g + g' ⊗ x, z ⊗ l + l' ⊗ z)`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace quantizedEnveloping

variable {k : Type*} [CommRing k] {U : Type*} [Ring U] [Algebra k U]

/-- The quantum Serre element with the powers of `x` in the other order:
`∑ₖ (-1)^k [n choose k]_v x^k y x^(n-k) = (-1)^n ∑ₗ (-1)^l [n choose l]_v x^(n-l) y x^l`. -/
theorem sum_range_serre_eq (v : kˣ) (n : ℕ) (x y : U) :
    ∑ j ∈ Finset.range (n + 1), ((-1 : k) ^ j * qBinomial v n j) • (x ^ j * y * x ^ (n - j)) =
      (-1 : k) ^ n • qSerre k v n x y := by
  rw [qSerre, Finset.smul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel, smul_smul, qBinomial_symm v hj', Nat.sub_sub_self hj']
  congr 1
  have h1 : (-1 : k) ^ n = (-1) ^ (n - j) * (-1) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj']
  have h2 : (-1 : k) ^ j * (-1) ^ j = 1 := by
    rw [← mul_pow]
    simp
  rw [h1]
  linear_combination (-((-1 : k) ^ (n - j) * qBinomial v n j)) * h2

/-- The quantum Serre element with the powers of `x` in the other order vanishes exactly when
the quantum Serre element does. -/
theorem sum_range_serre_eq_zero_iff (v : kˣ) (n : ℕ) (x y : U) :
    ∑ j ∈ Finset.range (n + 1), ((-1 : k) ^ j * qBinomial v n j) • (x ^ j * y * x ^ (n - j)) = 0 ↔
      qSerre k v n x y = 0 := by
  rw [sum_range_serre_eq]
  constructor
  · intro h
    have := congrArg (fun t => (-1 : k) ^ n • t) h
    simpa [smul_smul, ← mul_pow] using this
  · intro h
    rw [h, smul_zero]

/-- The elements `a ⊗ 1 + 1 ⊗ a` and `b ⊗ 1 + 1 ⊗ b` commute when `a` and `b` do. -/
theorem tensor_cartan_mul_comm {a b : U} (hab : a * b = b * a) :
    (a ⊗ₜ[k] (1 : U) + 1 ⊗ₜ[k] a) * (b ⊗ₜ[k] (1 : U) + 1 ⊗ₜ[k] b) =
      (b ⊗ₜ[k] (1 : U) + 1 ⊗ₜ[k] b) * (a ⊗ₜ[k] (1 : U) + 1 ⊗ₜ[k] a) := by
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hab]
  abel

/-- If `a x - x a = c x` and `a` commutes with `g` and `g'`, then the commutator of
`a ⊗ 1 + 1 ⊗ a` with `x ⊗ g + g' ⊗ x` is `c (x ⊗ g + g' ⊗ x)`. -/
theorem tensor_cartan_mul_sub {a x g g' : U} {c : k} (hax : a * x - x * a = c • x)
    (hag : a * g = g * a) (hag' : a * g' = g' * a) :
    (a ⊗ₜ[k] (1 : U) + 1 ⊗ₜ[k] a) * (x ⊗ₜ[k] g + g' ⊗ₜ[k] x) -
        (x ⊗ₜ[k] g + g' ⊗ₜ[k] x) * (a ⊗ₜ[k] (1 : U) + 1 ⊗ₜ[k] a) =
      c • (x ⊗ₜ[k] g + g' ⊗ₜ[k] x) := by
  have h1 : a * x = x * a + c • x := by
    rw [← hax]
    abel
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, h1, hag,
    hag', TensorProduct.add_tmul, TensorProduct.tmul_add, smul_add, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]
  abel

/-- The commutator of `x ⊗ g + g' ⊗ x` and `y ⊗ l + l' ⊗ y` is
`[x, y] ⊗ g l + g' l' ⊗ [x, y]`, when `g`, `l` commute, `g'`, `l'` commute, and the cross
terms cancel: `x l' = w l' x`, `w g y = y g`, `g' y = w' y g'` and `w' x l = l x` for scalars
`w`, `w'`. -/
theorem tensor_mul_sub {x y g g' l l' : U} {w w' : k} (hgl : g * l = l * g)
    (hgl' : g' * l' = l' * g') (h1 : x * l' = w • (l' * x)) (h2 : w • (g * y) = y * g)
    (h3 : g' * y = w' • (y * g')) (h4 : w' • (x * l) = l * x) :
    (x ⊗ₜ[k] g + g' ⊗ₜ[k] x) * (y ⊗ₜ[k] l + l' ⊗ₜ[k] y) -
        (y ⊗ₜ[k] l + l' ⊗ₜ[k] y) * (x ⊗ₜ[k] g + g' ⊗ₜ[k] x) =
      (x * y - y * x) ⊗ₜ[k] (g * l) + (g' * l') ⊗ₜ[k] (x * y - y * x) := by
  have e1 : (x * l') ⊗ₜ[k] (g * y) = (l' * x) ⊗ₜ[k] (y * g) := by
    rw [h1, TensorProduct.smul_tmul, h2]
  have e2 : (g' * y) ⊗ₜ[k] (x * l) = (y * g') ⊗ₜ[k] (l * x) := by
    rw [h3, TensorProduct.smul_tmul, h4]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, e1, e2,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub, ← hgl, ← hgl']
  abel

/-- **The quantum Serre relation for a symmetric coproduct.**  Let `x`, `z` satisfy the quantum
Serre relation with exponent `m + 1` at `v`, and let `g`, `g'`, `l`, `l'` be elements with
`g x = v x g`, `x g' = v g' x`, `g z = w z g`, `x l' = w l' x`, `w g' z = z g'` and
`w x l = l x`, where `w² = v^{-m}`, such that `g`, `l` commute and `g'`, `l'` commute.  Then
`x ⊗ g + g' ⊗ x` and `z ⊗ l + l' ⊗ z` satisfy the same relation. -/
theorem qSerre_tensor_eq_zero (v : kˣ) (m : ℕ) {w : k}
    (hw : w * w = ((v ^ (-(m : ℤ)) : kˣ) : k)) {x z g g' l l' : U}
    (ha : g * x = (v : k) • (x * g)) (hb : x * g' = (v : k) • (g' * x))
    (hc : g * z = w • (z * g)) (hd : x * l' = w • (l' * x))
    (he : w • (g' * z) = z * g') (hf : w • (x * l) = l * x)
    (hgl : g * l = l * g) (hgl' : g' * l' = l' * g')
    (h0 : qSerre k v (m + 1) x z = 0) :
    qSerre k v (m + 1) (x ⊗ₜ[k] g + g' ⊗ₜ[k] x) (z ⊗ₜ[k] l + l' ⊗ₜ[k] z) = 0 := by
  have hxy : (x ⊗ₜ[k] g) * (g' ⊗ₜ[k] x) =
      ((v ^ (2 : ℤ) : kˣ) : k) • ((g' ⊗ₜ[k] x) * (x ⊗ₜ[k] g)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hb, ha,
      TensorProduct.smul_tmul_smul, zpow_two, Units.val_mul]
  have hxw : (x ⊗ₜ[k] g) * (l' ⊗ₜ[k] z) =
      ((v ^ (-(m : ℤ)) : kˣ) : k) • ((l' ⊗ₜ[k] z) * (x ⊗ₜ[k] g)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hd, hc,
      TensorProduct.smul_tmul_smul, hw]
  have hyz : (g' ⊗ₜ[k] x) * (z ⊗ₜ[k] l) =
      ((v ^ (m : ℤ) : kˣ) : k) • ((z ⊗ₜ[k] l) * (g' ⊗ₜ[k] x)) := by
    have e : (z ⊗ₜ[k] l) * (g' ⊗ₜ[k] x) =
        ((v ^ (-(m : ℤ)) : kˣ) : k) • ((g' ⊗ₜ[k] x) * (z ⊗ₜ[k] l)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← he, ← hf,
        TensorProduct.smul_tmul_smul, hw]
    rw [e, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
      one_smul]
  rw [qSerre_add_add v m hxy hxw hyz]
  have h1 : qSerre k v (m + 1) (x ⊗ₜ[k] g) (z ⊗ₜ[k] l) = 0 := by
    have e1 : ∀ (y s : U), y ⊗ₜ[k] s =
        (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) y * ((1 : U) ⊗ₜ[k] s) :=
      fun y s => by simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [e1 x g, e1 z l]
    refine qSerre_mul_right_eq_zero (a := 1) (b := 1) _ _ ?_ ?_ ?_ ?_ ?_
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul, hgl]
    · rw [← map_qSerre, h0, map_zero]
  have h2 : qSerre k v (m + 1) (g' ⊗ₜ[k] x) (l' ⊗ₜ[k] z) = 0 := by
    have e1 : ∀ (s y : U), s ⊗ₜ[k] y =
        (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U) y * (s ⊗ₜ[k] (1 : U)) :=
      fun s y => by simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [e1 g' x, e1 l' z]
    refine qSerre_mul_right_eq_zero (a := 1) (b := 1) _ _ ?_ ?_ ?_ ?_ ?_
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul, hgl']
    · rw [← map_qSerre, h0, map_zero]
  rw [h1, h2, add_zero]

end quantizedEnveloping

end QuantumGroup
