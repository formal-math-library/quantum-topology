/-
The products of the two matrices of an arrow in both orders.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Equations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Module

/-!
# The matrices `∂ x` and `x ∂` of an arrow

The generators `x` and `∂` of an arrow form an `N × M` matrix `X` and an `M × N` matrix `D`.  The
matrix product `X D` at the source has the factors in the order `x`, `∂`, and `D X` at the target in
the order `∂`, `x`.  The products with the other order of the factors are contractions of the two
sides of the relation `D₂ R⁻¹ X₁ = X₁ R D₂ + Ω`, with powers of `q` as weights.  With `c = q - q⁻¹`,

* `QuantumGroup.QuiverFrobenius.one_add_smul_sourceProduct`: `1 + c ∂ x = q^(2 M) (1 + c X D)`;
* `QuantumGroup.QuiverFrobenius.one_add_smul_targetProduct`: `1 + c x ∂ = q^(-2 N) (1 + c D X)`.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B] {N M : ℕ}

/-- The matrix `∂ x` at the source of an arrow: the contraction of `D₂ R⁻¹ X₁` at its target. -/
def sourceProduct (q : kˣ) (X : Matrix (Fin N) (Fin M) B) (D : Matrix (Fin M) (Fin N) B) :
    Matrix (Fin N) (Fin N) B :=
  let P : Matrix (Fin N × Fin M) (Fin M × Fin N) B :=
    ((1 : Matrix (Fin N) (Fin N) B) ⊗ₖ D) * rMat q⁻¹ N * (X ⊗ₖ (1 : Matrix (Fin N) (Fin N) B))
  Matrix.of fun a a' => ∑ b : Fin M, ((q ^ (2 * M - 2 * b - 1 : ℤ) : kˣ) : k) • P (a, b) (b, a')

/-- The matrix `x ∂` at the target of an arrow: the contraction of `X₁ R D₂` at its source. -/
def targetProduct (q : kˣ) (X : Matrix (Fin N) (Fin M) B) (D : Matrix (Fin M) (Fin N) B) :
    Matrix (Fin M) (Fin M) B :=
  let P : Matrix (Fin N × Fin M) (Fin M × Fin N) B :=
    (X ⊗ₖ (1 : Matrix (Fin M) (Fin M) B)) * rMat q M * ((1 : Matrix (Fin M) (Fin M) B) ⊗ₖ D)
  Matrix.of fun b b' => ∑ a : Fin N, ((q ^ (0 - 2 * a - 1 : ℤ) : kˣ) : k) • P (a, b) (b', a)

/-- The weights of the contractions telescope. -/
theorem sub_mul_sum_zpow (q : kˣ) (z : ℤ) (m : ℕ) : ((q : k) - ↑q⁻¹) *
    ∑ b ∈ Finset.range m, ((q ^ (z - 2 * b - 1) : kˣ) : k) =
      ((q ^ z : kˣ) : k) - ((q ^ (z - 2 * m) : kˣ) : k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, ← Units.val_mul, ← Units.val_mul,
      ← zpow_one_add, ← zpow_neg_one, ← zpow_add]
    push_cast
    ring_nf

/-- A sum over the numbers below `m` in `Fin M`. -/
theorem sum_ite_lt (f : ℕ → k) (m : Fin M) :
    ∑ b : Fin M, (if b < m then f b else 0) = ∑ b ∈ Finset.range m, f b := by
  simp only [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun b => if b < (m : ℕ) then f b else 0) M, ← Finset.sum_filter]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

variable {q : kˣ} {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B}

/-- The entries of `X₁ R D₂` that are contracted at the target. -/
theorem x_mul_r_mul_d_apply (a a' : Fin N) (b : Fin M) :
    ((X ⊗ₖ (1 : Matrix (Fin M) (Fin M) B)) * rMat q M * ((1 : Matrix (Fin M) (Fin M) B) ⊗ₖ D) :
        Matrix (Fin N × Fin M) (Fin M × Fin N) B) (a, b) (b, a') =
      ∑ m, ((if b = m then (q : k) else 0) + if b < m then (q : k) - ↑q⁻¹ else 0) •
        (X a m * D m a') := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Matrix.map_apply, glRMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero, Prod.mk.injEq,
    map_add, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, one_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', true_and]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single m (fun n _ hn => ?_) (by simp)]
  · by_cases hb : b = m
    · subst hb
      simp [Algebra.smul_def, Algebra.commutes, mul_assoc]
    · simp [hb, Ne.symm hb, Algebra.smul_def, Algebra.commutes, mul_assoc]
  · have h1 : ¬(b = n ∧ m = b) := fun h => hn (h.1.symm.trans h.2.symm)
    have h2 : ¬(b < n ∧ m = n) := fun h => hn h.2.symm
    simp [h1, h2]

/-- The entries of `D₂ R⁻¹ X₁` that are contracted at the source. -/
theorem d_mul_r_mul_x_apply (a : Fin N) (b b' : Fin M) :
    (((1 : Matrix (Fin N) (Fin N) B) ⊗ₖ D) * rMat q⁻¹ N * (X ⊗ₖ (1 : Matrix (Fin N) (Fin N) B)) :
        Matrix (Fin N × Fin M) (Fin M × Fin N) B) (a, b) (b', a) =
      ∑ n, ((if a = n then (↑q⁻¹ : k) else 0) - if n < a then (q : k) - ↑q⁻¹ else 0) •
        (D b n * X n b') := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Matrix.map_apply, glRMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul, Prod.mk.injEq,
    inv_inv, map_add, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', and_true]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_eq_single n (fun m _ hm => ?_) (by simp)]
  · by_cases hb : a = n
    · subst hb
      simp [Algebra.smul_def, Algebra.commutes, mul_assoc]
    · by_cases hn : n < a <;>
        simp [hb, hn, Ne.symm hb, Algebra.smul_def, Algebra.commutes, mul_assoc, sub_mul, mul_sub]
  · have h1 : ¬(n = a ∧ a = m) := fun h => hm (h.1.trans h.2).symm
    have h2 : ¬(n < a ∧ m = n) := fun h => hm h.2
    simp [h1, h2]

/-- **The matrix `1 + c ∂ x` at the source** is `q^(2 M) (1 + c X D)`. -/
theorem one_add_smul_sourceProduct (h : IsEdgePair q X D) :
    1 + ((q : k) - ↑q⁻¹) • sourceProduct q X D =
      ((q ^ (2 * M : ℤ) : kˣ) : k) • (1 + ((q : k) - ↑q⁻¹) • (X * D)) := by
  let w : ℕ → k := fun b => ((q ^ (2 * M - 2 * b - 1 : ℤ) : kˣ) : k)
  have hw : ∀ m : ℕ, ((q : k) - ↑q⁻¹) * ∑ b ∈ Finset.range m, w b =
    ((q ^ (2 * M : ℤ) : kˣ) : k) - ((q ^ (2 * M - 2 * m : ℤ) : kˣ) : k) := sub_mul_sum_zpow q _
  have hM := hw M
  rw [← Fin.sum_univ_eq_sum_range w, sub_self, zpow_zero, Units.val_one] at hM
  ext a a'
  have hs : ∑ b : Fin M, w b •
      ∑ m, ((if b = m then (q : k) else 0) + if b < m then (q : k) - ↑q⁻¹ else 0) •
        (X a m * D m a') = ((q ^ (2 * M : ℤ) : kˣ) : k) • (X * D) a a' := by
    simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [sum_ite_lt (fun b => w b * ((q : k) - ↑q⁻¹)), ← Finset.sum_mul, mul_comm _ ((q : k) - _),
      hw, ← Units.val_mul, ← zpow_add_one]
    ring_nf
  have hP : sourceProduct q X D a a' = ((q ^ (2 * M : ℤ) : kˣ) : k) • (X * D) a a' +
      (∑ b : Fin M, w b) • if a = a' then 1 else 0 := by
    rw [← hs, Finset.sum_smul, ← Finset.sum_add_distrib, sourceProduct, h.dx]
    refine (Finset.sum_congr rfl fun b _ => ?_ : ∑ b : Fin M, w b • (_ : B) = _)
    rw [Matrix.add_apply, x_mul_r_mul_d_apply, smul_add]
    simp [flipMat]
  rw [Matrix.add_apply, Matrix.smul_apply, hP, smul_add, smul_smul, smul_smul, hM]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply]
  match_scalars <;> ring

/-- **The matrix `1 + c x ∂` at the target** is `q^(-2 N) (1 + c D X)`. -/
theorem one_add_smul_targetProduct (h : IsEdgePair q X D) :
    1 + ((q : k) - ↑q⁻¹) • targetProduct q X D =
      ((q ^ (-(2 * N) : ℤ) : kˣ) : k) • (1 + ((q : k) - ↑q⁻¹) • (D * X)) := by
  let w : ℕ → k := fun a => ((q ^ (0 - 2 * a - 1 : ℤ) : kˣ) : k)
  have hw : ∀ m : ℕ, ((q : k) - ↑q⁻¹) * ∑ a ∈ Finset.range m, w a =
      1 - ((q ^ (-(2 * m) : ℤ) : kˣ) : k) := fun m => by
    rw [← Units.val_one, ← zpow_zero q, ← zero_sub]
    exact sub_mul_sum_zpow q 0 m
  have hN := hw N
  rw [← Fin.sum_univ_eq_sum_range w] at hN
  ext b b'
  have hs : ∑ a : Fin N, w a •
      ∑ n, ((if a = n then (↑q⁻¹ : k) else 0) - if n < a then (q : k) - ↑q⁻¹ else 0) •
        (D b n * X n b') = ((q ^ (-(2 * N) : ℤ) : kˣ) : k) • (D * X) b b' := by
    simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    have h2 : ∀ a : Fin N, w a * ((if a = n then (↑q⁻¹ : k) else 0) -
        if n < a then (q : k) - ↑q⁻¹ else 0) = (if a = n then w a * q else 0) +
          ((q : k) - ↑q⁻¹) * (if a < n then w a else 0) - ((q : k) - ↑q⁻¹) * w a := fun a => by
      rcases lt_trichotomy a n with h | rfl | h
      · simp [h, h.ne, h.not_gt]
      · simp only [↓reduceIte, lt_self_iff_false]
        ring
      · simp only [h.ne', ↓reduceIte, h, h.not_gt]
        ring
    rw [Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ _), ← Finset.mul_sum, ← Finset.mul_sum,
      sum_ite_lt w, hw, hN, ← Units.val_mul, ← zpow_add_one]
    ring_nf
  have hP : targetProduct q X D b b' = ((q ^ (-(2 * N) : ℤ) : kˣ) : k) • (D * X) b b' -
      (∑ a : Fin N, w a) • if b = b' then 1 else 0 := by
    rw [← hs, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun a _ => ?_ : ∑ a : Fin N, w a • (_ : B) = _)
    have e := congrFun (congrFun h.dx (a, b)) (b', a)
    rw [d_mul_r_mul_x_apply, Matrix.add_apply] at e
    rw [e, smul_add]
    simp [flipMat]
  rw [Matrix.add_apply, Matrix.smul_apply, hP, smul_sub, smul_smul, smul_smul, hN]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply]
  match_scalars <;> ring

end QuantumGroup.QuiverFrobenius

end
