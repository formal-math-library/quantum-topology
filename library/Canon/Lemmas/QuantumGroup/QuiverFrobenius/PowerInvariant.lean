/-
The `ℓ`-th powers of the entries of an arrow are fixed by the block homomorphisms.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeEntries
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Psi
import Mathlib.Algebra.Field.GeomSum
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination

/-!
# Invariance of `ℓ`-th powers

For the matrix `P` of an arrow between different vertices the image of `P i j` by a block
homomorphism is a diagonal matrix plus a matrix of one column or one row, whose square vanishes and
which commutes with the diagonal one up to `q^(±2)`.  At a primitive `ℓ`-th root of unity, `ℓ` odd,
its `ℓ`-th power is the scalar `(P i j)^ℓ`.

* `QuantumGroup.QuiverFrobenius.add_pow_of_mul_eq_smul`: powers of `D + N`.
* `QuantumGroup.QuiverFrobenius.lambdaHom_gen_pow`: the invariance.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

/-- The powers of `D + N` for `N² = 0` and `N D = r D N`. -/
theorem add_pow_of_mul_eq_smul {k R : Type*} [CommRing k] [Ring R] [Algebra k R] {D N : R} (r : k)
    (hN : N * N = 0) (h : N * D = r • (D * N)) (n : ℕ) :
    (D + N) ^ (n + 1) = D ^ (n + 1) + (∑ m ∈ Finset.range (n + 1), r ^ m) • (D ^ n * N) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (D + N), ih, add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc,
      mul_assoc (D ^ n), mul_assoc (D ^ n), hN, mul_zero, smul_zero, add_zero, h, mul_smul_comm,
      ← mul_assoc, ← pow_succ, ← pow_succ, smul_smul, geom_sum_succ (n := n + 1), add_smul,
      one_smul, mul_comm (∑ m ∈ Finset.range (n + 1), r ^ m)]
    abel

variable {k : Type*} [Field k] {q : kˣ} {A : Type*} [Ring A] [Algebra k A]

/-- The entries of the positive block. -/
theorem glBlock_true_apply (p : kˣ) {N : ℕ} (i u a b : Fin N) :
    glBlock p N true i u a b = (if u = i ∧ a = b then (if a = i then (p : k) else 1) else 0) +
      if u = a ∧ b = i ∧ i < a then (p : k) - ↑p⁻¹ else 0 := by
  simp only [glBlock, glRMatrix, Matrix.of_apply, Prod.mk.injEq]
  congr 1 <;> split_ifs <;> grind

/-- The entries of the negative block. -/
theorem glBlock_false_apply (p : kˣ) {N : ℕ} (i u a b : Fin N) :
    glBlock p N false i u a b = (if u = i ∧ a = b then (if a = i then (↑p⁻¹ : k) else 1) else 0) +
      if u = a ∧ b = i ∧ a < i then (↑p⁻¹ : k) - p else 0 := by
  simp only [glBlock, glRMatrix, Matrix.of_apply, Prod.mk.injEq, inv_inv]
  congr 1 <;> split_ifs <;> grind

section OneLine

variable {n : Type*} [Fintype n] [DecidableEq n] {ℓ : ℕ} {r : k}

/-- The `ℓ`-th power of a diagonal matrix plus a nilpotent one `q`-commuting with it. -/
theorem diagonal_add_pow (hr : ∑ m ∈ Finset.range ℓ, r ^ m = 0) (hℓ : 0 < ℓ) {w : n → k}
    (hw : ∀ a, w a ^ ℓ = 1) (x : A) {Z : Matrix n n A} (hZ : Z * Z = 0)
    (h : Z * Matrix.diagonal (fun a => w a • x) =
      r • (Matrix.diagonal (fun a => w a • x) * Z)) :
    (Matrix.diagonal (fun a => w a • x) + Z) ^ ℓ = Matrix.scalarAlgHom n k (x ^ ℓ) := by
  obtain ⟨n', rfl⟩ : ∃ n', ℓ = n' + 1 := ⟨ℓ - 1, by omega⟩
  rw [add_pow_of_mul_eq_smul r hZ h, hr, zero_smul, add_zero, Matrix.diagonal_pow]
  show _ = Matrix.diagonal fun _ => x ^ (n' + 1)
  refine congrArg Matrix.diagonal (funext fun a => ?_)
  rw [Pi.pow_apply, smul_pow, hw, one_smul]

/-- The column case. -/
theorem diagonal_add_col_pow (hr : ∑ m ∈ Finset.range ℓ, r ^ m = 0) (hℓ : 0 < ℓ) {t : k}
    (ht : t ^ ℓ = 1) (i : n) (x : A) {f : n → A} (hf : f i = 0)
    (hc : ∀ a, t • (f a * x) = r • (x * f a)) :
    (Matrix.diagonal (fun a => (if a = i then t else 1) • x) +
        Matrix.of fun a b => if b = i then f a else 0) ^ ℓ = Matrix.scalarAlgHom n k (x ^ ℓ) := by
  refine diagonal_add_pow hr hℓ (fun a => ?_) x ?_ ?_
  · split_ifs <;> simp [ht]
  · ext a b
    simp [Matrix.mul_apply, hf]
  · ext a b
    rw [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.of_apply]
    by_cases hb : b = i
    · rw [if_pos hb, if_pos hb, mul_smul_comm, hc, smul_mul_assoc]
      by_cases ha : a = i
      · simp [ha, hf]
      · rw [if_neg ha, one_smul]
    · simp [hb]

/-- The row case. -/
theorem diagonal_add_row_pow (hr : ∑ m ∈ Finset.range ℓ, r ^ m = 0) (hℓ : 0 < ℓ) {t : k}
    (ht : t ^ ℓ = 1) (j : n) (x : A) {g : n → A} (hg : g j = 0)
    (hc : ∀ b, g b * x = (r * t) • (x * g b)) :
    (Matrix.diagonal (fun a => (if a = j then t else 1) • x) +
        Matrix.of fun a b => if a = j then g b else 0) ^ ℓ = Matrix.scalarAlgHom n k (x ^ ℓ) := by
  refine diagonal_add_pow hr hℓ (fun a => ?_) x ?_ ?_
  · split_ifs <;> simp [ht]
  · ext a b
    simp [Matrix.mul_apply, hg]
  · ext a b
    rw [Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.of_apply]
    by_cases ha : a = j
    · rw [if_pos ha, if_pos ha, smul_mul_assoc, smul_smul, ← hc, mul_smul_comm]
      by_cases hb : b = j
      · simp [hb, hg]
      · rw [if_neg hb, one_smul]
    · simp [ha]

end OneLine

variable {ℓ : ℕ} (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)

include hq hℓ hℓ1

/-- The sums of the powers of `q²` and of `q⁻²` over a period vanish. -/
theorem geom_sum_sq_eq_zero :
    ∑ m ∈ Finset.range ℓ, ((q : k) * q) ^ m = 0 ∧
      ∑ m ∈ Finset.range ℓ, ((↑q⁻¹ : k) * ↑q⁻¹) ^ m = 0 := by
  have hne : (q : k) * q ≠ 1 := fun h => by
    have h2 : ℓ ∣ 2 := hq.dvd_of_pow_eq_one 2 (by rw [sq]; exact h)
    have := Nat.le_of_dvd two_pos h2
    interval_cases ℓ
    exact absurd hℓ (by decide)
  refine ⟨?_, ?_⟩
  · rw [geom_sum_eq hne, mul_pow, hq.pow_eq_one, one_mul, sub_self, zero_div]
  · rw [geom_sum_eq, mul_pow, ← Units.val_pow_eq_pow_val, inv_pow, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, hq.pow_eq_one, inv_one, one_mul, sub_self, zero_div]
    intro h
    apply hne
    calc (q : k) * q = (q : k) * q * (↑q⁻¹ * ↑q⁻¹) := by rw [h, mul_one]
      _ = 1 := by rw [mul_assoc, ← mul_assoc (q : k) ↑q⁻¹, Units.mul_inv, one_mul, Units.mul_inv]

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {r c v : V}
  {P : Matrix (Fin (d r)) (Fin (d c)) A}
  {Λ : A →ₐ[k] Matrix (Fin (d v)) (Fin (d v)) A}

/-- **The block homomorphisms fix the `ℓ`-th powers of an exchanged matrix.** -/
theorem IsGauged.map_pow_eq (hrc : r ≠ c)
    (hP : rMat q (d r) * legTwo (d r) P * legOne P (d c) =
      legOne P (d r) * legTwo (d c) P * rMat21 q (d c)) (σ : Bool)
    (h : IsGauged Λ (vertexFamily d v (glBlock q (d v) σ) r)
      (vertexFamily d v (glBlock q⁻¹ (d v) σ) c) P) (i : Fin (d r)) (j : Fin (d c)) :
    Λ (P i j ^ ℓ) = Matrix.scalarAlgHom (Fin (d v)) k (P i j ^ ℓ) := by
  obtain ⟨hs, hs'⟩ := geom_sum_sq_eq_zero hq hℓ hℓ1
  have hℓ0 : 0 < ℓ := by omega
  have hq1 : (q : k) ^ ℓ = 1 := hq.pow_eq_one
  have hq1' : (↑q⁻¹ : k) ^ ℓ = 1 :=
    calc (↑q⁻¹ : k) ^ ℓ = (↑q⁻¹ : k) ^ ℓ * (q : k) ^ ℓ := by rw [hq1, mul_one]
      _ = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
  rw [map_pow]
  by_cases hr : r = v
  · subst hr
    have hM : ∀ a b, Λ (P i j) a b = ∑ u, glBlock q (d r) σ i u a b • P u j := fun a b => by
      rw [h.apply, vertexFamily_self, vertexFamily_ne d r _ hrc.symm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single j (fun w _ hw => by simp [hw]) (by simp), Matrix.one_apply_eq,
        mul_one]
    cases σ
    · rw [show Λ (P i j) = Matrix.diagonal (fun a => (if a = i then (↑q⁻¹ : k) else 1) • P i j) +
          Matrix.of fun a b => if b = i then
            (if a < i then ((↑q⁻¹ : k) - q) • P a j else 0) else 0 from ?_]
      · refine diagonal_add_col_pow hs' hℓ0 hq1' i _ (by simp) fun a => ?_
        split_ifs with ha
        · rw [smul_mul_assoc, mul_smul_comm, exch_same_col hP ha]
          simp only [smul_smul]
          congr 1
          linear_combination (-(↑q⁻¹ : k) * (↑q⁻¹ - (q : k))) * Units.mul_inv q
        · simp
      · ext a b
        rw [hM, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply]
        simp only [glBlock_false_apply, add_smul, ite_smul, zero_smul, one_smul, ite_and,
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · rw [show Λ (P i j) = Matrix.diagonal (fun a => (if a = i then (q : k) else 1) • P i j) +
          Matrix.of fun a b => if b = i then
            (if i < a then ((q : k) - ↑q⁻¹) • P a j else 0) else 0 from ?_]
      · refine diagonal_add_col_pow hs hℓ0 hq1 i _ (by simp) fun a => ?_
        split_ifs with ha
        · rw [smul_mul_assoc, mul_smul_comm, exch_same_col hP ha]
          simp only [smul_smul]
          congr 1
          ring
        · simp
      · ext a b
        rw [hM, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply]
        simp only [glBlock_true_apply, add_smul, ite_smul, zero_smul, one_smul, ite_and,
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · by_cases hc : c = v
    · subst hc
      have hM : ∀ a b, Λ (P i j) a b = ∑ w, glBlock q⁻¹ (d c) σ w j a b • P i w := fun a b => by
        rw [h.apply, vertexFamily_self, vertexFamily_ne d c _ hrc]
        rw [Finset.sum_eq_single i (fun u _ hu => by simp [Ne.symm hu]) (by simp)]
        exact Finset.sum_congr rfl fun w _ => by rw [Matrix.one_apply_eq, one_mul]
      cases σ
      · rw [show Λ (P i j) = Matrix.diagonal (fun a => (if a = j then (q : k) else 1) • P i j) +
            Matrix.of fun a b => if a = j then
              (if j < b then ((q : k) - ↑q⁻¹) • P i b else 0) else 0 from ?_]
        · refine diagonal_add_row_pow hs' hℓ0 hq1 j _ (by simp) fun b => ?_
          split_ifs with hb
          · rw [smul_mul_assoc, mul_smul_comm, exch_same_row hP i hb]
            simp only [smul_smul]
            congr 1
            linear_combination (-((q : k) - ↑q⁻¹) * ((q : k) * ↑q⁻¹ + 1)) * Units.mul_inv q
          · simp
        · ext a b
          rw [hM, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply]
          simp only [glBlock_false_apply, inv_inv, add_smul, ite_smul, zero_smul, one_smul, ite_and,
            Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
            Finset.mem_univ, if_true]
          congr 1
          by_cases ha : a = j
          · simp [ha]
          · simp [ha, Ne.symm ha]
      · rw [show Λ (P i j) =
            Matrix.diagonal (fun a => (if a = j then (↑q⁻¹ : k) else 1) • P i j) +
            Matrix.of fun a b => if a = j then
              (if b < j then ((↑q⁻¹ : k) - q) • P i b else 0) else 0 from ?_]
        · refine diagonal_add_row_pow hs hℓ0 hq1' j _ (by simp) fun b => ?_
          split_ifs with hb
          · rw [smul_mul_assoc, mul_smul_comm, exch_same_row hP i hb]
            simp only [smul_smul]
            congr 1
            linear_combination (-(q : k) * ((↑q⁻¹ : k) - q)) * Units.mul_inv q
          · simp
        · ext a b
          rw [hM, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply]
          simp only [glBlock_true_apply, inv_inv, add_smul, ite_smul, zero_smul, one_smul, ite_and,
            Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
            Finset.mem_univ, if_true]
          congr 1
          by_cases ha : a = j
          · simp [ha]
          · simp [ha, Ne.symm ha]
    · have hM : Λ (P i j) = Matrix.scalarAlgHom (Fin (d v)) k (P i j) := by
        refine Matrix.ext fun a b => ?_
        rw [h.apply, vertexFamily_ne d v _ hr, vertexFamily_ne d v _ hc]
        rw [Finset.sum_eq_single i (fun u _ hu => by simp [Ne.symm hu]) (by simp),
          Finset.sum_eq_single j (fun w _ hw => by simp [hw]) (by simp)]
        show _ = Matrix.diagonal (fun _ => P i j) a b
        rw [Matrix.diagonal_apply]
        split_ifs with hab <;> simp [hab]
      rw [hM, ← map_pow]

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

/-- **`Λ^σ_v` fixes the `ℓ`-th powers of the entries of an arrow between different vertices.** -/
theorem lambdaHom_gen_pow (v : Q.I₀) (σ : Bool) (x : Q.I₁ ⊕ Q.I₁)
    (hx : Q.doubledSource x ≠ Q.doubledTarget x) (i : Fin (d (Q.doubledSource x)))
    (j : Fin (d (Q.doubledTarget x))) :
    lambdaHom q Q d v σ (LocalizedQuantumQuiverAlgebra.gen q Q d x i j ^ ℓ) =
      Matrix.scalarAlgHom (Fin (d v)) k (LocalizedQuantumQuiverAlgebra.gen q Q d x i j ^ ℓ) := by
  refine IsGauged.map_pow_eq hq hℓ hℓ1 hx ?_ σ (isGauged_gaugeHom_gen _ x) i j
  rcases x with e | e
  · exact ((isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).edge e hx).xx
  · exact ((isLocalizedFamily_gen (q := q) (Q := Q) (d := d)).edge e (Ne.symm hx)).dd

end QuantumGroup.QuiverFrobenius

end
