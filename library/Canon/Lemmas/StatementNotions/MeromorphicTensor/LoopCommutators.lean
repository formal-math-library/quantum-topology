/-
The exponents of the commutative R-matrix and the currents of the loop algebra.
-/
import Canon.Lemmas.QuantumAffine.AlgebraRelations
import Canon.Lemmas.QuantumGroup.QuantumAffine.CommutativeRMatrixEquation
import Canon.Lemmas.QuantumGroup.TCartanInverse
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The exponents of the commutative R-matrix and the currents

On a tensor product of two loop modules the exponents of the commutative R-matrix shift the
currents of either factor and multiply them by the Cartan modes of the other factor, as the matrix
of their coefficients inverts the Cartan matrix.

## Main definitions

* `StatementNotions.MeromorphicTensor.factorAct C q V W ε`: the action on one factor.
* `StatementNotions.MeromorphicTensor.hMode`: the modes `h_{i,σm}`, `m ≥ 1`, as a sequence.

## Main results

* `StatementNotions.MeromorphicTensor.logRMatrixCoeff_commutator`
-/

noncomputable section

open Finset
open scoped TensorProduct

namespace StatementNotions.MeromorphicTensor

open QuantumGroup QuantumGroup.QuantumAffine

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- The sequence of the `h_{i,σm}`, `m ≥ 1`, with `0` in degree `0`. -/
def hMode (σ : ℤˣ) (i : I) (m : ℕ) : QuantumAffine C q :=
  if hm : m = 0 then 0 else h C q i ⟨(σ : ℤ) * m, mul_ne_zero σ.ne_zero (Nat.cast_ne_zero.2 hm)⟩

variable (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]
  (W : Type*) [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]

/-- The action on one factor of a tensor product: on the first for the sign `1`, on the second for
the sign `-1`. -/
def factorAct (ε : ℤˣ) : QuantumAffine C q →ₐ[ℂ] Module.End ℂ (V ⊗[ℂ] W) :=
  if ε = 1 then (Module.End.rTensorAlgHom ℂ V W).comp (Algebra.lsmul ℂ ℂ V)
  else (Module.End.lTensorAlgHom ℂ W V).comp (Algebra.lsmul ℂ ℂ W)

variable {C q V W}

/-- The action on the first factor. -/
@[simp]
theorem factorAct_one_tmul (a : QuantumAffine C q) (v : V) (w : W) :
    factorAct C q V W 1 a (v ⊗ₜ w) = (a • v) ⊗ₜ w := by
  rw [factorAct, if_pos rfl]
  rfl

/-- The action on the second factor. -/
@[simp]
theorem factorAct_neg_one_tmul (a : QuantumAffine C q) (v : V) (w : W) :
    factorAct C q V W (-1) a (v ⊗ₜ w) = v ⊗ₜ (a • w) := by
  rw [factorAct, if_neg (by decide)]
  rfl

/-- Elements that act alike on both modules act alike on the factors. -/
theorem factorAct_congr {a b : QuantumAffine C q}
    (hV : Algebra.lsmul ℂ ℂ V a = Algebra.lsmul ℂ ℂ V b)
    (hW : Algebra.lsmul ℂ ℂ W a = Algebra.lsmul ℂ ℂ W b) (ε : ℤˣ) :
    factorAct C q V W ε a = factorAct C q V W ε b := by
  unfold factorAct
  split_ifs
  exacts [congrArg (Module.End.rTensorAlgHom ℂ V W) hV,
    congrArg (Module.End.lTensorAlgHom ℂ W V) hW]

/-- The flip exchanges the actions on the two factors. -/
theorem comm_factorAct (ε : ℤˣ) (a : QuantumAffine C q) (t : V ⊗[ℂ] W) :
    TensorProduct.comm ℂ V W (factorAct C q V W ε a t) =
      factorAct C q W V (-ε) a (TensorProduct.comm ℂ V W t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v w => rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- The actions on the two factors commute. -/
theorem commute_factorAct (ε : ℤˣ) (a b : QuantumAffine C q) :
    Commute (factorAct C q V W ε a) (factorAct C q V W (-ε) b) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact TensorProduct.ext' fun v w => by simp
  · exact TensorProduct.ext' fun v w => by simp

/-- The central element acts trivially on the factors. -/
theorem factorAct_cHalf (hV : ∀ v : V, cHalf C q 1 • v = v) (hW : ∀ w : W, cHalf C q 1 • w = w)
    (ε : ℤˣ) : factorAct C q V W ε (cHalf C q 1) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact TensorProduct.ext' fun v w => by simp [hV]
  · exact TensorProduct.ext' fun v w => by simp [hW]

/-- The commutator of a Cartan mode and a current of one factor. -/
theorem factorAct_hMode_commutator (hV : ∀ v : V, cHalf C q 1 • v = v)
    (hW : ∀ w : W, cHalf C q 1 • w = w) (ε σ s : ℤˣ) (i j : I) {m : ℕ} (hm : m ≠ 0) (r : ℤ) :
    factorAct C q V W ε (hMode C q σ i m) * factorAct C q V W ε (x C q s j r) -
        factorAct C q V W ε (x C q s j r) * factorAct C q V W ε (hMode C q σ i m) =
      (((s : ℤ) : ℂ) * (m : ℂ)⁻¹ * qInt (qPow C q i) ((m : ℤ) * C.cartan i j)) •
        factorAct C q V W ε (x C q s j (r + σ * m)) := by
  rw [hMode, dif_neg hm, map_h_commutator_x (factorAct_cHalf hV hW ε), add_comm]
  congr 1
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp
  · simp [qInt_neg]

variable [Fintype I] [DecidableEq I] {l : ℕ} {c : I → I → LaurentPolynomial ℤ}

/-- The exponents in terms of the actions on the factors, in either order. -/
theorem logRMatrixCoeff_eq_factorAct (hc : C.IsTCartanInverse l c) (ε : ℤˣ) (m : ℕ) :
    logRMatrixCoeff C q V W l c m =
      -∑ i, ∑ j, ((m : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) *
          ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ)) *
          (∑ r ∈ (c i j).coeff.support, ((c i j).coeff r : ℂ) * (q : ℂ) ^ ((m : ℤ) * r)) /
          ((q : ℂ) ^ ((m * l : ℕ) : ℤ) - (q : ℂ) ^ (-((m * l : ℕ) : ℤ)))) •
        (factorAct C q V W ε (hMode C q ε i m) * factorAct C q V W (-ε) (hMode C q (-ε) j m)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [logRMatrixCoeff]
  rw [logRMatrixCoeff, dif_neg hm]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · refine congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg _ ?_)
    exact TensorProduct.ext' fun v w => by simp [hMode, hm]
  · rw [sum_comm]
    refine congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    rw [hc.symm j i, mul_right_comm (m : ℂ)]
    exact congrArg _ (TensorProduct.ext' fun v w => by simp [hMode, hm])

/-- The contraction of the inverse with the Cartan matrix at `q ^ m`. -/
theorem sum_inverse_mul (hc : C.IsTCartanInverse l c) (m : ℕ) (j k : I) :
    ∑ i, (∑ r ∈ (c i k).coeff.support, ((c i k).coeff r : ℂ) * (q : ℂ) ^ ((m : ℤ) * r)) *
        (((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) *
          qInt (qPow C q i) ((m : ℤ) * C.cartan i j)) =
      if k = j then (q : ℂ) ^ ((m * l : ℕ) : ℤ) - (q : ℂ) ^ (-((m * l : ℕ) : ℤ)) else 0 := by
  have h := hc.sum_sub (fun r : ℤ => (q : ℂ) ^ ((m : ℤ) * r)) k j
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (h.trans (by
    congr 1
    push_cast
    ring_nf))
  rw [hc.symm k i, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  have hp : ∀ n : ℤ, ((qPow C q i ^ n : ℂˣ) : ℂ) = (q : ℂ) ^ ((C.d i : ℤ) * n) := fun n => by
    rw [qPow, ← zpow_natCast, ← zpow_mul, Units.val_zpow_eq_zpow_val]
  rw [sub_inv_mul_qInt, hp, hp, CartanDatum.pairing, zsmul_eq_mul, mul_assoc, mul_sub,
    ← zpow_add₀ q.ne_zero, ← zpow_add₀ q.ne_zero]
  congr 3 <;> ring_nf

/-- Off the unit circle `q ^ (ml)` and `q ^ (-ml)` differ. -/
theorem zpow_sub_zpow_neg_ne_zero (hq : ‖(q : ℂ)‖ ≠ 1) (hl : 0 < l) {m : ℕ} (hm : m ≠ 0) :
    (q : ℂ) ^ ((m * l : ℕ) : ℤ) - (q : ℂ) ^ (-((m * l : ℕ) : ℤ)) ≠ 0 := fun h =>
  pow_two_mul_pow_ne_one hq hl hm (by
    have h1 := mul_eq_zero_of_right ((q : ℂ) ^ ((m * l : ℕ) : ℤ)) h
    rw [mul_sub, ← zpow_add₀ q.ne_zero, ← zpow_add₀ q.ne_zero, add_neg_cancel, zpow_zero,
      sub_eq_zero] at h1
    rw [← h1, ← pow_mul, ← zpow_natCast]
    congr 1
    push_cast
    ring)

/-- The commutator of a double sum of products with an element that the first factors shift, when
the coefficients contract to a multiple of the unit matrix. -/
theorem sum_mul_commutator {A ι : Type*} [Ring A] [Algebra ℂ A] [Fintype ι] [DecidableEq ι]
    {a : ι → ι → ℂ} {P S : ι → A} {X X' : A} {b : ι → ℂ} {j : ι} {d : ℂ}
    (hS : ∀ k, Commute X (S k)) (hP : ∀ i, P i * X - X * P i = b i • X')
    (hab : ∀ k, ∑ i, a i k * b i = if k = j then d else 0) :
    (-∑ i, ∑ k, a i k • (P i * S k)) * X - X * (-∑ i, ∑ k, a i k • (P i * S k)) =
      X' * (-d • S j) := by
  have hterm : ∀ i k, a i k • (P i * S k) * X - X * a i k • (P i * S k) =
      (a i k * b i) • (X' * S k) := fun i k => by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, mul_assoc _ (S k), ← (hS k).eq, ← mul_assoc,
      ← mul_assoc, ← sub_mul, hP, smul_mul_assoc, smul_smul]
  rw [neg_mul, mul_neg, neg_smul, mul_neg, ← neg_sub', neg_inj, sum_mul, mul_sum]
  simp only [sum_mul, mul_sum, ← sum_sub_distrib, hterm]
  rw [sum_comm]
  simp only [← sum_smul, hab, ite_smul, zero_smul, sum_ite_eq', mem_univ, if_true, mul_smul_comm]

/-- **The exponents shift the currents of a factor** and multiply them by the Cartan modes of the
other factor. -/
theorem logRMatrixCoeff_commutator (hV : ∀ v : V, cHalf C q 1 • v = v)
    (hW : ∀ w : W, cHalf C q 1 • w = w) (hq : ‖(q : ℂ)‖ ≠ 1) (hc : C.IsTCartanInverse l c)
    (ε s : ℤˣ) (j : I) (m : ℕ) (r : ℤ) :
    logRMatrixCoeff C q V W l c m * factorAct C q V W ε (x C q s j r) -
        factorAct C q V W ε (x C q s j r) * logRMatrixCoeff C q V W l c m =
      factorAct C q V W ε (x C q s j (r + ε * m)) *
        factorAct C q V W (-ε) (-(((s : ℤ) : ℂ) * ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))) •
          hMode C q (-ε) j m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [logRMatrixCoeff, hMode]
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hD := zpow_sub_zpow_neg_ne_zero hq hc.1 hm
  rw [logRMatrixCoeff_eq_factorAct hc ε, map_smul]
  refine sum_mul_commutator (fun k => commute_factorAct ε _ _)
    (fun i => factorAct_hMode_commutator hV hW ε ε s i j hm r) fun k => ?_
  set D : ℂ := (q : ℂ) ^ ((m * l : ℕ) : ℤ) - (q : ℂ) ^ (-((m * l : ℕ) : ℤ)) with hDdef
  have h := congrArg (fun z => ((s : ℤ) : ℂ) * ((qPow C q k : ℂ) - ((qPow C q k)⁻¹ : ℂˣ)) / D * z)
    (sum_inverse_mul (q := q) hc m j k)
  simp only [mul_sum, ← hDdef] at h
  refine (sum_congr rfl fun i _ => ?_).trans (h.trans ?_)
  · field_simp
  · split_ifs with hk
    · subst hk
      field_simp
    · rw [mul_zero]

end StatementNotions.MeromorphicTensor
