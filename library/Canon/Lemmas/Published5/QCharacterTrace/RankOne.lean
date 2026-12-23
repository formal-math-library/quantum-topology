/-
The trace of Frenkel and Reshetikhin over the evaluation modules of rank one.
-/
import Canon.Lemmas.GarsideBaxter.Baxter.EvalModule
import Canon.Lemmas.Published5.QCharacterTrace.Diagonal
import Canon.Lemmas.Published5.QCharacterTrace.TensorTrace
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.RootSystem.RankOne

/-!
# Partial traces over the evaluation modules of rank one

For a Cartan datum on one node, with symmetrizer `d` and `v = q ^ d`, the Cartan part of the quantum
affine algebra acts by diagonal matrices on the two-dimensional evaluation module at `a`.

## Main definitions

* `Published5.QCharacterTrace.evalBasis`: the basis of the evaluation module.

## Main results

* `Published5.QCharacterTrace.h_smul_evalBasis`: the eigenvalues of the `h_n`, `n > 0`.
* `Published5.QCharacterTrace.trace_evalModule`: the partial trace of an exponential of the `h_n`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine TensorProduct GarsideBaxter.Baxter

namespace Published5.QCharacterTrace

/-- A coefficient of an exponential depends on the terms of at most its degree. -/
theorem expCoeff_congr_of_le {A : Type*} [Ring A] [Algebra ℂ A] {a b : ℕ → A} {n : ℕ}
    (h : ∀ m ≤ n, m ≠ 0 → a m = b m) : expCoeff a n = expCoeff b n := by
  refine Finset.sum_congr rfl fun l hl => congrArg _ ?_
  clear hl
  suffices ∀ k ≤ n, PowerSeries.coeff k ((PowerSeries.mk fun m => if m = 0 then 0 else a m) ^ l) =
      PowerSeries.coeff k ((PowerSeries.mk fun m => if m = 0 then 0 else b m) ^ l) from
    this n le_rfl
  induction l with
  | zero => exact fun _ _ => rfl
  | succ l ih =>
    intro k hk
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hij' := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    rw [ih ij.1 (by omega), PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split_ifs with h0
    · rfl
    · rw [h ij.2 (by omega) h0]

variable {q : ℂˣ} (C : CartanDatum (Fin 1)) (hq : ¬ IsOfFinOrder q) (a : ℂˣ)

/-- `(2ρ, ω) = d` in rank one. -/
theorem form_twoRho_fin_one (y : Fin 1 → ℤ) : C.form C.twoRho y = C.d 0 * y 0 := by
  have h := C.isFiniteType_fin_one.toWeight_twoRho_apply 0
  have e : C.cartan 0 0 = 2 := C.cartan_diag 0
  simp [CartanDatum.toWeight, CartanDatum.simpleRoot, e] at h
  have h1 : C.twoRho 0 = 1 := by omega
  simp [CartanDatum.form, h1]

/-- The basis of the evaluation module. -/
noncomputable def evalBasis : Basis (Fin 2) ℂ (evalModule C hq a) :=
  (Pi.basisFun ℂ (Fin 2)).map (evalCoord C hq a)

/-- The basis vectors are the coordinate vectors. -/
theorem evalBasis_apply (p : Fin 2) : evalBasis C hq a p = evalCoord C hq a (Pi.single p 1) := by
  rw [evalBasis, Basis.map_apply, Pi.basisFun_apply]

/-- The basis vectors have the weights `1` and `-1`. -/
theorem evalBasis_mem_weightSpace (p : Fin 2) : evalBasis C hq a p ∈
    weightSpace C q (evalModule C hq a) fun _ => if p = 0 then 1 else -1 := by
  intro i
  obtain rfl := Fin.eq_zero i
  rw [evalBasis_apply, smul_evalCoord, ← map_smul, QuantumAffineExampleModules.eval_k]
  congr 1
  funext j
  fin_cases p <;> fin_cases j <;> simp

variable (q) in
/-- The eigenvalue of `h_n` on a basis vector of the evaluation module. -/
noncomputable def evalValue (p : Fin 2) (n : ℕ) : ℂ :=
  (n : ℂ)⁻¹ * qInt (qPow C q 0) n * ((a : ℂ) ^ n *
    if p = 0 then ((qPow C q 0 : ℂ) ^ n)⁻¹ else -(qPow C q 0 : ℂ) ^ n)

/-- The basis vectors are eigenvectors of the `h_n`, `n > 0`. -/
theorem h_smul_evalBasis (i : Fin 1) {n : ℕ} (hn : (n : ℤ) ≠ 0) (p : Fin 2) :
    h C q i ⟨n, hn⟩ • evalBasis C hq a p = evalValue q C a p n • evalBasis C hq a p := by
  obtain rfl := Fin.eq_zero i
  rw [evalBasis_apply, smul_evalCoord, ← map_smul]
  congr 1
  funext j
  fin_cases p <;> fin_cases j <;>
    simp [evalValue, evalRep, h, freeH, evalGen, mul_assoc]

/-- **The partial trace over the evaluation module** of an exponential of the `h_n`. -/
theorem trace_evalModule {H : Type*} [CommRing H] [Algebra ℂ H] (f g : (Fin 1 → ℤ) → H)
    {y : ℕ → End ℂ (evalModule C hq a) ⊗[ℂ] H} {x : ℕ → H} {n : ℕ}
    (hy : ∀ m ≤ n, ∀ hm : (m : ℤ) ≠ 0,
      y m = Algebra.lsmul ℂ ℂ (evalModule C hq a) (h C q 0 ⟨m, hm⟩) ⊗ₜ x m) :
    TensorProduct.lid ℂ H ((LinearMap.trace ℂ (evalModule C hq a)).rTensor H
      (weightSum C q (evalModule C hq a) f * expCoeff y n * weightSum C q (evalModule C hq a) g)) =
      f (fun _ => 1) * expCoeff (fun m => evalValue q C a 0 m • x m) n * g (fun _ => 1) +
        f (fun _ => -1) * expCoeff (fun m => evalValue q C a 1 m • x m) n * g fun _ => -1 := by
  have hw : ∀ f : (Fin 1 → ℤ) → H, weightSum C q (evalModule C hq a) f =
      diagonalOperator H (evalBasis C hq a) (∑ p : Fin 2, Pi.single p 1 ⊗ₜ
        f fun _ => if p = 0 then 1 else -1) :=
    finsum_projection_eq_diagonalOperator _ hq (evalModule C hq a).typeOne
      (evalBasis_mem_weightSpace C hq a)
  have hy' : ∀ m ≤ n, m ≠ 0 → y m = diagonalOperator H (evalBasis C hq a)
      ((fun p => evalValue q C a p m) ⊗ₜ x m) := fun m hmn hm => by
    have hm' : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hm
    have h1 : Algebra.lsmul ℂ ℂ (evalModule C hq a) (h C q 0 ⟨m, hm'⟩) =
        diagonalEnd (evalBasis C hq a) fun p => evalValue q C a p m :=
      eq_diagonalEnd _ (h_smul_evalBasis C hq a 0 hm')
    rw [hy m hmn hm', h1]
    rfl
  rw [hw, hw, expCoeff_congr_of_le hy', trace_diagonalOperator_expCoeff, Fin.sum_univ_two,
    diagonalEntry_sum_single, diagonalEntry_sum_single, diagonalEntry_sum_single,
    diagonalEntry_sum_single]
  simp only [diagonalEntry_tmul, if_true, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]

end Published5.QCharacterTrace
