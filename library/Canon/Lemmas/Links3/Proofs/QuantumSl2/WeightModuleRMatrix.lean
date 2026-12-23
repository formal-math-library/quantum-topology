import Canon.Lemmas.QuantumSl2.RMatrix
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Braiding

/-!
# The R-matrix of weight modules in the bracket variable

The modules `Canon.QHolonomicity.WeightModule` are written in the generators `E K⁻¹` and `K F` of
quantum `sl₂`, whose coproducts are `E K⁻¹ ⊗ 1 + K⁻¹ ⊗ E K⁻¹` and `K F ⊗ K + 1 ⊗ K F`, and without
the relation for the commutator of the two generators. The official weight modules
`QuantumSl2.WeightModuleB` at `q = s²` are the ones among them that satisfy this relation, with the
same tensor products and the same R-matrix.

## Main results

* `Published3.Links.bracketModule`: an official weight module in the generators `E K⁻¹`, `K F`.
* `Published3.Links.bracketModule_comm`, `Published3.Links.exists_bracketModule`: the modules that
  arise in this way are those with the relation for the commutator.
* `Published3.Links.bracketModule_tensorObj`: tensor products.
* `Published3.Links.rMatrix_bracketModule`: the R-matrix.
-/

namespace Published3.Links

open QuantumSl2 Canon.QHolonomicity
open scoped Kronecker

variable {k : Type*} [Field k]

/-- The coefficients of the two R-matrices agree, also where the quantum factorial vanishes. -/
theorem braidingCoeff_eq (s : kˣ) (n : ℕ) : braidingCoeff s n =
    qExpCoeff (s ^ 2) n * (((s ^ 2 : kˣ) : k) - (((s ^ 2)⁻¹ : kˣ) : k)) ^ n := by
  have hs : (s : k) ≠ 0 := s.ne_zero
  induction n with
  | zero => simp
  | succ n ih =>
    have hl : braidingCoeff s (n + 1) = braidingCoeff s n *
        (((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) ^ 2 / (1 - (((s⁻¹ : kˣ) : k) ^ 4) ^ (n + 1))) := by
      rw [braidingCoeff, braidingCoeff, Finset.prod_range_succ, mul_add, pow_add, mul_one,
        mul_div_mul_comm]
    have hr : qExpCoeff (s ^ 2) (n + 1) =
        qExpCoeff (s ^ 2) n * (((s ^ 2 : kˣ) : k) ^ n / QuantumGroup.qInt (s ^ 2) ((n : ℤ) + 1)) := by
      rw [qExpCoeff_eq, qExpCoeff_eq, QuantumGroup.qFactorial_succ, Nat.choose_succ_succ',
        Nat.choose_one_right, pow_add, mul_comm (((s ^ 2 : kˣ) : k) ^ n), mul_div_mul_comm]
    have h := QuantumGroup.sub_inv_mul_qInt (s ^ 2) ((n : ℤ) + 1)
    set l := ((s ^ 2 : kˣ) : k) - (((s ^ 2)⁻¹ : kˣ) : k) with hldef
    set y := QuantumGroup.qInt (s ^ 2) ((n : ℤ) + 1)
    have hx : ((s ^ 2 : kˣ) : k) ^ (n + 1) * (1 - (((s⁻¹ : kˣ) : k) ^ 4) ^ (n + 1)) = l * y := by
      rw [h, mul_sub, mul_one, ← mul_pow]
      congr 1
      rw [zpow_neg]
      simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, ← Nat.cast_succ, zpow_natCast]
      rw [← inv_pow]
      congr 1
      field_simp
    have hn : ((s ^ 2 : kˣ) : k) * ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) ^ 2 = l ^ 2 := by
      rw [hldef]
      simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
      field_simp
    have hv : ((s ^ 2 : kˣ) : k) ≠ 0 := (s ^ 2).ne_zero
    have key : ((s : k) - ((s⁻¹ : kˣ) : k) ^ 3) ^ 2 / (1 - (((s⁻¹ : kˣ) : k) ^ 4) ^ (n + 1)) =
        ((s ^ 2 : kˣ) : k) ^ n / y * l := by
      rw [← mul_div_mul_left _ (1 - _) (pow_ne_zero (n + 1) hv), hx, pow_succ, mul_assoc, hn]
      rcases eq_or_ne l 0 with hl0 | hl0
      · simp [hl0]
      · rw [pow_two l, ← mul_assoc, mul_comm l y, mul_div_mul_right _ _ hl0, mul_div_right_comm]
    rw [hl, hr, ih, key, pow_succ l, mul_mul_mul_comm, mul_comm (l ^ n)]

variable {q : kˣ}

/-- An official weight module in the generators `E K⁻¹` and `K F`. -/
def bracketModule (X : WeightModuleB q) : WeightModule k X.ι where
  wt := X.wt
  raise := X.E * X.Kinv
  lower := X.K * X.F
  wt_raise i j h := X.E_wt i j <| left_ne_zero_of_mul <| by
    rwa [WeightModuleB.Kinv, Matrix.mul_diagonal] at h
  wt_lower i j h := X.F_wt i j <| right_ne_zero_of_mul <| by
    rwa [WeightModuleB.K, Matrix.diagonal_mul] at h

/-- The commutator of the generators `E K⁻¹` and `K F` is that of `E` and `F`. -/
theorem bracketModule_comm (X : WeightModuleB q) :
    (bracketModule X).raise * (bracketModule X).lower -
        (bracketModule X).lower * (bracketModule X).raise =
      Matrix.diagonal fun i => QuantumGroup.qInt q ((bracketModule X).wt i) := by
  have h1 : X.E * X.Kinv * (X.K * X.F) = X.E * X.F := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X.Kinv, X.Kinv_mul_K, Matrix.one_mul]
  have h2 : X.K * X.F * (X.E * X.Kinv) = X.F * X.E := by
    rw [X.K_mul_F, X.E_mul_Kinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Units.val_mul, ← zpow_add, Matrix.mul_assoc, ← Matrix.mul_assoc X.K, X.K_mul_Kinv,
      Matrix.one_mul]
    simp
  exact (congrArg₂ (· - ·) h1 h2).trans X.comm

/-- Every module whose generators have the quantum integer of the weight as their commutator is
an official weight module in the generators `E K⁻¹` and `K F`. -/
theorem exists_bracketModule {ι : Type} [Fintype ι] [DecidableEq ι] (M : WeightModule k ι)
    (h : M.raise * M.lower - M.lower * M.raise =
      Matrix.diagonal fun i => QuantumGroup.qInt q (M.wt i)) :
    ∃ X : WeightModuleB q, ∃ e : X.ι ≃ ι, M = (bracketModule X).reindex e := by
  let K : Matrix ι ι k := Matrix.diagonal fun i => ((q ^ M.wt i : kˣ) : k)
  let K' : Matrix ι ι k := Matrix.diagonal fun i => ((q ^ (-M.wt i) : kˣ) : k)
  have hone : ∀ i, ((q ^ (-M.wt i) : kˣ) : k) * ((q ^ M.wt i : kˣ) : k) = 1 := fun i => by
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  have hK : K * K' = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg _ (funext fun i => (mul_comm _ _).trans (hone i))
  have hcomm : K' * (M.lower * M.raise) * K = M.lower * M.raise := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : (M.lower * M.raise) i j = 0
    · rw [hij, mul_zero, zero_mul]
    · obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
      have h1 := M.wt_lower i l (left_ne_zero_of_mul hl)
      have h2 := M.wt_raise l j (right_ne_zero_of_mul hl)
      rw [show M.wt j = M.wt i by omega, mul_right_comm, hone, one_mul]
  refine ⟨⟨ι, M.wt, M.raise * K, K' * M.lower, fun i j hij => M.wt_raise i j ?_,
    fun i j hij => M.wt_lower i j ?_, ?_⟩, Equiv.refl ι, ?_⟩
  · exact left_ne_zero_of_mul (by rwa [Matrix.mul_diagonal] at hij)
  · exact right_ne_zero_of_mul (by rwa [Matrix.diagonal_mul] at hij)
  · rw [← h, Matrix.mul_assoc, ← Matrix.mul_assoc K, hK, Matrix.one_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc K', hcomm]
  · refine WeightModule.ext rfl ?_ ?_
    · show M.raise = (M.raise * K * K').submatrix id id
      rw [Matrix.mul_assoc, hK, Matrix.mul_one, Matrix.submatrix_id_id]
    · show M.lower = (K * (K' * M.lower)).submatrix id id
      rw [← Matrix.mul_assoc, hK, Matrix.one_mul, Matrix.submatrix_id_id]

/-- Tensor products go to tensor products. -/
theorem bracketModule_tensorObj {s : kˣ} (X Y : WeightModuleB (s ^ 2)) :
    bracketModule (X.tensorObj Y) = (bracketModule X).tensor s (bracketModule Y) := by
  refine WeightModule.ext rfl ?_ ?_
  · show (X.E ⊗ₖ Y.K + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.E) * (X.tensorObj Y).Kinv =
      (X.E * X.Kinv) ⊗ₖ 1 + (bracketModule X).weightPow s (-2) ⊗ₖ (Y.E * Y.Kinv)
    have hw : (bracketModule X).weightPow s (-2) = X.Kinv := by
      refine congrArg _ (funext fun i => congrArg _ ?_)
      rw [sq_zpow, mul_neg, neg_mul]
      rfl
    rw [WeightModuleB.tensorObj_Kinv, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Y.K_mul_Kinv, Matrix.one_mul, hw]
  · show (X.tensorObj Y).K * (X.F ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.Kinv ⊗ₖ Y.F) =
      (X.K * X.F) ⊗ₖ (bracketModule Y).weightPow s 2 + 1 ⊗ₖ (Y.K * Y.F)
    have hw : (bracketModule Y).weightPow s 2 = Y.K := by
      refine congrArg _ (funext fun i => congrArg _ ?_)
      rw [sq_zpow]
      rfl
    rw [WeightModuleB.tensorObj_K, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, X.K_mul_Kinv, Matrix.mul_one, hw]

/-- The R-matrix of two official weight modules is the R-matrix of the same modules in the
generators `E K⁻¹` and `K F`. The upper strand carries the first module. -/
theorem rMatrix_bracketModule {s : kˣ} (X Y : WeightModuleB (s ^ 2)) (u u' : X.ι) (l l' : Y.ι) :
    WeightModule.rMatrix s (bracketModule X) (bracketModule Y) u l u' l' =
      WeightModuleB.rMatrix X Y (u', l') (u, l) := by
  set M := bracketModule X with hM
  set N := bracketModule Y with hN
  have hsemi : SemiconjBy (WeightModuleB.cartan X Y) (X.E ⊗ₖ Y.F) (M.raise ⊗ₖ N.lower) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    show (WeightModuleB.cartan X Y * (X.E ⊗ₖ Y.F) : Matrix _ _ k) (a, b) (c, d) =
      ((X.E * X.Kinv) ⊗ₖ (Y.K * Y.F) * WeightModuleB.cartan X Y : Matrix _ _ k) (a, b) (c, d)
    rw [WeightModuleB.cartan, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.kroneckerMap_apply,
      Matrix.kroneckerMap_apply, WeightModuleB.Kinv, WeightModuleB.K, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    by_cases hE : X.E a c = 0
    · simp [hE]
    by_cases hF : Y.F b d = 0
    · simp [hF]
    have he : s ^ (X.wt a * Y.wt b) =
        (s ^ 2) ^ (-X.wt c) * (s ^ 2) ^ Y.wt b * s ^ (X.wt c * Y.wt d) := by
      rw [sq_zpow, sq_zpow, ← zpow_add, ← zpow_add, X.E_wt a c hE, Y.F_wt b d hF]
      ring_nf
    simp only [he, Units.val_mul]
    ring
  have hzero : ∀ n, Fintype.card X.ι ≤ n → M.raise ^ n = 0 := fun n hn =>
    WtShift.pow_card_eq_zero (d := 2) M.wt_raise (by norm_num) hn
  set n := ((M.wt u' - M.wt u) / 2).toNat with hn
  have hother : ∀ m, m ≠ n → (M.raise ^ m) u' u = 0 := fun m hm => by
    by_contra h
    exact hm (WeightModule.toNat_wt_sub h).symm
  rw [WeightModuleB.rMatrix, WeightModuleB.theta, qExp, Finset.mul_sum]
  have hterm : ∀ m, (WeightModuleB.cartan X Y * (qExpCoeff (s ^ 2) m •
      ((((s ^ 2 : kˣ) : k) - (((s ^ 2)⁻¹ : kˣ) : k)) • (X.E ⊗ₖ Y.F)) ^ m)) (u', l') (u, l) =
      braidingCoeff s m * (M.raise ^ m) u' u * (N.lower ^ m) l' l *
        ((s ^ (M.wt u * N.wt l) : kˣ) : k) := fun m => by
    rw [smul_pow, smul_smul, ← braidingCoeff_eq, mul_smul_comm, (hsemi.pow_right m).eq,
      QuantumSl2.kronecker_pow, Matrix.smul_apply, WeightModuleB.cartan, Matrix.mul_diagonal,
      Matrix.kroneckerMap_apply, smul_eq_mul]
    simp only [mul_assoc]
    rfl
  rw [Matrix.sum_apply, Finset.sum_congr rfl fun m _ => hterm m, Finset.sum_eq_single n]
  · rfl
  · intro m _ hm
    rw [hother m hm]
    ring
  · intro h
    rw [hzero n (by simpa using h)]
    simp

end Published3.Links
