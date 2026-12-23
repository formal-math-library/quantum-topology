/-
Exactness of the traces of powers of the curvature of a split trivial bundle.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.ChernWeil.GradedDifferential
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Tactic.NoncommRing

/-!
# Transgression for orthogonal idempotents

For a matrix `A` of one-forms and a constant matrix `J` commuting with it the powers of
`J (s dA + s² A²)` have traces whose derivatives in `s` are differentials, so
`tr (J (dA + A²))^k` is exact.  For idempotents `P i` with sum one and pairwise products zero the
matrix `A = ∑ P i dP i` has `dA + A² = ∑ P i dP i dP i`, a sum with pairwise products zero, so
the sum of the traces of the powers of `J P i dP i dP i` is exact.

* `HodgeRiemann.GradedDifferential.trace_pow_curvature_mem_range`: the transgression.
* `HodgeRiemann.GradedDifferential.sum_trace_pow_mem_range`: the sum over the idempotents.
-/

open Matrix

noncomputable section

namespace HodgeRiemann.GradedDifferential

variable {Ω : Type*} [Ring Ω] [Algebra ℝ Ω] {G : GradedDifferential Ω}
  {n : Type*} [Fintype n] [DecidableEq n]

omit [Algebra ℝ Ω] [DecidableEq n] in
theorem map_derivative_mul (M N : Matrix n n (Polynomial Ω)) :
    (M * N).map Polynomial.derivative =
      M.map Polynomial.derivative * N + M * N.map Polynomial.derivative := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Polynomial.derivative_mul, Finset.sum_add_distrib]

theorem map_derivative_pow_trace {Y : Matrix n n (Polynomial Ω)}
    (hY : G.polynomial.IsMatHom 2 Y) (hY' : G.polynomial.IsMatHom 2 (Y.map Polynomial.derivative)) :
    ∀ e m : ℕ, ((Y ^ (e + 1)).map Polynomial.derivative * Y ^ m).trace =
      (e + 1) • (Y.map Polynomial.derivative * Y ^ (e + m)).trace
  | 0, m => by simp
  | e + 1, m => by
    rw [pow_succ _ (e + 1), map_derivative_mul, add_mul, Matrix.trace_add, mul_assoc, ← pow_succ',
      map_derivative_pow_trace hY hY' e (m + 1), mul_assoc,
      (hY.pow (e + 1)).trace_mul_comm (hY'.mul (hY.pow m)),
      mul_assoc (Y.map Polynomial.derivative) (Y ^ m), ← pow_add,
      show e + (m + 1) = m + (e + 1) by omega, show e + 1 + m = m + (e + 1) by omega,
      mul_assoc 2, pow_mul, neg_one_sq, one_pow, one_smul, ← succ_nsmul]

/-- Moving a central factor to the front. -/
theorem mul_central {R : Type*} [Ring R] {S : R} (hS : ∀ M, S * M = M * S) (x y : R) :
    x * (S * y) = S * (x * y) := by
  rw [← mul_assoc, ← hS x, mul_assoc]

section Path

variable {a j S : Matrix n n Ω}

/-- The curvature of the path `s a`, multiplied by `j`. -/
def pathCurvature (G : GradedDifferential Ω) (a j S : Matrix n n Ω) : Matrix n n Ω :=
  j * (S * G.matD a + S * S * (a * a))

omit [DecidableEq n] in
theorem isMatHom_pathCurvature (ha : G.IsMatHom 1 a) (hj : G.IsMatHom 0 j)
    (hS : G.IsMatHom 0 S) : G.IsMatHom 2 (pathCurvature G a j S) := by
  simpa [pathCurvature] using
    hj.mul (IsMatHom.add (hS.mul ha.matD) ((hS.mul hS).mul (ha.mul ha)))

theorem matD_pathCurvature (ha : G.IsMatHom 1 a) (hj : G.IsMatHom 0 j) (hjd : G.matD j = 0)
    (hS : G.IsMatHom 0 S) (hSd : G.matD S = 0) (hScomm : ∀ M, S * M = M * S) (hja : j * a = a * j) :
    G.matD (pathCurvature G a j S) =
      pathCurvature G a j S * (S * a) - S * a * pathCurvature G a j S := by
  have hF : G.matD (S * G.matD a + S * S * (a * a)) =
      S * S * (G.matD a * a - a * G.matD a) := by
    rw [matD_add, hS.matD_mul, hSd, matD_matD, (hS.mul hS).matD_mul, hS.matD_mul, hSd, ha.matD_mul]
    simp [sub_eq_add_neg]
  have hBj : S * a * j = j * (S * a) := by
    rw [mul_central hScomm, hja, mul_assoc]
  rw [pathCurvature, hj.matD_mul, hjd, zero_mul, zero_add, pow_zero, one_smul, hF,
    ← mul_assoc (S * a) j,
    hBj, mul_assoc j _ (S * a), mul_assoc j (S * a), ← mul_sub]
  congr 1
  simp only [mul_add, add_mul, mul_assoc, mul_sub, mul_central hScomm]
  abel

/-- The differential of `tr (j a Y^e)` is the derivative of the trace of the next power. -/
theorem d_trace_mul_pow_pathCurvature (ha : G.IsMatHom 1 a) (hj : G.IsMatHom 0 j)
    (hjd : G.matD j = 0) (hS : G.IsMatHom 0 S) (hSd : G.matD S = 0)
    (hScomm : ∀ M, S * M = M * S) (hja : j * a = a * j) (e : ℕ) :
    G.d (j * a * pathCurvature G a j S ^ e).trace =
      (j * (G.matD a + (S + S) * (a * a)) * pathCurvature G a j S ^ e).trace := by
  have hY := isMatHom_pathCurvature ha hj hS
  have hdY := matD_pathCurvature ha hj hjd hS hSd hScomm hja
  rw [d_trace, (hj.mul ha).matD_mul, hj.matD_mul, hjd,
    IsMatHom.matD_pow (k := 1) hY hdY e]
  generalize pathCurvature G a j S = Y at hY
  have hswap : (j * a * (Y ^ e * (S * a))).trace = -(j * (S * (a * a)) * Y ^ e).trace := by
    have hre : j * a * (Y ^ e * (S * a)) = S * (j * a * Y ^ e) * a := by
      simp only [mul_assoc, mul_central hScomm]
    have hre' : j * (S * (a * a)) * Y ^ e = S * (j * (a * a)) * Y ^ e := by
      rw [mul_central hScomm]
    rw [hre, hre', (hS.mul ((hj.mul ha).mul (hY.pow e))).trace_mul_comm ha,
      show (0 + (0 + 1 + 2 * e)) * 1 = 2 * e + 1 by ring, pow_succ, pow_mul, neg_one_sq, one_pow,
      one_mul, neg_one_smul]
    congr 2
    rw [mul_central hScomm, mul_assoc S]
    congr 1
    simp only [← mul_assoc, hja]
    rw [mul_assoc a j a, hja, ← mul_assoc]
  have hkeep : j * a * (S * a * Y ^ e) = j * (S * (a * a)) * Y ^ e := by
    simp only [mul_assoc, mul_central hScomm]
  simp only [zero_mul, zero_add, pow_zero, one_smul, pow_one, neg_one_smul, mul_sub, neg_sub,
    Matrix.trace_add, Matrix.trace_sub, mul_add, add_mul]
  rw [hkeep, hswap]
  abel

end Path

variable {A J : Matrix n n Ω}

omit [Fintype n] [DecidableEq n] in
theorem isMatHom_map_C {k : ℕ} {M : Matrix n n Ω} (hM : G.IsMatHom k M) :
    G.polynomial.IsMatHom k (M.map Polynomial.C) := fun i l => G.C_mem_polynomial (hM i l)

theorem isMatHom_scalar_X :
    G.polynomial.IsMatHom 0 (Matrix.scalar n (Polynomial.X : Polynomial Ω)) := fun i l => by
  rw [Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs
  exacts [G.X_mem_polynomial, zero_mem _]

theorem matD_scalar_X :
    G.polynomial.matD (Matrix.scalar n (Polynomial.X : Polynomial Ω)) = 0 :=
  Matrix.ext fun i l => by
    rw [GradedDifferential.matD, Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs
    exacts [G.polynomial_d_X, map_zero _]

omit [Fintype n] [DecidableEq n] in
theorem matD_map_C (M : Matrix n n Ω) :
    G.polynomial.matD (M.map Polynomial.C) = (G.matD M).map Polynomial.C :=
  Matrix.ext fun _ _ => G.polynomial_d_C _

omit [Fintype n] [DecidableEq n] [Algebra ℝ Ω] in
theorem map_derivative_map_C (M : Matrix n n Ω) :
    (M.map Polynomial.C).map Polynomial.derivative = 0 :=
  Matrix.ext fun i l => by simp

/-- The derivative of the path. -/
theorem map_derivative_pathCurvature (A J : Matrix n n Ω) :
    (pathCurvature G.polynomial (A.map Polynomial.C) (J.map Polynomial.C)
        (Matrix.scalar n Polynomial.X)).map Polynomial.derivative =
      J.map Polynomial.C * (G.polynomial.matD (A.map Polynomial.C) +
        (Matrix.scalar n Polynomial.X + Matrix.scalar n Polynomial.X) *
          (A.map Polynomial.C * A.map Polynomial.C)) := by
  have hSder : (Matrix.scalar n (Polynomial.X : Polynomial Ω)).map Polynomial.derivative = 1 :=
    Matrix.ext fun i l => by
      rw [Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs <;> simp
  rw [pathCurvature, matD_map_C, map_derivative_mul, map_derivative_map_C, zero_mul, zero_add,
    Matrix.map_add _ (map_add _), map_derivative_mul, map_derivative_mul, map_derivative_mul,
    map_derivative_mul, map_derivative_map_C, map_derivative_map_C, hSder]
  simp only [zero_mul, mul_zero, add_zero, one_mul, mul_one]

/-- **Transgression**: the trace of a power of `J (dA + A²)` is exact. -/
theorem trace_pow_curvature_mem_range (hA : G.IsMatHom 1 A) (hJ : G.IsMatHom 0 J)
    (hdJ : G.matD J = 0) (hc : Commute J A) (e : ℕ) :
    ((J * (G.matD A + A * A)) ^ (e + 1)).trace ∈ LinearMap.range G.d := by
  set a : Matrix n n (Polynomial Ω) := A.map Polynomial.C with ha_def
  set j : Matrix n n (Polynomial Ω) := J.map Polynomial.C with hj_def
  set S : Matrix n n (Polynomial Ω) := Matrix.scalar n Polynomial.X with hS_def
  have hScomm : ∀ M : Matrix n n (Polynomial Ω), S * M = M * S := fun M =>
    (Matrix.scalar_commute _ Polynomial.commute_X M).eq
  have hja : j * a = a * j := by rw [hj_def, ha_def, ← Matrix.map_mul, hc.eq, Matrix.map_mul]
  have hjd : G.polynomial.matD j = 0 := by
    rw [hj_def, matD_map_C, hdJ, Matrix.map_zero _ (map_zero _)]
  set Y := pathCurvature G.polynomial a j S with hY_def
  have hY : G.polynomial.IsMatHom 2 Y :=
    isMatHom_pathCurvature (isMatHom_map_C hA) (isMatHom_map_C hJ) isMatHom_scalar_X
  have hY' : G.polynomial.IsMatHom 2 (Y.map Polynomial.derivative) := by
    rw [hY_def, ha_def, hj_def, hS_def, map_derivative_pathCurvature]
    have h1 : G.polynomial.IsMatHom 2 (G.polynomial.matD (A.map Polynomial.C)) :=
      (isMatHom_map_C hA).matD
    have h2 : G.polynomial.IsMatHom 2
        ((Matrix.scalar n Polynomial.X + Matrix.scalar n Polynomial.X) *
          (A.map Polynomial.C * A.map Polynomial.C)) := by
      simpa only [zero_add] using (IsMatHom.add isMatHom_scalar_X isMatHom_scalar_X).mul
        ((isMatHom_map_C hA).mul (isMatHom_map_C hA))
    simpa only [zero_add] using (isMatHom_map_C hJ).mul (IsMatHom.add h1 h2)
  set f := (Y ^ (e + 1)).trace with hf
  have hder : Polynomial.derivative f =
      (e + 1) • G.polynomial.d (j * a * Y ^ e).trace := by
    have h0 := map_derivative_pow_trace hY hY' e 0
    rw [pow_zero, mul_one, add_zero] at h0
    have ht : Polynomial.derivative f = ((Y ^ (e + 1)).map Polynomial.derivative).trace := by
      simp [f, Matrix.trace]
    rw [ht, h0, hY_def, d_trace_mul_pow_pathCurvature (isMatHom_map_C hA) (isMatHom_map_C hJ) hjd
      isMatHom_scalar_X matD_scalar_X hScomm hja, ha_def, hj_def, hS_def,
      map_derivative_pathCurvature]
  have hcoeff : ∀ m, f.coeff (m + 1) ∈ LinearMap.range G.d := fun m => by
    refine ⟨((m + 1 : ℕ) : ℝ)⁻¹ • (e + 1) • ((j * a * Y ^ e).trace.coeff m), ?_⟩
    have h1 := congrArg (Polynomial.coeff · m) hder
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_smul] at h1
    rw [map_smul, map_nsmul, ← coeff_polyD,
      show G.polyD (j * a * Y ^ e).trace = G.polynomial.d (j * a * Y ^ e).trace from rfl, ← h1,
      ← Nat.cast_one (R := Ω), ← Nat.cast_add, ← map_natCast (algebraMap ℝ Ω), ← Algebra.commutes,
      ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 m.succ_ne_zero), one_smul]
  have hzero : f.coeff 0 = 0 := by
    have hS0 : S.map Polynomial.constantCoeff = 0 := Matrix.ext fun i l => by
      rw [Matrix.map_apply, hS_def, Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    have h0 : Y.map Polynomial.constantCoeff = 0 := by
      rw [hY_def, pathCurvature, Matrix.map_mul, Matrix.map_add _ (map_add _), Matrix.map_mul,
        Matrix.map_mul, Matrix.map_mul, hS0]
      simp
    rw [hf, ← Polynomial.constantCoeff_apply, AddMonoidHom.map_trace, pow_succ, Matrix.map_mul, h0,
      mul_zero, Matrix.trace_zero]
  have heval : ∑ m ∈ Finset.range (f.natDegree + 1), f.coeff m =
      ((J * (G.matD A + A * A)) ^ (e + 1)).trace := by
    set ev : Polynomial Ω →+* Ω :=
      Polynomial.eval₂RingHom' (RingHom.id Ω) 1 fun _ => Commute.one_right _
    have hev : ∀ g : Polynomial Ω, ev g = ∑ m ∈ Finset.range (g.natDegree + 1), g.coeff m :=
      fun g => (Polynomial.eval₂_eq_sum_range _ _).trans
        (Finset.sum_congr rfl fun m _ => by simp)
    have hC : ∀ M : Matrix n n Ω, ev.mapMatrix (M.map Polynomial.C) = M := fun M =>
      Matrix.ext fun i l => (Polynomial.eval₂_C _ _).trans rfl
    have hS1 : ev.mapMatrix S = 1 := Matrix.ext fun i l => by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, hS_def, Matrix.scalar_apply,
        Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs
      exacts [Polynomial.eval₂_X _ _, map_zero _]
    rw [← hev, hf, AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_pow, hY_def,
      pathCurvature, map_mul, map_add, map_mul, map_mul, map_mul, map_mul, hS1, matD_map_C, hj_def,
      ha_def, hC, hC, hC, one_mul, one_mul, one_mul]
  rw [← heval, Finset.sum_range_succ', hzero, add_zero]
  exact Submodule.sum_mem _ fun m _ => hcoeff m

section Idempotents

variable {κ : Type*} [Fintype κ] {P : κ → Matrix n n Ω} (hP : ∀ i, G.IsMatHom 0 (P i))
  (horth : ∀ i j, i ≠ j → P i * P j = 0) (hidem : ∀ i, P i * P i = P i)

include hP hidem in
omit [Fintype κ] [DecidableEq n] in
theorem matD_eq_of_idem (i : κ) : G.matD (P i) = G.matD (P i) * P i + P i * G.matD (P i) := by
  have h := congrArg G.matD (hidem i)
  rwa [(hP i).matD_mul, pow_zero, one_smul, eq_comm] at h

include hP hidem in
omit [Fintype κ] in
theorem mul_matD_mul_eq_zero (i : κ) : P i * G.matD (P i) * P i = 0 := by
  have h := congrArg (fun M => P i * M * P i) (matD_eq_of_idem hP hidem i)
  simp only [mul_add, add_mul, ← mul_assoc, hidem] at h
  rw [mul_assoc (P i * G.matD (P i)) (P i) (P i), hidem] at h
  exact left_eq_add.1 h

include hP hidem in
omit [Fintype κ] in
/-- The curvature commutes with the idempotent. -/
theorem curvature_mul_self (i : κ) :
    P i * (G.matD (P i) * G.matD (P i)) * P i = P i * (G.matD (P i) * G.matD (P i)) := by
  have h1 : G.matD (P i) * P i = (1 - P i) * G.matD (P i) := by
    rw [sub_mul, one_mul, eq_sub_iff_add_eq]
    exact (matD_eq_of_idem hP hidem i).symm
  have h2 : G.matD (P i) * (1 - P i) = P i * G.matD (P i) := by
    rw [mul_sub, mul_one, sub_eq_iff_eq_add']
    exact matD_eq_of_idem hP hidem i
  calc P i * (G.matD (P i) * G.matD (P i)) * P i
      = P i * (G.matD (P i) * (G.matD (P i) * P i)) := by simp only [mul_assoc]
    _ = P i * ((G.matD (P i) * (1 - P i)) * G.matD (P i)) := by rw [h1]; simp only [mul_assoc]
    _ = P i * (G.matD (P i) * G.matD (P i)) := by
        rw [h2, ← mul_assoc, ← mul_assoc, hidem, mul_assoc]

include hP horth hidem in
/-- **The sum of the traces of the powers of the curvatures is exact.** -/
theorem sum_trace_pow_mem_range (hsum : ∑ i, P i = 1) (hJ : G.IsMatHom 0 J)
    (hdJ : G.matD J = 0) (hJP : ∀ i, Commute J (P i)) (e : ℕ) :
    ∑ i, ((J * (P i * (G.matD (P i) * G.matD (P i)))) ^ (e + 1)).trace ∈
      LinearMap.range G.d := by
  classical
  set A := ∑ i, P i * G.matD (P i) with hA
  have hAh : G.IsMatHom 1 A := fun i l => by
    rw [hA, Matrix.sum_apply]
    exact Submodule.sum_mem _ fun a _ => by simpa using ((hP a).mul (hP a).matD) i l
  have hJD : ∀ i, Commute J (G.matD (P i)) := fun i => by
    have h := congrArg G.matD (hJP i).eq
    rwa [hJ.matD_mul, (hP i).matD_mul, hdJ, zero_mul, zero_add, mul_zero, smul_zero, add_zero,
      pow_zero, one_smul] at h
  have hJA : Commute J A := Commute.sum_right _ _ _ fun i _ => (hJP i).mul_right (hJD i)
  set K := fun i => P i * (G.matD (P i) * G.matD (P i)) with hK
  have hsumD : ∑ i, G.matD (P i) = 0 := by
    have : G.matD (∑ i, P i) = ∑ i, G.matD (P i) :=
      Matrix.ext fun a l => by simp [GradedDifferential.matD, Matrix.sum_apply]
    rw [← this, hsum, matD_one]
  have hF : G.matD A + A * A = ∑ i, K i := by
    have hdA : G.matD A = ∑ i, G.matD (P i) * G.matD (P i) := by
      have : G.matD A = ∑ i, G.matD (P i * G.matD (P i)) :=
        Matrix.ext fun a l => by simp [hA, GradedDifferential.matD, Matrix.sum_apply]
      refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [(hP i).matD_mul, matD_matD, mul_zero, smul_zero, add_zero]
    have hcross : ∀ i l, i ≠ l → G.matD (P i) * P l = -(P i * G.matD (P l)) := fun i l hil => by
      have h := congrArg G.matD (horth i l hil)
      rw [(hP i).matD_mul, pow_zero, one_smul, matD_zero] at h
      exact eq_neg_of_add_eq_zero_left h
    have hterm : ∀ i l, P i * G.matD (P i) * (P l * G.matD (P l)) =
        if i = l then 0 else -(P i * (G.matD (P l) * G.matD (P l))) := fun i l => by
      rw [← mul_assoc, mul_assoc (P i) (G.matD (P i)) (P l)]
      split_ifs with hil
      · subst hil
        rw [← mul_assoc, mul_matD_mul_eq_zero hP hidem, zero_mul]
      · rw [hcross i l hil, mul_neg, ← mul_assoc (P i), hidem, neg_mul, mul_assoc]
    rw [hdA, hA, Finset.sum_mul_sum, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_neg_distrib, ← Finset.sum_mul,
      Finset.filter_ne', ← sub_eq_add_neg]
    rw [eq_sub_of_add_eq ((Finset.sum_erase_add _ _ (Finset.mem_univ l)).trans hsum)]
    simp only [hK]
    noncomm_ring
  have hKK : ∀ i l, i ≠ l → K i * K l = 0 := fun i l hil => by
    have : K i * K l = K i * P i * (P l * (G.matD (P l) * G.matD (P l))) := by
      simp only [hK]
      rw [curvature_mul_self hP hidem]
    rw [this, mul_assoc, ← mul_assoc (P i), horth i l hil, zero_mul, mul_zero]
  have hJK : ∀ i, Commute J (K i) := fun i => (hJP i).mul_right ((hJD i).mul_right (hJD i))
  have hpow : ∀ q, (J * ∑ i, K i) ^ (q + 1) = ∑ i, (J * K i) ^ (q + 1) := fun q => by
    induction q with
    | zero => simp [Finset.mul_sum]
    | succ q ih =>
      rw [pow_succ, ih, Finset.mul_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ (J * K i) (q + 1)]
      refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun l _ hli => ?_
      rw [pow_succ, mul_assoc, mul_assoc J (K i) (J * K l), ← mul_assoc (K i) J, ← (hJK i).eq,
        mul_assoc J (K i), hKK i l hli.symm, mul_zero, mul_zero, mul_zero]
  have h := trace_pow_curvature_mem_range hAh hJ hdJ hJA e
  rwa [hF, hpow, Matrix.trace_sum] at h

end Idempotents

end HodgeRiemann.GradedDifferential
