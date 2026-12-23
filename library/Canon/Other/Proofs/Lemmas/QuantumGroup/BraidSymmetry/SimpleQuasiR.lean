import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Coproduct
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankOne.QExponential

/-!
# The q-exponential of a simple root and Jantzen's symmetry

For representations `π`, `π'` with commuting images the truncated q-exponential `L` of
`E i ⊗ F i` intertwines the comultiplication with its conjugate by `T_i`:
`L * Δ u = (T_i⁻¹ ⊗ T_i⁻¹) (Δ (T_i u)) * L`.
-/

noncomputable section

open Finsupp TensorProduct

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {A : Type*} [Ring A] [Algebra k A] (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) {i j : I} (hji : j ≠ i)
  {r : ℕ} (hr : D.a i j = -(r : ℤ))

variable (π π' : QuantumGroup D.rootLattice q →ₐ[k] A) (i) (M : ℕ) in
/-- The truncated q-exponential of `E i ⊗ F i`. -/
def simpleQuasiR : A :=
  ∑ n ∈ Finset.range M, quasiRCoefficient (q ^ D.d i) n • (π (E i ^ n) * π' (F i ^ n))

variable {π π' : QuantumGroup D.rootLattice q →ₐ[k] A} (hc : ∀ x y, Commute (π x) (π' y))
  {M : ℕ}

include hc in
lemma simpleQuasiR_mul_K (γ : I →₀ ℤ) :
    simpleQuasiR i π π' M * (π (K γ) * π' (K γ)) =
      π (K γ) * π' (K γ) * simpleQuasiR i π π' M := by
  set c : k := ((q ^ ((D.d i : ℤ) * D.rootLattice.coroot i γ) : kˣ) : k)
  set c' : k := ((q ^ (-((D.d i : ℤ) * D.rootLattice.coroot i γ)) : kˣ) : k)
  have hcc : c * c' = 1 := by
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  have hE : ∀ n : ℕ, (K γ : QuantumGroup D.rootLattice q) * E i ^ n = c ^ n • (E i ^ n * K γ) :=
    fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, K_mul_E, mul_smul_comm,
          smul_smul, ← pow_succ c, mul_assoc]
  have hF : ∀ n : ℕ, (K γ : QuantumGroup D.rootLattice q) * F i ^ n = c' ^ n • (F i ^ n * K γ) :=
    fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, K_mul_F, mul_smul_comm,
          smul_smul, ← pow_succ c', mul_assoc]
  simp only [simpleQuasiR, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  refine Finset.sum_congr rfl fun n _ => congrArg _ ?_
  rw [((hc _ _).symm).mul_mul_mul_comm, ((hc _ _).symm).mul_mul_mul_comm, ← map_mul, ← map_mul,
    ← map_mul, ← map_mul, hE, hF, map_smul, map_smul, smul_mul_smul_comm, ← mul_pow, hcc, one_pow,
    one_smul]

section Step

variable (hM : π (E i ^ M) = 0)

include hq hM in
/-- The q-exponential on `E i`. -/
lemma simpleQuasiR_mul_E_self :
    simpleQuasiR i π π' M * comulPair π π' hc (E i) =
      (π (E i) * π' (K (-single i 1)) + π' (E i)) * simpleQuasiR i π π' M := by
  set p : k := qp D q i (-2) with hp
  set p' : k := qp D q i 2 with hp'
  set δ : k := qGap D q i
  set c : ℕ → k := quasiRCoefficient (q ^ D.d i) with hcdef
  have hpp : p * p' = 1 := by rw [hp, hp', ← qp_add]; simp
  have hg : ∀ n : ℕ, RankOneQExponential.geom p (n + 1) =
      qp D q i (-(n : ℤ)) * qNat (q ^ D.d i) (n + 1) := fun n => by
    induction n with
    | zero => simp [RankOneQExponential.geom, qNat_one]
    | succ n ih =>
      have h : qNat (q ^ D.d i) (1 + (n + 1)) = qp D q i ((n + 1 : ℕ) : ℤ) * 1 +
          qp D q i (-((1 : ℕ) : ℤ)) * qNat (q ^ D.d i) (n + 1) := by
        rw [qNat_add _ 1 (n + 1), qNat_one]
        rfl
      rw [RankOneQExponential.geom_succ, ih, show n + 1 + 1 = 1 + (n + 1) by omega, h, hp,
        mul_one, mul_add, ← qp_add, neg_add_cancel, qp_zero, ← mul_assoc, ← mul_assoc, ← qp_add,
        ← qp_add, add_comm]
      congr 3
      push_cast
      ring
  have hgu : ∀ n, IsUnit (RankOneQExponential.geom p (n + 1)) := fun n => by
    rw [hg, isUnit_iff_ne_zero]
    exact mul_ne_zero (qp_ne_zero i _) (qNat_qi_ne_zero hq i n.succ_ne_zero)
  have hrec : ∀ n, c (n + 1) * RankOneQExponential.geom p (n + 1) = δ * c n := fun n => by
    rw [hg]
    linear_combination qp D q i (-(n : ℤ)) * quasiRCoefficient_succ hq (i := i) n +
      δ * c n * qp_mul_neg (D := D) (q := q) i n
  have hroot : D.rootLattice.root i = single i 1 := rfl
  have hKF : ∀ m : ℤ, (K (single i m) : QuantumGroup D.rootLattice q) * F i =
      qp D q i (-(2 * m)) • (F i * K (single i m)) := fun m => by
    rw [K_mul_F, qp_eq, D.rootLattice_coroot_single, D.a_self, mul_comm m, mul_neg]
  have hL : π' (Ki i) * π' (F i) = p • (π' (F i) * π' (Ki i)) := by
    rw [← map_mul, ← map_mul, ← map_smul, Ki_eq, hroot, hKF, mul_one]
  have hL' : π' (K (-single i 1)) * π' (F i) = p' • (π' (F i) * π' (K (-single i 1))) := by
    rw [← map_mul, ← map_mul, ← map_smul, ← single_neg, hKF, mul_neg, mul_one, neg_neg]
  have hd : δ • (π' (E i) * π' (F i) - π' (F i) * π' (E i)) =
      π' (Ki i) - π' (K (-single i 1)) := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_sub, ← map_smul, E_mul_F_self, smul_smul, hroot]
    change π' ((δ * δ⁻¹) • _) = _
    rw [mul_inv_cancel₀ (qGap_qi_ne_zero hq i), one_smul]
  have key := RankOneQExponential.qexp_intertwine (R := A) (c := c) (N := M) hrec hgu hpp
    (X := π (E i)) (Y := π' (F i)) (Z := π' (E i)) (L := π' (Ki i))
    (L' := π' (K (-single i 1))) (by rw [← map_pow, hM, smul_zero]) (hc _ _) (hc _ _) (hc _ _)
    hL hL' hd
  rw [show simpleQuasiR i π π' M = RankOneQExponential.qexp c M (π (E i) * π' (F i)) from
      Finset.sum_congr rfl fun n _ => by rw [(hc _ _).mul_pow, map_pow, map_pow],
    comulPair_E, ← key, add_comm (π' (E i))]

include hq hji hr in
/-- `T_i` of the monomials in the conjugate of the comultiplication of `E j`. -/
lemma comulCoeff_smul_eq {m : ℕ} (hm : m ≤ r) :
    ((qFactorial (q ^ D.d i) r)⁻¹ * comulCoeff D q i r r (r - m)) •
        (posHom D q (iterComm D q i j (r - m)) ⊗ₜ[k]
          (E i ^ m * K (single i ((r - m : ℕ) : ℤ) + single j 1))) =
      ((-1) ^ m * qp D q i ((r : ℤ) * m + m - m * m) * quasiRCoefficient (q ^ D.d i) m) •
        (braidEquiv D hq i (posHom D q (Pos.rev D q (iterComm D q i j m))) ⊗ₜ[k]
          braidEquiv D hq i (F i ^ m * K (single j 1))) := by
  set U := QuantumGroup D.rootLattice q
  have hKE : ∀ s : ℕ, (K (-single i 1) * E i : U) ^ s =
      qp D q i (-((s : ℤ) * (s + 1))) • (E i ^ s * K (single i (-(s : ℤ)))) := fun s => by
    induction s with
    | zero => simp
    | succ s ih =>
      have h1 : (K (single i (-(s : ℤ))) : U) * (K (-single i 1) * E i) =
          qp D q i (-2 * ((s : ℤ) + 1)) • (E i * K (single i (-((s + 1 : ℕ) : ℤ)))) := by
        rw [← mul_assoc, K_mul_K, ← single_neg, ← single_add, K_mul_E_self]
        congr 2 <;> push_cast <;> ring_nf
      rw [pow_succ, ih, smul_mul_assoc, mul_assoc, h1, mul_smul_comm, smul_smul, ← qp_add,
        ← mul_assoc, ← pow_succ]
      congr 2
      push_cast
      ring
  have hTF : braidEquiv D hq i (F i ^ m * K (single j 1)) =
      ((-1) ^ m * qp D q i (-((m : ℤ) * (m + 1)))) •
        (E i ^ m * K (single i ((r - m : ℕ) : ℤ) + single j 1)) := by
    rw [map_mul, map_pow, braidEquiv_F, braidF_self, braidEquiv_K, reflection_single_of_a hr,
      ← neg_one_smul k, smul_pow, hKE, smul_smul, smul_mul_assoc, mul_assoc, K_mul_K, ← add_assoc,
      ← single_add,
      Nat.cast_sub hm, neg_add_eq_sub, mul_comm]
  have hcoef : comulCoeff D q i r r (r - m) = qp D q i ((r : ℤ) * m + m - m * m) *
      qp D q i (-((m : ℤ) * (m + 1))) * quasiRCoefficient (q ^ D.d i) m *
      ∏ u ∈ Finset.range m, (qNat (q ^ D.d i) (r - u) * qNat (q ^ D.d i) (u + 1)) := by
    clear hTF hKE
    have hP : ∀ s ≤ r, ∏ u ∈ Finset.Ico (r - s) r, (1 - qp D q i (2 * ((u : ℤ) - r))) =
        qp D q i (-((s : ℤ) * s)) * quasiRCoefficient (q ^ D.d i) s *
          (qFactorial (q ^ D.d i) s * qFactorial (q ^ D.d i) s) := fun s hs => by
      induction s with
      | zero => simp [qFactorial_zero, quasiRCoefficient]
      | succ s ih =>
        rw [Finset.prod_eq_prod_Ico_succ_bot (by omega), show r - (s + 1) + 1 = r - s by omega,
          ih (by omega), Nat.cast_sub hs, qFactorial_succ]
        have hn := qGap_mul_qNat (D := D) (q := q) i (s + 1)
        have hf : 1 - qp D q i (2 * (((r : ℤ) - ((s + 1 : ℕ) : ℤ)) - r)) =
            qp D q i (-((s + 1 : ℕ) : ℤ)) * (qGap D q i * qNat (q ^ D.d i) (s + 1)) := by
          rw [hn, mul_sub (qp D q i _), ← qp_add, ← qp_add, neg_add_cancel, qp_zero]
          congr 2
          ring
        have he : qp D q i (-(((s + 1 : ℕ) : ℤ) * (s + 1 : ℕ))) * qp D q i (s : ℤ) =
            qp D q i (-((s + 1 : ℕ) : ℤ)) * qp D q i (-((s : ℤ) * s)) := by
          rw [← qp_add, ← qp_add]; congr 1; push_cast; ring
        rw [hf]
        linear_combination -(qp D q i (-(((s + 1 : ℕ) : ℤ) * (s + 1 : ℕ))) *
          qFactorial (q ^ D.d i) s * qFactorial (q ^ D.d i) s * qNat (q ^ D.d i) (s + 1)) *
          quasiRCoefficient_succ hq (i := i) s - (qGap D q i * quasiRCoefficient (q ^ D.d i) s *
          qFactorial (q ^ D.d i) s * qFactorial (q ^ D.d i) s * qNat (q ^ D.d i) (s + 1)) * he
    have hdesc : ∀ s ≤ r, (∏ u ∈ Finset.range s, qNat (q ^ D.d i) (r - u)) *
        qFactorial (q ^ D.d i) (r - s) = qFactorial (q ^ D.d i) r := fun s hs => by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [← ih (by omega), Finset.prod_range_succ, show r - s = r - (s + 1) + 1 by omega,
          qFactorial_succ]
        ring
    have hfac : ∏ u ∈ Finset.range m, qNat (q ^ D.d i) (u + 1) = qFactorial (q ^ D.d i) m := by
      simp [qFactorial, ← qInt_natCast]
    have hb := qBinom_mul_qFactorial (q ^ D.d i) (r - m) m
    rw [Nat.sub_add_cancel hm] at hb
    rw [comulCoeff, hP m hm, Finset.prod_mul_distrib, hfac, Nat.cast_sub hm]
    have hd := hdesc m hm
    rw [show qp D q i ((r : ℤ) * m + m - m * m) * qp D q i (-((m : ℤ) * (m + 1))) =
        qp D q i (((r : ℤ) - m) * ((r : ℤ) - ((r : ℤ) - m))) * qp D q i (-((m : ℤ) * m)) by
      rw [← qp_add, ← qp_add]; congr 1; ring]
    have hne := qFactorial_qi_ne_zero (D := D) hq i (r - m)
    have hbm : qBinom (q ^ D.d i) r (r - m) * qFactorial (q ^ D.d i) m =
        ∏ u ∈ Finset.range m, qNat (q ^ D.d i) (r - u) :=
      mul_right_cancel₀ hne (by linear_combination hb - hd)
    linear_combination (qp D q i (((r : ℤ) - m) * ((r : ℤ) - ((r : ℤ) - m))) *
      qp D q i (-((m : ℤ) * m)) * quasiRCoefficient (q ^ D.d i) m *
      qFactorial (q ^ D.d i) m) * hbm
  rw [hTF, show braidEquiv D hq i (posHom D q (Pos.rev D q (iterComm D q i j m))) =
      braidHom D hq i (posHom D q (Pos.rev D q (iterComm D q i j m))) from rfl,
    braidHom_posHom_rev_iterComm hq hji hr hm, tmul_smul, ← smul_tmul', smul_smul, smul_smul,
    hcoef]
  congr 1
  have hsign : ((-1 : k) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination -((qFactorial (q ^ D.d i) r)⁻¹ * qp D q i ((r : ℤ) * m + m - m * m) *
    qp D q i (-((m : ℤ) * (m + 1))) * quasiRCoefficient (q ^ D.d i) m *
    ∏ u ∈ Finset.range m, (qNat (q ^ D.d i) (r - u) * qNat (q ^ D.d i) (u + 1))) * hsign

variable (i) in
/-- The inverse of `T_i`, as an endomorphism. -/
abbrev braidSymmHom : QuantumGroup D.rootLattice q →ₐ[k] QuantumGroup D.rootLattice q :=
  (braidEquiv D hq i).symm.toAlgHom

include hji hr in
/-- The q-exponential on `E j`. -/
lemma simpleQuasiR_mul_E_of_ne (hM' : π' (F i ^ M) = 0) :
    simpleQuasiR i π π' M * comulPair π π' hc (E j) =
      comulPair (π.comp (braidSymmHom hq i)) (π'.comp (braidSymmHom hq i))
        (commute_comp hc _ _)
        (braidEquiv D hq i (E j)) * simpleQuasiR i π π' M := by
  set T := braidEquiv D hq i
  set x : ℕ → QuantumGroup D.rootLattice q := fun t => posHom D q (iterComm D q i j t)
  set y : ℕ → QuantumGroup D.rootLattice q :=
    fun m => posHom D q (Pos.rev D q (iterComm D q i j m)) with hy
  set C := quasiRCoefficient (q ^ D.d i) with hC
  set b : ℕ → k := fun m => (-1) ^ m * qp D q i ((r : ℤ) * m + m - m * m) * C m with hb
  have hroot : D.rootLattice.root j = single j 1 := rfl
  have hTx : T (E j) = (qFactorial (q ^ D.d i) r)⁻¹ • x r :=
    (braidEquiv_E hq i j).trans (braidE_of_ne hq hji hr)
  have hpair : comulPair (π.comp (braidSymmHom hq i)) (π'.comp (braidSymmHom hq i))
        (commute_comp hc _ _) (T (E j)) =
      π' (E j) + ∑ m ∈ Finset.range (r + 1), b m • (π (y m) * π' (F i ^ m * K (single j 1))) := by
    have h1 : T.symm (x r) = qFactorial (q ^ D.d i) r • E j := by
      rw [AlgEquiv.symm_apply_eq, map_smul, hTx, smul_smul,
        mul_inv_cancel₀ (qFactorial_qi_ne_zero hq i r), one_smul]
    change Algebra.TensorProduct.lift (π.comp (braidSymmHom hq i)) (π'.comp (braidSymmHom hq i))
        (commute_comp hc _ _)
      (comulHom D.rootLattice q (T (E j))) = _
    rw [hTx, map_smul (comulHom D.rootLattice q),
      comulHom_posHom_iterComm hji hr, smul_add, map_add, map_smul,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul, ← map_smul]
    congr 1
    · change π' (T.symm ((qFactorial (q ^ D.d i) r)⁻¹ • x r)) = _
      rw [map_smul, h1, smul_smul, inv_mul_cancel₀ (qFactorial_qi_ne_zero hq i r), one_smul]
    · rw [Finset.smul_sum, map_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      rw [show r + 1 - 1 - m = r - m by omega, show r - (r - m) = m by omega, smul_smul,
        comulCoeff_smul_eq hq hji hr hm', map_smul, Algebra.TensorProduct.lift_tmul]
      congr 2 <;> simp [hy]
  have hEj : simpleQuasiR i π π' M * π' (E j) = π' (E j) * simpleQuasiR i π π' M := by
    simp only [simpleQuasiR, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    refine Finset.sum_congr rfl fun n _ => congrArg _ ?_
    rw [mul_assoc, ← map_mul, ← mul_assoc, ← (hc _ _).eq, mul_assoc, ← map_mul,
      ((Commute.pow_left (show Commute (F i : QuantumGroup D.rootLattice q) (E j) from
        (E_mul_F_of_ne hji).symm) n)).eq]
  have hKF : ∀ n : ℕ, (K (single j 1) : QuantumGroup D.rootLattice q) * F i ^ n =
      qp D q i (r : ℤ) ^ n • (F i ^ n * K (single j 1)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, K_mul_F, mul_smul_comm, smul_smul,
        rootLattice_exponent, ← mul_assoc, pow_succ (qp D q i _), qp_eq]
      congr 4
      have := form_iter (D := D) hr 0
      simp only [Nat.cast_zero, single_zero, zero_add] at this
      rw [this]
      ring
  set f : ℕ → ℕ → A := fun m n =>
    (b m * C n * qp D q i (r : ℤ) ^ n) •
      (π (y m * E i ^ n) * π' (F i ^ (m + n) * K (single j 1))) with hf
  have hL : simpleQuasiR i π π' M * (π (E j) * π' (K (single j 1))) =
      ∑ N ∈ Finset.range M, ∑ m ∈ Finset.range (N + 1), f m (N - m) := by
    simp only [simpleQuasiR, Finset.sum_mul, smul_mul_assoc]
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [mul_assoc, ← mul_assoc (π' (F i ^ N)), ← (hc _ _).eq, mul_assoc, ← map_mul, ← mul_assoc,
      ← map_mul, E_pow_mul_E hji hr, map_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
    simp only [hf, Nat.add_sub_cancel_left, map_smul, smul_mul_assoc, smul_smul]
    congr 1
    have e := quasiRCoefficient_add (q ^ D.d i) (qFactorial_qi_ne_zero hq i) m n
    have h1 : ((q ^ D.d i : kˣ) : k) ^ (m * n) = qp D q i ((m : ℤ) * n) := by
      rw [← qp_one (D := D), qp_pow, one_mul, Nat.cast_mul]
    have h2 : qp D q i ((r : ℤ) * (m + n : ℕ) - m * (((m + n : ℕ) : ℤ) - 1)) *
        qp D q i ((m : ℤ) * n) =
        qp D q i ((r : ℤ) * m + m - m * m) * qp D q i (r : ℤ) ^ n := by
      have h3 : qp D q i (r : ℤ) ^ n = qp D q i ((r : ℤ) * n) := by
        rw [qp, qp, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
      rw [h3, ← qp_add, ← qp_add]
      congr 1
      push_cast
      ring
    rw [h1] at e
    simp only [hb, hC]
    linear_combination ((-1 : k) ^ m * qp D q i ((r : ℤ) * (m + n : ℕ) -
      m * (((m + n : ℕ) : ℤ) - 1))) * e +
      ((-1 : k) ^ m * quasiRCoefficient (q ^ D.d i) m * quasiRCoefficient (q ^ D.d i) n) * h2
  have hR : (∑ m ∈ Finset.range (r + 1), b m • (π (y m) * π' (F i ^ m * K (single j 1)))) *
      simpleQuasiR i π π' M = ∑ m ∈ Finset.range (r + 1), ∑ n ∈ Finset.range M, f m n := by
    rw [simpleQuasiR, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_assoc (π (y m)), ← mul_assoc (π' _), ← (hc _ _).eq, mul_assoc (π (E i ^ n)),
      ← map_mul π', ← mul_assoc (π (y m)), ← map_mul, mul_assoc (F i ^ m), hKF,
      mul_smul_comm, map_smul,
      mul_smul_comm, smul_smul, ← mul_assoc (F i ^ m), ← pow_add]
  have hvan : ∀ m n, M ≤ m + n → f m n = 0 := fun m n h => by
    simp only [hf]
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le h
    rw [hs, map_mul π', pow_add, map_mul π', hM', zero_mul, zero_mul, mul_zero, smul_zero]
  have hvan' : ∀ m n, r < m → f m n = 0 := fun m n h => by
    simp only [hf, hy, iterComm_eq_zero_of_lt hji hr h, map_zero, zero_mul, smul_zero]
  rw [comulPair_E, Ki_eq, hroot, mul_add, hEj, hpair, add_mul, add_comm, hL, hR,
    Finset.sum_range_diag_flip M f]
  congr 1
  calc ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range (M - m), f m n
      = ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, f m n :=
        Finset.sum_congr rfl fun m _ => Finset.sum_subset
          (Finset.range_subset_range.2 (Nat.sub_le M m)) fun n _ hn => hvan m n (by
            have : M - m ≤ n := by simpa using hn
            omega)
    _ = ∑ m ∈ Finset.range (max M (r + 1)), ∑ n ∈ Finset.range M, f m n :=
        Finset.sum_subset (Finset.range_subset_range.2 (le_max_left _ _)) fun m _ hm =>
          Finset.sum_eq_zero fun n _ => hvan m n (by
            have : M ≤ m := by simpa using hm
            omega)
    _ = _ := (Finset.sum_subset (Finset.range_subset_range.2 (le_max_right _ _)) fun m _ hm =>
          Finset.sum_eq_zero fun n _ => hvan' m n (by
            have : r + 1 ≤ m := by simpa using hm
            omega)).symm

omit hji hr

include hM in
/-- The q-exponential intertwines the comultiplication with its conjugate by `T_i`. -/
theorem simpleQuasiR_mul_comulPair (hM' : π' (F i ^ M) = 0)
    (u : QuantumGroup D.rootLattice q) :
    simpleQuasiR i π π' M * comulPair π π' hc u =
      comulPair (π.comp (braidSymmHom hq i)) (π'.comp (braidSymmHom hq i)) (commute_comp hc _ _)
        (braidEquiv D hq i u) * simpleQuasiR i π π' M := by
  set Φ := (comulPair (π.comp (braidSymmHom hq i)) (π'.comp (braidSymmHom hq i))
    (commute_comp hc _ _)).comp (braidEquiv D hq i).toAlgHom
  change simpleQuasiR i π π' M * comulPair π π' hc u = Φ u * simpleQuasiR i π π' M
  have hroot : D.rootLattice.root i = single i 1 := rfl
  set T := braidEquiv D hq i
  -- on all `E j`, for every such pair of representations
  have hE : ∀ (j : I) {ρ ρ' : QuantumGroup D.rootLattice q →ₐ[k] A}
      (hρ : ∀ x y, Commute (ρ x) (ρ' y)), ρ (E i ^ M) = 0 → ρ' (F i ^ M) = 0 →
      simpleQuasiR i ρ ρ' M * comulPair ρ ρ' hρ (E j) =
        comulPair (ρ.comp (braidSymmHom hq i)) (ρ'.comp (braidSymmHom hq i)) (commute_comp hρ _ _)
          (T (E j)) * simpleQuasiR i ρ ρ' M := fun j ρ ρ' hρ h h' => by
    rcases eq_or_ne j i with rfl | hji
    · have hT : T (E j) = -(F j * K (single j 1)) :=
        (braidEquiv_E hq j j).trans (braidE_self j)
      have h1 : T.symm (F j * K (single j 1)) = -E j := by
        rw [AlgEquiv.symm_apply_eq, map_neg, hT, neg_neg]
      have h2 : T.symm (K (single j 1)) = K (-single j 1) := by
        rw [AlgEquiv.symm_apply_eq, braidEquiv_K, map_neg, reflection_single_self, neg_neg]
      rw [simpleQuasiR_mul_E_self hq hρ h]
      congr 1
      rw [hT, show (K (single j 1) : QuantumGroup D.rootLattice q) = Ki j from rfl,
        map_neg, comulPair_F_mul_Ki, Ki_eq, hroot]
      change _ = -(ρ (T.symm _) * ρ' (T.symm _) + ρ' (T.symm _))
      rw [h1, h2, map_neg, map_neg, neg_mul, neg_add, neg_neg, neg_neg]
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, D.a i j = -(r : ℤ) :=
        ⟨(-D.a i j).toNat, by have := D.a_nonpos (Ne.symm hji); omega⟩
      exact simpleQuasiR_mul_E_of_ne hq hji hr hρ h'
  set c : I → kˣ := fun l => Units.mk0 (flipScalar D q i l) (flipScalar_ne_zero i l)
  set τ := rescaleGenerators q D.rootLattice c
  set ω := flipHom D.rootLattice q
  have hTF : ∀ l, T (F l) = (c l : k) • ω (T (E l)) := fun l => by
    rw [show T (F l) = braidF D q i l from braidEquiv_F hq i l, braidF_eq_flipHom hq,
      show T (E l) = braidE D q i l from braidEquiv_E hq i l]
    rfl
  have hTω : ∀ x, T (τ (ω x)) = ω (T x) := AlgHom.congr_fun
    (φ₁ := (T.toAlgHom.comp τ).comp ω) (φ₂ := ω.comp T.toAlgHom) <| algHom_ext
      (fun l => by simp [τ, ω, hTF, smul_smul])
      (fun l => by simp [τ, ω, hTF, flipHom_flipHom])
      fun γ => by simp [τ, ω, T, braidEquiv_K]
  have hS : ∀ x, τ (ω (T.symm x)) = T.symm (ω x) := fun x => T.injective (by simp [hTω])
  have hF : ∀ j, simpleQuasiR i π π' M * comulPair π π' hc (F j) =
      Φ (F j) * simpleQuasiR i π π' M := fun j => by
    have hpow : ∀ n, τ (ω (E i ^ n)) = ((c i)⁻¹ ^ n : kˣ).val • F i ^ n ∧
        τ (ω (F i ^ n)) = ((c i) ^ n : kˣ).val • E i ^ n := fun n => by
      simp [τ, ω, map_pow, smul_pow]
    have e := hE j (ρ := π'.comp (τ.comp ω)) (ρ' := π.comp (τ.comp ω))
      (commute_swap_comp hc _ _)
      (by rw [AlgHom.comp_apply, AlgHom.comp_apply, (hpow M).1, map_smul, hM', smul_zero])
      (by rw [AlgHom.comp_apply, AlgHom.comp_apply, (hpow M).2, map_smul, hM, smul_zero])
    have hL : simpleQuasiR i (π'.comp (τ.comp ω)) (π.comp (τ.comp ω)) M =
        simpleQuasiR i π π' M := by
      refine Finset.sum_congr rfl fun n _ => congrArg _ ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
        (hpow n).1, (hpow n).2, map_smul, map_smul, smul_mul_smul_comm, ← Units.val_mul, ← mul_pow,
        inv_mul_cancel, one_pow, Units.val_one, one_smul, (hc _ _).eq]
    have hl : comulPair (π'.comp (τ.comp ω)) (π.comp (τ.comp ω)) (commute_swap_comp hc _ _) (E j) =
        ((c j)⁻¹ : kˣ).val • comulPair π π' hc (F j) := by
      simp [τ, ω, Ki_eq, (hc _ _).eq, add_comm]
    have hr : comulPair ((π'.comp (τ.comp ω)).comp (braidSymmHom hq i))
        ((π.comp (τ.comp ω)).comp (braidSymmHom hq i))
        (commute_comp (commute_swap_comp hc _ _) _ _) (T (E j)) =
          ((c j)⁻¹ : kˣ).val • Φ (F j) := by
      have e1 : Φ (F j) = (c j : k) • comulPair (π.comp (braidSymmHom hq i))
          (π'.comp (braidSymmHom hq i)) (commute_comp hc _ _) (ω (T (E j))) := by
        change comulPair (π.comp (braidSymmHom hq i)) (π'.comp (braidSymmHom hq i))
          (commute_comp hc _ _) (T (F j)) = _
        rw [hTF, map_smul]
      rw [e1, smul_smul, Units.inv_mul, one_smul, comulPair_flipHom]
      congr 2 <;> exact AlgHom.ext fun x => congrArg _ (hS x)
    rw [hl, hr, hL, mul_smul_comm, smul_mul_assoc] at e
    exact smul_right_injective A (Units.ne_zero _) e
  have hK : ∀ γ, simpleQuasiR i π π' M * comulPair π π' hc (K γ) =
      Φ (K γ) * simpleQuasiR i π π' M := fun γ => by
    rw [comulPair_K, simpleQuasiR_mul_K hc]
    congr 1
    change _ = comulPair (π.comp (braidSymmHom hq i)) (π'.comp (braidSymmHom hq i))
      (commute_comp hc _ _) (T (K γ))
    rw [show T (K γ) = K (D.rootLattice.reflection i γ) from braidEquiv_K hq i γ, comulPair_K,
      AlgHom.comp_apply, AlgHom.comp_apply,
      show braidSymmHom hq i (K (D.rootLattice.reflection i γ)) = K γ from
        T.injective (by simp [T, braidEquiv_K])]
  induction (adjoin_generators (R := D.rootLattice) (q := q)).ge (Algebra.mem_top (x := u))
    using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨γ, rfl⟩
    exacts [hE j hc hM hM', hF j, hK γ]
  | algebraMap a => rw [AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
  | add a b _ _ ha hb => rw [map_add, map_add, mul_add, add_mul, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]

end Step

end Canon.QuantumGroup

end
