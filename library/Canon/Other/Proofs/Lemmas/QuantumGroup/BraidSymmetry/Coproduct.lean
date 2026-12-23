import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Kernel
import Canon.Other.Proofs.QuantumGroup.Hopf

/-!
# The comultiplication of iterated q-commutators

The comultiplication followed by two representations with commuting images, the comultiplication
of the iterated q-commutators of `θ i` with `θ j`, and a power of `E i` moved past `E j`.
-/

noncomputable section

open Finsupp TensorProduct

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {A : Type*} [Ring A] [Algebra k A]

section Pair

variable {X : Type*} [AddCommGroup X] {R : RootDatum D X}

/-- The comultiplication followed by two representations with commuting images. -/
def comulPair (π π' : QuantumGroup R q →ₐ[k] A) (hc : ∀ x y, Commute (π x) (π' y)) :
    QuantumGroup R q →ₐ[k] A :=
  (Algebra.TensorProduct.lift π π' hc).comp (comulHom R q)

variable {π π' : QuantumGroup R q →ₐ[k] A} (hc : ∀ x y, Commute (π x) (π' y))

@[simp] lemma comulPair_E (i : I) :
    comulPair π π' hc (E i) = π (E i) * π' (Ki i) + π' (E i) := by
  simp [comulPair, comulHom_E]

@[simp] lemma comulPair_F (i : I) :
    comulPair π π' hc (F i) = π (F i) + π (K (-R.root i)) * π' (F i) := by
  simp [comulPair, comulHom_F]

@[simp] lemma comulPair_K (γ : X) : comulPair π π' hc (K γ) = π (K γ) * π' (K γ) := by
  simp [comulPair, comulHom_K]

include hc in
lemma commute_comp (f g : QuantumGroup R q →ₐ[k] QuantumGroup R q) :
    ∀ x y, Commute (π.comp f x) (π'.comp g y) :=
  fun _ _ => hc _ _

lemma commute_swap_comp {π π' : QuantumGroup R q →ₐ[k] A} (hc : ∀ x y, Commute (π x) (π' y))
    (f g : QuantumGroup R q →ₐ[k] QuantumGroup R q) :
    ∀ x y, Commute (π'.comp g x) (π.comp f y) :=
  fun _ _ => (hc _ _).symm

/-- The exchange of the `E i` and the `F i` reverses the comultiplication. -/
lemma comulPair_flipHom (x : QuantumGroup R q) :
    comulPair π π' hc (flipHom R q x) = comulPair (π'.comp (flipHom R q)) (π.comp (flipHom R q))
      (commute_swap_comp hc _ _) x := by
  refine AlgHom.congr_fun (φ₁ := (comulPair π π' hc).comp (flipHom R q))
    (algHom_ext (fun i => ?_) (fun i => ?_) fun γ => ?_) x <;>
    simp [Ki_eq, (hc _ _).eq, add_comm]

lemma comulPair_F_mul_Ki (i : I) :
    comulPair π π' hc (F i * Ki i) = π (F i * Ki i) * π' (Ki i) + π' (F i * Ki i) := by
  rw [Ki_eq, map_mul, comulPair_F, comulPair_K, add_mul, ((hc _ _).symm).mul_mul_mul_comm,
    ← map_mul, ← map_mul, K_neg_mul_K, map_one, one_mul, ← mul_assoc, ← map_mul]

variable (R q) in
/-- The automorphism `E i ↦ c i • E i`, `F i ↦ (c i)⁻¹ • F i` fixing the `K γ`. -/
def rescaleGenerators (c : I → kˣ) : QuantumGroup R q →ₐ[k] QuantumGroup R q :=
  lift (fun i => (c i : k) • E i) (fun i => ((c i)⁻¹ : kˣ).val • F i) K fun a b h => by
    cases h with
    | K_zero => exact K_zero
    | K_add γ δ => exact K_mul_K γ δ
    | K_mul_E γ i => rw [mul_smul_comm, K_mul_E, smul_mul_assoc, smul_comm]
    | K_mul_F γ i => rw [mul_smul_comm, K_mul_F, smul_mul_assoc, smul_comm]
    | E_mul_F_self i =>
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, inv_mul_cancel,
        mul_inv_cancel, Units.val_one, one_smul]
      exact E_mul_F_self i
    | E_mul_F_ne i j h =>
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, E_mul_F_of_ne h, mul_comm]
    | serre_E i j h => rw [D.quantumSerre_smul_family, quantumSerre_E h, smul_zero]
    | serre_F i j h => rw [D.quantumSerre_smul_family, quantumSerre_F h, smul_zero]

@[simp] lemma rescaleGenerators_E (c : I → kˣ) (i : I) :
    rescaleGenerators q R c (E i) = (c i : k) • E i := lift_E _ _ _ _ i

@[simp] lemma rescaleGenerators_F (c : I → kˣ) (i : I) :
    rescaleGenerators q R c (F i) = ((c i)⁻¹ : kˣ).val • F i := lift_F _ _ _ _ i

@[simp] lemma rescaleGenerators_K (c : I → kˣ) (γ : X) :
    rescaleGenerators q R c (K γ) = K γ := lift_K _ _ _ _ γ

end Pair

/-- The coefficient of `x ^ n ⊗ y ^ n` in the q-exponential. -/
def quasiRCoefficient (p : kˣ) (n : ℕ) : k :=
  (p : k) ^ (n * (n + 1) / 2) * (1 - ((p ^ 2)⁻¹ : kˣ)) ^ n * (qFactorial p n)⁻¹

lemma quasiRCoefficient_add (p : kˣ) (hp : ∀ n, qFactorial p n ≠ (0 : k)) (m n : ℕ) :
    quasiRCoefficient p (m + n) * qBinom p (m + n) m =
      (p : k) ^ (m * n) * quasiRCoefficient p m * quasiRCoefficient p n := by
  have hexp : (m + n) * (m + n + 1) / 2 = m * (m + 1) / 2 + n * (n + 1) / 2 + m * n := by
    obtain ⟨a, ha⟩ := Nat.even_mul_succ_self m
    obtain ⟨b, hb⟩ := Nat.even_mul_succ_self n
    have : (m + n) * (m + n + 1) = m * (m + 1) + n * (n + 1) + 2 * (m * n) := by ring
    omega
  have h1 := qBinom_mul_qFactorial p m n
  have h2 := hp m
  have h3 := hp n
  have h4 := hp (m + n)
  simp only [quasiRCoefficient, hexp, pow_add]
  field_simp
  linear_combination ((1 - (((p ^ 2)⁻¹ : kˣ) : k)) ^ m * (1 - (((p ^ 2)⁻¹ : kˣ) : k)) ^ n) * h1

lemma qp_pow (i : I) (m : ℤ) (n : ℕ) : qp D q i m ^ n = qp D q i (m * n) := by
  rw [qp, qp, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]

lemma qp_one (i : I) : qp D q i 1 = ((q ^ D.d i : kˣ) : k) := by simp [qp]

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) {i j : I} (hji : j ≠ i) {r : ℕ}
  (hr : D.a i j = -(r : ℤ))

include hq in
lemma quasiRCoefficient_succ (n : ℕ) :
    quasiRCoefficient (q ^ D.d i) (n + 1) * qNat (q ^ D.d i) (n + 1) =
      qp D q i n * qGap D q i * quasiRCoefficient (q ^ D.d i) n := by
  have hexp : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
    have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    omega
  have e : ((q ^ D.d i : kˣ) : k) ^ (n + 1) * (1 - ((((q ^ D.d i) ^ 2)⁻¹ : kˣ) : k)) =
      qp D q i n * qGap D q i := by
    have e2 : ((((q ^ D.d i) ^ 2)⁻¹ : kˣ) : k) = qp D q i (-2) := by
      rw [qp, zpow_neg, zpow_ofNat]
    have e3 : qGap D q i = qp D q i 1 - qp D q i (-1) := by simp [qGap, qp]
    rw [e2, e3, ← qp_one (D := D), qp_pow, mul_sub, mul_sub, mul_one, ← qp_add, ← qp_add,
      ← qp_add]
    push_cast
    ring_nf
  have h1 := qFactorial_qi_ne_zero (D := D) hq i n
  have h2 := qNat_qi_ne_zero (D := D) hq i n.succ_ne_zero
  simp only [quasiRCoefficient, hexp, pow_add _ (n * (n + 1) / 2), pow_succ _ n, qFactorial_succ]
  rw [pow_succ _ n] at e
  field_simp
  linear_combination ((1 - ((((q ^ D.d i) ^ 2)⁻¹ : kˣ) : k)) ^ n) * e

variable (D q) in
/-- The coefficient of `x t ⊗ E ^ (n - t) K` in the comultiplication of `x n`. -/
def comulCoeff (i : I) (r n t : ℕ) : k :=
  qp D q i ((t : ℤ) * ((n : ℤ) - t)) * qBinom (q ^ D.d i) n t *
    ∏ u ∈ Finset.Ico t n, (1 - qp D q i (2 * ((u : ℤ) - r)))

lemma comulCoeff_eq_zero {n t : ℕ} (h : n < t) : comulCoeff D q i r n t = 0 := by
  simp [comulCoeff, qBinom_eq_zero_of_lt _ h]

lemma comulCoeff_zero_succ (n : ℕ) : comulCoeff D q i r (n + 1) 0 =
    (1 - qp D q i (2 * ((n : ℤ) - r))) * comulCoeff D q i r n 0 := by
  simp [comulCoeff, Finset.prod_range_succ, mul_comm]

lemma comulCoeff_succ_succ {n t : ℕ} (h : t ≤ n) : comulCoeff D q i r (n + 1) (t + 1) =
    qp D q i (2 * ((n : ℤ) - t)) * comulCoeff D q i r n t +
      (1 - qp D q i (2 * ((n : ℤ) + (t + 1 : ℕ) - r))) * comulCoeff D q i r n (t + 1) := by
  rcases h.eq_or_lt with rfl | h
  · simp [comulCoeff, qBinom_eq_zero_of_lt]
  simp only [comulCoeff, Finset.prod_Ico_succ_top (show t + 1 ≤ n by omega),
    Finset.prod_eq_prod_Ico_succ_bot h]
  set P := ∏ u ∈ Finset.Ico (t + 1) n, (1 - qp D q i (2 * ((u : ℤ) - r)))
  set B := qBinom (q ^ D.d i) (n + 1) (t + 1)
  have h1 : B = qp D q i ((t : ℤ) + 1) * qBinom (q ^ D.d i) n (t + 1) +
      qp D q i ((t : ℤ) - n) * qBinom (q ^ D.d i) n t := qBinom_succ_succ (q ^ D.d i) n t
  have h2 : B = qp D q i (-((t : ℤ) + 1)) * qBinom (q ^ D.d i) n (t + 1) +
      qp D q i ((n : ℤ) - t) * qBinom (q ^ D.d i) n t := qBinom_succ_succ' (q ^ D.d i) n t
  set e : ℤ := ((t + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - (t + 1 : ℕ)) with he
  set e' : ℤ := ((t + 1 : ℕ) : ℤ) * ((n : ℤ) - (t + 1 : ℕ)) with he'
  set f : ℤ := (t : ℤ) * ((n : ℤ) - t)
  have a1 : qp D q i e * qp D q i (-((t : ℤ) + 1)) = qp D q i e' := by
    rw [← qp_add, he, he']; congr 1; push_cast; ring
  have a2 : qp D q i e * qp D q i ((n : ℤ) - t) = qp D q i (2 * ((n : ℤ) - t)) * qp D q i f := by
    rw [← qp_add, ← qp_add, he]; congr 1; push_cast; ring
  have a3 : qp D q i e * qp D q i (2 * ((n : ℤ) - r)) * qp D q i ((t : ℤ) + 1) =
      qp D q i (2 * ((n : ℤ) + (t + 1 : ℕ) - r)) * qp D q i e' := by
    rw [← qp_add, ← qp_add, ← qp_add, he, he']; congr 1; push_cast; ring
  have a4 : qp D q i e * qp D q i (2 * ((n : ℤ) - r)) * qp D q i ((t : ℤ) - n) =
      qp D q i (2 * ((n : ℤ) - t)) * qp D q i f * qp D q i (2 * ((t : ℤ) - r)) := by
    rw [← qp_add, ← qp_add, ← qp_add, ← qp_add, he]; congr 1; push_cast; ring
  linear_combination qp D q i e * P * h2 - qp D q i e * qp D q i (2 * ((n : ℤ) - r)) * P * h1 +
    P * qBinom (q ^ D.d i) n (t + 1) * a1 + P * qBinom (q ^ D.d i) n t * a2 -
    P * qBinom (q ^ D.d i) n (t + 1) * a3 - P * qBinom (q ^ D.d i) n t * a4

include hji hr

/-- The comultiplication of an iterated q-commutator. -/
lemma comulHom_posHom_iterComm (n : ℕ) :
    comulHom D.rootLattice q (posHom D q (iterComm D q i j n)) =
      (1 : QuantumGroup D.rootLattice q) ⊗ₜ[k] posHom D q (iterComm D q i j n) +
      ∑ t ∈ Finset.range (n + 1), comulCoeff D q i r n t •
        (posHom D q (iterComm D q i j t) ⊗ₜ[k]
          (E i ^ (n - t) * K (single i (t : ℤ) + single j 1))) := by
  have hroot : ∀ l : I, D.rootLattice.root l = single l 1 := fun _ => rfl
  induction n with
  | zero => simp [comulCoeff, comulHom_E, Ki_eq, hroot, add_comm]
  | succ n ih =>
    set U := QuantumGroup D.rootLattice q
    set x : ℕ → U := fun t => posHom D q (iterComm D q i j t) with hx
    have hx1 : ∀ t : ℕ, x (t + 1) = E i * x t - qp D q i (2 * t - r) • (x t * E i) := fun t => by
      simp only [hx, iterComm_succ hji hr, map_sub, map_smul, map_mul, posHom_theta]
    have hK : (K (single i 1) : U) * x n = qp D q i (2 * n - r) • (x n * K (single i 1)) := by
      simp only [hx]
      rw [K_mul_posHom, twist_iterComm hji hr, map_smul, smul_mul_assoc]
    have hKE : ∀ s : ℕ, (K (single i 1) : U) * E i ^ s =
        qp D q i (2 * s) • (E i ^ s * K (single i 1)) := fun s => by
      induction s with
      | zero => simp
      | succ s ihs =>
        rw [pow_succ, ← mul_assoc, ihs, smul_mul_assoc, mul_assoc, K_mul_E_self, mul_smul_comm,
          smul_smul, ← qp_add, mul_assoc]
        congr 2
    have hk : ∀ t : ℕ, (K (single i (t : ℤ) + single j 1) : U) * E i =
        qp D q i (2 * t - r) • (E i * K (single i (t : ℤ) + single j 1)) := fun t => by
      rw [K_mul_E, rootLattice_exponent, form_iter hr, ← qp_eq]
    set S : ℕ → U ⊗[k] U := fun t =>
      x t ⊗ₜ[k] (E i ^ (n + 1 - t) * K (single i (t : ℤ) + single j 1)) with hS
    have hterm : ∀ t ∈ Finset.range (n + 1),
        ((E i : U) ⊗ₜ[k] K (single i 1) + 1 ⊗ₜ[k] E i) *
            (x t ⊗ₜ[k] (E i ^ (n - t) * K (single i (t : ℤ) + single j 1))) -
          qp D q i (2 * n - r) •
            ((x t ⊗ₜ[k] (E i ^ (n - t) * K (single i (t : ℤ) + single j 1))) *
              ((E i : U) ⊗ₜ[k] K (single i 1) + 1 ⊗ₜ[k] E i)) =
        qp D q i (2 * ((n : ℤ) - t)) • S (t + 1) +
          (1 - qp D q i (2 * ((n : ℤ) + t - r))) • S t := fun t ht => by
      have htn : t ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
      have e1 : (K (single i 1) : U) * (E i ^ (n - t) * K (single i (t : ℤ) + single j 1)) =
          qp D q i (2 * ((n : ℤ) - t)) •
            (E i ^ (n - t) * K (single i ((t + 1 : ℕ) : ℤ) + single j 1)) := by
        rw [← mul_assoc, hKE, smul_mul_assoc, mul_assoc, K_mul_K, Nat.cast_sub htn,
          Nat.cast_succ, single_add]
        abel_nf
      have e2 : (E i ^ (n - t) * K (single i (t : ℤ) + single j 1) : U) * K (single i 1) =
          E i ^ (n - t) * K (single i ((t + 1 : ℕ) : ℤ) + single j 1) := by
        rw [mul_assoc, K_mul_K, Nat.cast_succ, single_add]
        abel_nf
      have e3 : (E i ^ (n - t) * K (single i (t : ℤ) + single j 1) : U) * E i =
          qp D q i (2 * t - r) • (E i ^ (n + 1 - t) * K (single i (t : ℤ) + single j 1)) := by
        rw [mul_assoc, hk, mul_smul_comm, ← mul_assoc, ← pow_succ,
          show n - t + 1 = n + 1 - t by omega]
      have e4 : (E i : U) * (E i ^ (n - t) * K (single i (t : ℤ) + single j 1)) =
          E i ^ (n + 1 - t) * K (single i (t : ℤ) + single j 1) := by
        rw [← mul_assoc, ← pow_succ', show n - t + 1 = n + 1 - t by omega]
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, e1, e2,
        e3, e4, tmul_smul, smul_add, smul_smul, hS, hx1, Nat.add_sub_add_right, sub_tmul,
        smul_tmul', smul_sub, sub_smul, one_smul]
      rw [show 2 * ((n : ℤ) + t - r) = (2 * (n : ℤ) - r) + (2 * t - r) by ring, qp_add,
        show 2 * (n : ℤ) - r = 2 * ((n : ℤ) - t) + (2 * t - r) by ring, qp_add]
      module
    have hone : ((E i : U) ⊗ₜ[k] K (single i 1) + 1 ⊗ₜ[k] E i) * ((1 : U) ⊗ₜ[k] x n) -
        qp D q i (2 * n - r) •
          (((1 : U) ⊗ₜ[k] x n) * ((E i : U) ⊗ₜ[k] K (single i 1) + 1 ⊗ₜ[k] E i)) =
        (1 : U) ⊗ₜ[k] x (n + 1) := by
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, hK,
        tmul_smul, smul_add, hx1, tmul_sub]
      module
    have hsum : (∑ t ∈ Finset.range (n + 1), comulCoeff D q i r n t •
          (qp D q i (2 * ((n : ℤ) - t)) • S (t + 1) +
            (1 - qp D q i (2 * ((n : ℤ) + t - r))) • S t)) =
        ∑ t ∈ Finset.range (n + 1 + 1), comulCoeff D q i r (n + 1) t • S t := by
      have hlast : comulCoeff D q i r n (n + 1) = 0 := comulCoeff_eq_zero (Nat.lt_succ_self n)
      have hB := Finset.sum_range_succ' (fun t : ℕ => ((1 - qp D q i (2 * ((n : ℤ) + t - r))) *
        comulCoeff D q i r n t) • S t) (n + 1)
      rw [Finset.sum_range_succ, hlast, mul_zero, zero_smul, add_zero] at hB
      simp only [smul_add, smul_smul, Finset.sum_add_distrib,
        mul_comm (comulCoeff D q i r n _)]
      rw [hB, ← add_assoc,
        ← Finset.sum_add_distrib,
        Finset.sum_range_succ' (fun t : ℕ => comulCoeff D q i r (n + 1) t • S t)]
      congr 1
      · refine Finset.sum_congr rfl fun t ht => ?_
        rw [← add_smul, comulCoeff_succ_succ (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)),
          ]
      · simp [comulCoeff_zero_succ]
    have hxn : x (n + 1) = posHom D q (iterComm D q i j (n + 1)) := rfl
    rw [← hxn, hx1, map_sub, map_smul, map_mul, map_mul, comulHom_E, ih, Ki_eq, hroot, ← hx1,
      mul_add, add_mul ((1 : U) ⊗ₜ[k] _), smul_add, add_sub_add_comm]
    change _ - qp D q i (2 * n - r) • (((1 : U) ⊗ₜ[k] x n) * _) + _ = _
    rw [hone]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib,
      mul_smul_comm, smul_mul_assoc, smul_comm _ (comulCoeff D q i r n _), ← smul_sub]
    rw [Finset.sum_congr rfl fun t ht => by rw [hterm t ht]]
    exact hsum

/-- A power of `E i` past `E j`, in the reversed iterated q-commutators. -/
lemma E_pow_mul_E (N : ℕ) : (E i ^ N * E j : QuantumGroup D.rootLattice q) =
    ∑ m ∈ Finset.range (N + 1),
      ((-1) ^ m * qp D q i ((r : ℤ) * N - m * ((N : ℤ) - 1)) * qBinom (q ^ D.d i) N m) •
        (posHom D q (Pos.rev D q (iterComm D q i j m)) * E i ^ (N - m)) := by
  set y : ℕ → QuantumGroup D.rootLattice q :=
    fun m => posHom D q (Pos.rev D q (iterComm D q i j m)) with hy
  have hy1 : ∀ m : ℕ, E i * y m =
      qp D q i ((r : ℤ) - 2 * m) • (y m * E i) - qp D q i ((r : ℤ) - 2 * m) • y (m + 1) :=
    fun m => by
    simp only [hy, iterComm_succ hji hr, map_sub, map_smul, Pos.rev_mul, Pos.rev_theta, map_mul,
      posHom_theta, smul_sub, smul_smul, ← qp_add]
    rw [show (r : ℤ) - 2 * m + (2 * m - r) = 0 by ring, qp_zero, one_smul, sub_sub_cancel]
  induction N with
  | zero => simp
  | succ N ih =>
    set e : ℕ → ℕ → k := fun N m =>
      (-1) ^ m * qp D q i ((r : ℤ) * N - m * ((N : ℤ) - 1)) * qBinom (q ^ D.d i) N m with he
    set T : ℕ → QuantumGroup D.rootLattice q := fun m => y m * E i ^ (N + 1 - m) with hT
    have hterm : ∀ m ∈ Finset.range (N + 1), (E i : QuantumGroup D.rootLattice q) *
        (e N m • (y m * E i ^ (N - m))) =
          (qp D q i ((r : ℤ) - 2 * m) * e N m) • T m -
            (qp D q i ((r : ℤ) - 2 * m) * e N m) • T (m + 1) := fun m hm => by
      simp only [hT, Nat.add_sub_add_right, mul_smul_comm, ← mul_assoc, hy1, sub_mul,
        smul_mul_assoc, smul_sub, smul_smul, mul_comm (e N m)]
      rw [mul_assoc (y m), ← pow_succ',
        show N - m + 1 = N + 1 - m by have := Finset.mem_range.1 hm; omega]
    have hlast : e N (N + 1) = 0 := by simp [he, qBinom_eq_zero_of_lt]
    have hrec : ∀ m, e (N + 1) (m + 1) =
        qp D q i ((r : ℤ) - 2 * (m + 1 : ℕ)) * e N (m + 1) -
          qp D q i ((r : ℤ) - 2 * m) * e N m := fun m => by
      have h2 : qBinom (q ^ D.d i) (N + 1) (m + 1) =
          qp D q i (-((m : ℤ) + 1)) * qBinom (q ^ D.d i) N (m + 1) +
            qp D q i ((N : ℤ) - m) * qBinom (q ^ D.d i) N m := qBinom_succ_succ' (q ^ D.d i) N m
      set a : ℤ := (r : ℤ) * (N + 1 : ℕ) - (m + 1 : ℕ) * (((N + 1 : ℕ) : ℤ) - 1) with ha
      have a1 : qp D q i a * qp D q i (-((m : ℤ) + 1)) = qp D q i ((r : ℤ) - 2 * (m + 1 : ℕ)) *
          qp D q i ((r : ℤ) * N - (m + 1 : ℕ) * ((N : ℤ) - 1)) := by
        rw [← qp_add, ← qp_add, ha]; congr 1; push_cast; ring
      have a2 : qp D q i a * qp D q i ((N : ℤ) - m) = qp D q i ((r : ℤ) - 2 * m) *
          qp D q i ((r : ℤ) * N - m * ((N : ℤ) - 1)) := by
        rw [← qp_add, ← qp_add, ha]; congr 1; push_cast; ring
      simp only [he, pow_succ]
      linear_combination -((-1 : k) ^ m * qp D q i a) * h2 -
        ((-1 : k) ^ m * qBinom (q ^ D.d i) N (m + 1)) * a1 -
        ((-1 : k) ^ m * qBinom (q ^ D.d i) N m) * a2
    rw [pow_succ', mul_assoc, ih, Finset.mul_sum]
    change ∑ m ∈ Finset.range (N + 1), (E i : QuantumGroup D.rootLattice q) *
      (e N m • (y m * E i ^ (N - m))) = ∑ m ∈ Finset.range (N + 1 + 1), e (N + 1) m • T m
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hB := Finset.sum_range_succ'
      (fun m : ℕ => (qp D q i ((r : ℤ) - 2 * m) * e N m) • T m) (N + 1)
    rw [Finset.sum_range_succ, hlast, mul_zero, zero_smul, add_zero] at hB
    rw [hB, Finset.sum_range_succ' (fun m : ℕ => e (N + 1) m • T m), add_sub_right_comm,
      ← Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun m _ => by rw [← sub_smul, hrec]
    · congr 1
      simp [he, ← qp_add, mul_add]
      ring_nf

omit hji hr

end Canon.QuantumGroup

end
