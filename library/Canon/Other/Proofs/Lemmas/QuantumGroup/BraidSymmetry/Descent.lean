import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.RankTwo
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Nondegenerate
import Canon.Other.Proofs.QuantumGroup.PBW

/-!
# Jantzen's symmetries as automorphisms of a quantum group

The formulas for `T_i` on the generators respect the defining relations of the quantum group of
the root lattice, so they give an algebra endomorphism. Its conjugate by the anti-automorphism
fixing the `E j` and `F j` is its inverse.
-/

noncomputable section

open Finsupp MulOpposite

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

lemma map_qCommIter {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] (φ : A →ₐ[k] B)
    (p : kˣ) (a : ℤ) (x y : A) :
    ∀ m : ℕ, φ (qCommIter p a x y m) = qCommIter p a (φ x) (φ y) m
  | 0 => rfl
  | m + 1 => by simp [qCommIter_succ, map_qCommIter φ p a x y m]

lemma form_reflection (i : I) (x y : I →₀ ℤ) :
    D.form (D.rootLattice.reflection i x) (D.rootLattice.reflection i y) = D.form x y := by
  simp only [RootDatum.reflection_apply, show D.rootLattice.root i = single i 1 from rfl, map_sub,
    LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, D.form_comm x (single i 1),
    D.form_single_one_left, D.rootLattice_coroot_single, D.a_self]
  ring

lemma reflection_single (i j : I) : D.rootLattice.reflection i (single j 1) =
    single j 1 - single i (D.a i j) := by
  rw [RootDatum.reflection_apply, show D.rootLattice.root i = single i 1 from rfl,
    D.rootLattice_coroot_single, smul_single, smul_eq_mul, one_mul, mul_one]

lemma reflection_single_self (i : I) :
    D.rootLattice.reflection i (single i 1) = -single i 1 := by
  rw [reflection_single, D.a_self, ← single_sub, ← single_neg]
  norm_num

lemma reflection_single_of_a {i j : I} {r : ℕ} (hr : D.a i j = -(r : ℤ)) :
    D.rootLattice.reflection i (single j 1) = single i (r : ℤ) + single j 1 := by
  rw [reflection_single, hr, single_neg, sub_neg_eq_add, add_comm]

lemma inv_qFactorial_mul_qBinom (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (i : I) {r s : ℕ} (h : s ≤ r) :
    (qFactorial (q ^ D.d i) r)⁻¹ * qBinom (q ^ D.d i) r s =
      (qFactorial (q ^ D.d i) s * qFactorial (q ^ D.d i) (r - s))⁻¹ := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  have e := qBinom_mul_qFactorial (q ^ D.d i) s t
  have h1 := qFactorial_qi_ne_zero (D := D) hq i (s + t)
  have h2 := qFactorial_qi_ne_zero (D := D) hq i s
  have h3 := qFactorial_qi_ne_zero (D := D) hq i t
  rw [Nat.add_sub_cancel_left]
  field_simp
  linear_combination e

lemma pow_mem_degreePart {β : I →₀ ℤ} {x : Pos D q} (hx : x ∈ Pos.degreePart D q β) :
    ∀ n : ℕ, x ^ n ∈ Pos.degreePart D q (n • β)
  | 0 => by simpa using Pos.one_mem_degreePart
  | n + 1 => by
    rw [pow_succ, succ_nsmul]
    exact Pos.mul_mem_degreePart (pow_mem_degreePart hx n) hx

variable (D q) in
/-- The image of `E j` under the formulas for `T_i`. -/
def braidE (i j : I) : QuantumGroup D.rootLattice q :=
  mk D.rootLattice q (D.rootLattice.braidLift q i (FreeAlgebra.ι k (Sum.inl j)))

variable (D q) in
/-- The image of `F j` under the formulas for `T_i`. -/
def braidF (i j : I) : QuantumGroup D.rootLattice q :=
  mk D.rootLattice q (D.rootLattice.braidLift q i (FreeAlgebra.ι k (Sum.inr (Sum.inl j))))

lemma braidE_self (i : I) : braidE D q i i = -(F i * K (single i 1)) := by
  simp [braidE, RootDatum.braidLift, F, K, show D.rootLattice.root i = single i 1 from rfl]

lemma braidF_self (i : I) : braidF D q i i = -(K (-single i 1) * E i) := by
  simp [braidF, RootDatum.braidLift, E, K, show D.rootLattice.root i = single i 1 from rfl]

section OfNe

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) {i j : I} (hji : j ≠ i) {r : ℕ}
  (hr : D.a i j = -(r : ℤ))

include hq hji hr

lemma braidE_of_ne : braidE D q i j =
    (qFactorial (q ^ D.d i) r)⁻¹ • posHom D q (iterComm D q i j r) := by
  rw [iterComm, (Pos.qComm_pow_theta hji r).1, map_qCommIter, qCommIter_eq_sum, Finset.smul_sum,
    braidE, RootDatum.braidLift, FreeAlgebra.lift_ι_apply]
  simp only [Sum.elim_inl, if_neg hji, map_sum, map_smul, map_mul, map_pow, posHom_theta,
    show (-D.a i j).toNat = r by omega]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [smul_smul]
  congr 1
  rw [div_eq_mul_inv, mul_comm (qFactorial _ (r - s)),
    ← inv_qFactorial_mul_qBinom hq i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)), hr,
    show (s : ℤ) * (-(r : ℤ) + r - 1) = -(s : ℤ) by ring]
  ring

lemma braidF_of_ne : braidF D q i j =
    ((-qp D q i 1) ^ r * (qFactorial (q ^ D.d i) r)⁻¹) • negHom D q (iterComm D q i j r) := by
  rw [iterComm, (Pos.qComm_pow_theta hji r).1, map_qCommIter, qCommIter_eq_sum, Finset.smul_sum,
    braidF, RootDatum.braidLift, FreeAlgebra.lift_ι_apply]
  simp only [Sum.elim_inl, Sum.elim_inr, if_neg hji, map_sum, map_smul, map_mul, map_pow,
    negHom_theta, show (-D.a i j).toNat = r by omega]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))
  rw [show t + u + 1 - 1 - t = u by omega, show t + u - u = t by omega,
    show t + u - t = u by omega, smul_smul]
  congr 1
  have hp : qp D q i 1 ^ (t + u) * qp D q i (-(t : ℤ)) = qp D q i u := by
    rw [qp, qp, qp, zpow_one, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← zpow_add]
    congr 2
    push_cast
    ring
  have hsign : (-1 : k) ^ (t + u) * (-1) ^ t = (-1) ^ u := by
    rw [← pow_add, show t + u + t = 2 * t + u by ring, pow_add, pow_mul, neg_one_sq, one_pow,
      one_mul]
  have hb : (qFactorial (q ^ D.d i) (t + u))⁻¹ * qBinom (q ^ D.d i) (t + u) t =
      (qFactorial (q ^ D.d i) t * qFactorial (q ^ D.d i) u)⁻¹ := by
    rw [inv_qFactorial_mul_qBinom hq i (Nat.le_add_right t u), Nat.add_sub_cancel_left]
  rw [show (t : ℤ) * (D.a i j + (t + u : ℕ) - 1) = -(t : ℤ) by rw [hr]; ring, div_eq_mul_inv,
    mul_comm (qFactorial _ u), neg_pow (qp D q i 1)]
  change (-1) ^ u * qp D q i u * _ =
    (-1) ^ (t + u) * qp D q i 1 ^ (t + u) * _ * ((-1) ^ t * qp D q i (-(t : ℤ)) * _)
  linear_combination (-((-1 : k) ^ u) * qp D q i u) * hb -
    ((qFactorial (q ^ D.d i) (t + u))⁻¹ * qBinom (q ^ D.d i) (t + u) t *
      ((-1) ^ (t + u) * (-1) ^ t)) * hp -
    ((qFactorial (q ^ D.d i) (t + u))⁻¹ * qBinom (q ^ D.d i) (t + u) t * qp D q i u) * hsign

end OfNe

variable (D q) in
/-- The scalar by which `T_i` fails to commute with the exchange of `E j` and `F j`. -/
def flipScalar (i j : I) : k :=
  open scoped Classical in
  if j = i then qp D q i (-2) else (-qp D q i 1) ^ (-D.a i j).toNat

lemma flipScalar_ne_zero (i j : I) : flipScalar D q i j ≠ 0 := by
  rw [flipScalar]
  split_ifs
  · exact qp_ne_zero i _
  · exact pow_ne_zero _ (neg_ne_zero.2 (qp_ne_zero i _))

lemma K_mul_E_self (i : I) (m : ℤ) :
    (K (single i m) : QuantumGroup D.rootLattice q) * E i =
      qp D q i (2 * m) • (E i * K (single i m)) := by
  rw [K_mul_E, qp_eq, D.rootLattice_coroot_single, D.a_self, mul_comm m]

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include hq

lemma braidF_eq_flipHom (i j : I) :
    braidF D q i j = flipScalar D q i j • flipHom D.rootLattice q (braidE D q i j) := by
  by_cases h : j = i
  · subst h
    have e := K_mul_E_self (D := D) (q := q) j (-1)
    rw [single_neg] at e
    rw [braidF_self, braidE_self, flipScalar, if_pos rfl, map_neg, map_mul, flipHom_F, flipHom_K,
      e, smul_neg]
    rfl
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, D.a i j = -(r : ℤ) :=
      ⟨(-D.a i j).toNat, by have := D.a_nonpos (Ne.symm h); omega⟩
    rw [braidE_of_ne hq h hr, braidF_of_ne hq h hr, flipScalar, if_neg h, map_smul, flipHom_posHom,
      smul_smul, show (-D.a i j).toNat = r by omega]

lemma K_reflection_mul_braidE (i j : I) (γ : I →₀ ℤ) :
    (K (D.rootLattice.reflection i γ) : QuantumGroup D.rootLattice q) * braidE D q i j =
      ((q ^ D.form γ (single j 1) : kˣ) : k) •
        (braidE D q i j * K (D.rootLattice.reflection i γ)) := by
  conv_rhs => rw [← form_reflection i γ (single j 1)]
  set δ := D.rootLattice.reflection i γ
  by_cases h : j = i
  · subst h
    rw [braidE_self, reflection_single_self, map_neg, ← rootLattice_exponent, mul_neg, neg_mul,
      ← mul_assoc, K_mul_F, smul_mul_assoc, mul_assoc, K_comm, mul_assoc, smul_neg]
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, D.a i j = -(r : ℤ) :=
      ⟨(-D.a i j).toNat, by have := D.a_nonpos (Ne.symm h); omega⟩
    rw [braidE_of_ne hq h hr, mul_smul_comm, K_mul_posHom, Pos.twist_of_mem (iterComm_mem h r),
      map_smul, smul_mul_assoc, smul_mul_assoc, smul_comm, reflection_single_of_a hr]

lemma K_reflection_mul_braidF (i j : I) (γ : I →₀ ℤ) :
    (K (D.rootLattice.reflection i γ) : QuantumGroup D.rootLattice q) * braidF D q i j =
      ((q ^ (-D.form γ (single j 1)) : kˣ) : k) •
        (braidF D q i j * K (D.rootLattice.reflection i γ)) := by
  have e := congrArg (flipHom D.rootLattice q) (K_reflection_mul_braidE hq i j (-γ))
  simp only [map_mul, map_smul, flipHom_K, map_neg, neg_neg, LinearMap.neg_apply] at e
  rw [braidF_eq_flipHom hq, mul_smul_comm, e, smul_mul_assoc, smul_comm]

/-- The commutators of the images of `E a` and `F b`. -/
lemma braidE_mul_braidF_of_ne {i a b : I} (hab : a ≠ b) :
    braidE D q i a * braidF D q i b = braidF D q i b * braidE D q i a := by
  by_cases ha : a = i
  · subst ha
    obtain ⟨r, hr⟩ : ∃ r : ℕ, D.a a b = -(r : ℤ) :=
      ⟨(-D.a a b).toNat, by have := D.a_nonpos hab; omega⟩
    have e := negHom_iterComm_succ (q := q) hab.symm hr r
    rw [iterComm_eq_zero hab.symm hr, map_zero, eq_comm, sub_eq_zero] at e
    have hK : (K (single a 1) : QuantumGroup D.rootLattice q) *
        negHom D q (iterComm D q a b r) =
          qp D q a (-(r : ℤ)) • (negHom D q (iterComm D q a b r) * K (single a 1)) := by
      rw [K_mul_negHom, Pos.twist_of_mem (iterComm_mem hab.symm r), map_smul, smul_mul_assoc,
        map_neg, LinearMap.neg_apply, D.form_comm, form_iter hr, ← mul_neg, qp_eq]
      ring_nf
    rw [braidE_self, braidF_of_ne hq hab.symm hr, mul_smul_comm, smul_mul_assoc, neg_mul, mul_neg,
      mul_assoc, hK, mul_smul_comm, ← mul_assoc, e, smul_mul_assoc, smul_smul, ← qp_add,
      show -(r : ℤ) + (2 * r - r) = 0 by ring, qp_zero, one_smul, mul_assoc]
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, D.a i a = -(r : ℤ) :=
      ⟨(-D.a i a).toNat, by have := D.a_nonpos (Ne.symm ha); omega⟩
    by_cases hb : b = i
    · subst hb
      have e := congrArg (posHom D q) (iterComm_succ (q := q) ha hr r)
      rw [iterComm_eq_zero ha hr, map_zero, map_sub, map_smul, map_mul, map_mul, posHom_theta,
        eq_comm, sub_eq_zero] at e
      have hK : (K (-single b 1) : QuantumGroup D.rootLattice q) *
          posHom D q (iterComm D q b a r) =
            qp D q b (-(r : ℤ)) • (posHom D q (iterComm D q b a r) * K (-single b 1)) := by
        rw [K_mul_posHom, Pos.twist_of_mem (iterComm_mem ha r), map_smul, smul_mul_assoc,
          map_neg, LinearMap.neg_apply, D.form_comm, form_iter hr, ← mul_neg, qp_eq]
        ring_nf
      rw [braidF_self, braidE_of_ne hq ha hr, mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul,
        mul_assoc (K _), e, mul_smul_comm, ← mul_assoc (K _) _ (E b), hK, smul_mul_assoc,
        smul_smul, ← qp_add, show (2 * (r : ℤ) - r) + -(r : ℤ) = 0 by ring, qp_zero, one_smul,
        mul_assoc]
    · obtain ⟨s, hs⟩ : ∃ s : ℕ, D.a i b = -(s : ℤ) :=
        ⟨(-D.a i b).toNat, by have := D.a_nonpos (Ne.symm hb); omega⟩
      have e := iterBracket_of_ne (D := D) (q := q) ha hq hb hab.symm s r
      rw [iterBracket, sub_eq_zero] at e
      rw [braidE_of_ne hq ha hr, braidF_of_ne hq hb hs]
      simp only [smul_mul_assoc, mul_smul_comm, e, smul_smul, mul_comm]

lemma braidE_mul_braidF_self (i a : I) :
    braidE D q i a * braidF D q i a - braidF D q i a * braidE D q i a =
      (qGap D q a)⁻¹ • (K (D.rootLattice.reflection i (single a 1)) -
        K (-D.rootLattice.reflection i (single a 1))) := by
  by_cases ha : a = i
  · subst ha
    have h1 : (F a : QuantumGroup D.rootLattice q) * K (single a 1) *
        (K (-single a 1) * E a) = F a * E a := by
      rw [mul_assoc, ← mul_assoc (K _), K_mul_K, add_neg_cancel, K_zero, one_mul]
    have h2 : (K (-single a 1) : QuantumGroup D.rootLattice q) * E a *
        (F a * K (single a 1)) = E a * F a := by
      have hc : (K (-single a 1) : QuantumGroup D.rootLattice q) * (E a * F a) =
          E a * F a * K (-single a 1) := by
        rw [← mul_assoc, K_mul_E, smul_mul_assoc, mul_assoc, K_mul_F, mul_smul_comm, smul_smul,
          ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul,
          mul_assoc]
      rw [← mul_assoc, mul_assoc _ (E a), hc, mul_assoc, K_mul_K, neg_add_cancel, K_zero, mul_one]
    have e := E_mul_F_self (R := D.rootLattice) (q := q) a
    rw [braidE_self, braidF_self, reflection_single_self, neg_mul_neg, neg_mul_neg, h1, h2,
      ← neg_sub (E a * F a), e, neg_neg, ← smul_neg, neg_sub]
    rfl
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, D.a i a = -(r : ℤ) :=
      ⟨(-D.a i a).toNat, by have := D.a_nonpos (Ne.symm ha); omega⟩
    have h := qFactorial_qi_ne_zero (D := D) hq i r
    have e := iterBracket_top ha hr hq
    rw [iterBracket] at e
    rw [braidE_of_ne hq ha hr, braidF_of_ne hq ha hr, reflection_single_of_a hr]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm ((-qp D q i 1) ^ r * _), ← smul_sub, e, smul_smul]
    congr 1
    have hp : qp D q i 1 ^ r * qp D q i (-(r : ℤ)) = 1 := by
      rw [qp, qp, zpow_one, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
        ← zpow_add]
      simp
    rw [neg_pow (qp D q i 1)]
    have hsign : (-1 : k) ^ (r * 2) = 1 := by rw [mul_comm, pow_mul, neg_one_sq, one_pow]
    field_simp
    linear_combination ((qGap D q a)⁻¹ * (-1 : k) ^ (r * 2)) * hp + (qGap D q a)⁻¹ * hsign

/-! ### The quantum Serre relations -/

lemma leftDeriv_iterComm_ne_zero {i j : I} (hji : j ≠ i) {r n : ℕ} (hr : D.a i j = -(r : ℤ))
    (hn : n < r) : ∃ c : k, c ≠ 0 ∧
      Pos.leftDeriv D q i (iterComm D q i j (n + 1)) = c • iterComm D q i j n := by
  have hne : ∀ m : ℤ, m ≠ 0 → qp D q i m - qp D q i (-m) ≠ 0 := fun m hm h =>
    hm ((sub_zpow_neg_eq_zero_iff (Pos.not_isOfFinOrder_qi D hq i)).1 h)
  refine ⟨(qGap D q i)⁻¹ * ((qp D q i (n + 1) - qp D q i (-(n + 1))) *
    (qp D q i ((r : ℤ) - n) - qp D q i ((n : ℤ) - r)) * qp D q i (2 * n - r)), ?_, ?_⟩
  · refine mul_ne_zero (inv_ne_zero (qGap_qi_ne_zero hq i))
      (mul_ne_zero (mul_ne_zero (hne _ (by omega)) ?_) (qp_ne_zero i _))
    rw [← neg_sub (r : ℤ) n]
    exact hne _ (by omega)
  · rw [mul_smul, ← leftDeriv_iterComm hji hr hq n, smul_smul,
      inv_mul_cancel₀ (qGap_qi_ne_zero hq i), one_smul]

/-- In a non-zero degree an element that every right skew derivation kills is zero. -/
lemma eq_zero_of_rightDeriv_eq_zero {ν : I →₀ ℤ} (hν : ν ≠ 0) {x : Pos D q}
    (hx : x ∈ Pos.degreePart D q ν) (h : ∀ j, Pos.rightDeriv D q j x = 0) : x = 0 := by
  refine isNondegenerateAt hq ν x hx fun y hy => ?_
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl, rfl⟩ := hy
    rcases List.eq_nil_or_concat w with rfl | ⟨v, l, rfl⟩
    · simp at hν
    · rw [List.concat_eq_append, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, Pos.pairing_mul_theta, h, map_zero]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

/-- An element of non-zero degree in the kernel of the right skew derivation by `θ_i` whose image
commutes with the images of all `F l` is zero. -/
lemma eq_zero_of_commute_braidF {i : I} {ν : I →₀ ℤ} {W : Pos D q}
    (hν : ν ≠ 0) (hW : W ∈ Pos.degreePart D q ν) (hR : Pos.rightDeriv D q i W = 0)
    (hc : ∀ l, braidF D q i l * posHom D q W = posHom D q W * braidF D q i l) : W = 0 := by
  set z := posHom D q W with hz
  set c : k := ((q ^ D.form (single i 1) ν : kˣ) : k) with hcdef
  have hK : (K (single i 1) : QuantumGroup D.rootLattice q) * z = c • (z * K (single i 1)) := by
    rw [hz, K_mul_posHom, Pos.twist_of_mem hW, map_smul, smul_mul_assoc]
  have hEz : (E i : QuantumGroup D.rootLattice q) * z = c • (z * E i) := by
    have h := congrArg (fun u => (K (single i 1) : QuantumGroup D.rootLattice q) * u) (hc i)
    simp only [braidF_self, neg_mul, mul_neg, neg_inj, ← mul_assoc, K_mul_K, add_neg_cancel,
      K_zero, one_mul, hK, smul_mul_assoc] at h
    rw [h, mul_assoc z, K_mul_K, add_neg_cancel, K_zero, mul_one]
  have hdown : ∀ j, j ≠ i → z * F j = F j * z := by
    intro j hji
    obtain ⟨r, hr⟩ : ∃ r : ℕ, D.a i j = -(r : ℤ) :=
      ⟨(-D.a i j).toNat, by have := D.a_nonpos hji.symm; omega⟩
    suffices key : ∀ d n, n + d = r →
        z * negHom D q (iterComm D q i j n) = negHom D q (iterComm D q i j n) * z by
      simpa using key r 0 (by omega)
    intro d
    induction d with
    | zero =>
      rintro n rfl
      have h := hc j
      rw [braidF_of_ne hq hji (r := n + 0) hr, smul_mul_assoc, mul_smul_comm] at h
      exact (smul_right_injective _ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 (qp_ne_zero i _)))
        (inv_ne_zero (qFactorial_qi_ne_zero hq i _))) h).symm
    | succ d ih =>
      intro n hn
      have hy := ih (n + 1) (by omega)
      set y := negHom D q (iterComm D q i j (n + 1))
      set Y := negHom D q (iterComm D q i j n)
      obtain ⟨b, hb, hL⟩ := leftDeriv_iterComm_ne_zero hq hji hr (show n < r by omega)
      have hEy : (E i : QuantumGroup D.rootLattice q) * y - y * E i =
          ((qGap D q i)⁻¹ * b) • (K (single i 1) * Y) := by
        rw [E_mul_negHom, hL, rightDeriv_iterComm hji, map_zero, zero_mul, sub_zero, map_smul,
          mul_smul_comm, smul_smul, add_sub_cancel_left]
        rfl
      have hcomm : (E i * y - y * E i) * z = c • (z * (E i * y - y * E i)) := by
        rw [sub_mul, mul_sub, mul_assoc, ← hy, ← mul_assoc, hEz, mul_assoc y, hEz, smul_mul_assoc,
          mul_smul_comm, ← mul_assoc, ← hy, smul_sub, mul_assoc, mul_assoc]
      rw [hEy, mul_smul_comm, smul_mul_assoc, smul_comm] at hcomm
      have h := smul_right_injective _ (mul_ne_zero (inv_ne_zero (qGap_qi_ne_zero hq i)) hb) hcomm
      rw [← mul_assoc z, ← smul_mul_assoc, ← hK] at h
      have h' := congrArg (fun u => (K (-single i 1) : QuantumGroup D.rootLattice q) * u) h
      simp only [← mul_assoc, K_mul_K, neg_add_cancel, K_zero, one_mul] at h'
      exact h'.symm
  have hder : ∀ j, Pos.rightDeriv D q j W = 0 := by
    intro j
    by_cases hji : j = i
    · rw [hji]; exact hR
    have e := F_mul_posHom j W
    rw [← hz, ← hdown j hji, left_eq_add, smul_eq_zero] at e
    have e := e.resolve_left (inv_ne_zero (qGap_qi_ne_zero hq j))
    rw [show posHom D q (Pos.rightDeriv D q j W) * K (single j 1) =
        K (single j 1) * posHom D q (Pos.twist D q (-single j 1) (Pos.rightDeriv D q j W)) by
      rw [K_mul_posHom, Pos.twist_twist, add_neg_cancel, Pos.twist_zero], sub_eq_add_neg,
      ← mul_neg, ← map_neg] at e
    have hne : -single j (1 : ℤ) ≠ single j 1 := fun h => by
      have := DFunLike.congr_fun h j
      simp at this
    have h2 := (eq_zero_of_K_mul_posHom_add hne e).2
    have h3 := congrArg (Pos.twist D q (single j 1)) h2
    rwa [map_neg, Pos.twist_twist, add_neg_cancel, Pos.twist_zero, map_zero, neg_eq_zero] at h3
  exact eq_zero_of_rightDeriv_eq_zero hq hν hW hder

omit hq in
lemma iterComm_mem_commutatorSubalgebra {i j : I} (hji : j ≠ i) (n : ℕ) :
    iterComm D q i j n ∈ Pos.commutatorSubalgebra D q i :=
  Algebra.subset_adjoin ⟨j, n, hji, rfl⟩

/-- The reversed iterated q-commutators of the images of `E i` and `E j` run down the ladder. -/
lemma qCommIter_op_braidE {i j : I} (hji : j ≠ i) {r : ℕ} (hr : D.a i j = -(r : ℤ)) :
    (∀ n ≤ r, qCommIter (q ^ D.d i) (D.a i j) (op (braidE D q i i)) (op (braidE D q i j)) n =
      ((qFactorial (q ^ D.d i) r)⁻¹ * ∏ u ∈ Finset.range n,
        (qNat (q ^ D.d i) (r - u) * qNat (q ^ D.d i) (u + 1))) •
          op (posHom D q (iterComm D q i j (r - n)))) ∧
      qCommIter (q ^ D.d i) (D.a i j) (op (braidE D q i i)) (op (braidE D q i j)) (r + 1) = 0 := by
  have step : ∀ n ≤ r, ∀ c : k,
      op (braidE D q i i) * (c • op (posHom D q (iterComm D q i j (r - n)))) -
        qp D q i (D.a i j + 2 * n) • (c • op (posHom D q (iterComm D q i j (r - n))) *
          op (braidE D q i i)) =
      c • op ((F i * posHom D q (iterComm D q i j (r - n)) -
        posHom D q (iterComm D q i j (r - n)) * F i) * K (single i 1)) := by
    intro n hn c
    set v := posHom D q (iterComm D q i j (r - n))
    have hv : (K (single i 1) : QuantumGroup D.rootLattice q) * v =
        qp D q i ((r : ℤ) - 2 * n) • (v * K (single i 1)) := by
      rw [K_mul_posHom, twist_iterComm hji hr, map_smul, smul_mul_assoc, Nat.cast_sub hn]
      congr 2
      ring
    rw [braidE_self, mul_smul_comm, smul_mul_assoc, ← op_mul, ← op_mul, mul_neg, neg_mul,
      mul_assoc (F i), hv, mul_smul_comm, ← op_smul, ← op_smul, ← op_smul, ← op_sub, ← op_smul,
      hr, smul_neg, smul_smul]
    congr 1
    rw [sub_mul, mul_assoc, mul_assoc, smul_neg, smul_smul, mul_right_comm _ c, ← qp_add,
      show -(r : ℤ) + 2 * n + ((r : ℤ) - 2 * n) = 0 by ring, qp_zero]
    module
  have top : ∀ n ≤ r, qCommIter (q ^ D.d i) (D.a i j) (op (braidE D q i i))
      (op (braidE D q i j)) n = ((qFactorial (q ^ D.d i) r)⁻¹ * ∏ u ∈ Finset.range n,
        (qNat (q ^ D.d i) (r - u) * qNat (q ^ D.d i) (u + 1))) •
          op (posHom D q (iterComm D q i j (r - n))) := by
    intro n hn
    induction n with
    | zero => simp [braidE_of_ne hq hji hr, op_smul]
    | succ n ih =>
      rw [qCommIter_succ, ih (by omega)]
      refine (step n (by omega) _).trans ?_
      obtain ⟨m, hm⟩ : ∃ m, r - n = m + 1 := ⟨r - n - 1, by omega⟩
      have e := F_mul_iterComm_of_lt hji hr hq (show m < r by omega)
      rw [hm, e, add_sub_cancel_left, smul_mul_assoc, mul_assoc, K_mul_K, neg_add_cancel, K_zero,
        mul_one, op_smul, smul_smul, show r - (n + 1) = m by omega, Finset.prod_range_succ,
        show r - m = n + 1 by omega, hm, mul_assoc]
  refine ⟨top, ?_⟩
  rw [qCommIter_succ, top r le_rfl]
  refine (step r le_rfl _).trans ?_
  rw [Nat.sub_self, iterComm_zero, posHom_theta, E_mul_F_of_ne hji, sub_self, zero_mul, op_zero,
    smul_zero]

/-- The image of the quantum Serre element in the images of the `E l` commutes with those of the
`F l`. -/
lemma braidF_mul_quantumSerre_braidE {i a b : I} (hab : a ≠ b) (l : I) :
    braidF D q i l * D.quantumSerre q (braidE D q i) a b =
      D.quantumSerre q (braidE D q i) a b * braidF D q i l := by
  refine D.rootLattice.quantumSerre_commute q (κ := fun γ => K (-D.rootLattice.reflection i γ))
    (c := fun m => (qGap D q m)⁻¹) (fun γ m => ?_) (fun m => ?_) (fun m n h => ?_) hab l
  · show K (-D.rootLattice.reflection i γ) * braidE D q i m = _
    rw [← map_neg, K_reflection_mul_braidE hq, map_neg, LinearMap.neg_apply,
      ← rootLattice_exponent]
  · show _ = _ • (K (-D.rootLattice.reflection i (single m 1)) -
      K (-D.rootLattice.reflection i (-single m 1)))
    rw [map_neg, neg_neg, ← neg_sub (braidE D q i m * braidF D q i m), braidE_mul_braidF_self hq,
      ← smul_neg, neg_sub]
  · exact (braidE_mul_braidF_of_ne hq (Ne.symm h)).symm

lemma quantumSerre_braidE_of_ne {i a b : I} (hai : a ≠ i) (hbi : b ≠ i)
    (hab : a ≠ b) : D.quantumSerre q (braidE D q i) a b = 0 := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, D.a i a = -(r : ℤ) :=
    ⟨(-D.a i a).toNat, by have := D.a_nonpos hai.symm; omega⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, D.a i b = -(s : ℤ) :=
    ⟨(-D.a i b).toNat, by have := D.a_nonpos hbi.symm; omega⟩
  set x := (qFactorial (q ^ D.d i) r)⁻¹ • iterComm D q i a r with hx
  set y := (qFactorial (q ^ D.d i) s)⁻¹ • iterComm D q i b s with hy
  set M := (1 - D.a a b).toNat
  set W : Pos D q := ∑ t ∈ Finset.range (M + 1),
    ((-1 : k) ^ t * qBinom (q ^ D.d a) M t) • (x ^ (M - t) * y * x ^ t)
  have hz : D.quantumSerre q (braidE D q i) a b = posHom D q W := by
    simp only [CartanDatum.quantumSerre, W, map_sum, map_smul, map_mul, map_pow, hx, hy,
      ← braidE_of_ne hq hai hr, ← braidE_of_ne hq hbi hs, M]
  set β := single i (r : ℤ) + single a (1 : ℤ)
  set β' := single i (s : ℤ) + single b (1 : ℤ)
  have hW : W ∈ Pos.degreePart D q (M • β + β') := by
    refine sum_mem fun t ht => Submodule.smul_mem _ _ ?_
    have hxd := Submodule.smul_mem _ (qFactorial (q ^ D.d i) r)⁻¹
        (iterComm_mem (D := D) (q := q) hai r)
    have hyd := Submodule.smul_mem _ (qFactorial (q ^ D.d i) s)⁻¹
        (iterComm_mem (D := D) (q := q) hbi s)
    have h := Pos.mul_mem_degreePart (Pos.mul_mem_degreePart
      (pow_mem_degreePart hxd (M - t)) hyd) (pow_mem_degreePart hxd t)
    rw [show (M - t) • β + β' + t • β = M • β + β' by
      rw [add_right_comm, ← add_nsmul, Nat.sub_add_cancel (Nat.lt_succ_iff.1
        (Finset.mem_range.1 ht))]] at h
    exact h
  have hS : W ∈ Pos.commutatorSubalgebra D q i := by
    refine sum_mem fun t _ => Subalgebra.smul_mem _ ?_ _
    exact mul_mem (mul_mem (pow_mem (Subalgebra.smul_mem _
      (iterComm_mem_commutatorSubalgebra hai r) _) _) (Subalgebra.smul_mem _
      (iterComm_mem_commutatorSubalgebra hbi s) _)) (pow_mem (Subalgebra.smul_mem _
      (iterComm_mem_commutatorSubalgebra hai r) _) _)
  have hν : M • β + β' ≠ 0 := fun h => by
    have := DFunLike.congr_fun h b
    simp [β, β', hbi, hab.symm] at this
  rw [hz, eq_zero_of_commute_braidF hq hν hW (Pos.commutatorSubalgebra_spec hS).1 fun l => ?_,
    map_zero]
  rw [← hz, braidF_mul_quantumSerre_braidE hq hab]

lemma quantumSerre_braidE_left {i j : I} (hji : j ≠ i) :
    D.quantumSerre q (braidE D q i) i j = 0 := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, D.a i j = -(r : ℤ) :=
    ⟨(-D.a i j).toNat, by have := D.a_nonpos hji.symm; omega⟩
  have e := (qCommIter_op_braidE hq hji hr).2
  rw [show r + 1 = (1 - D.a i j).toNat by omega,
    ← D.quantumSerre_eq_qCommIter q (fun l => op (braidE D q i l)) hji.symm, D.quantumSerre_op,
    op_eq_zero_iff, smul_eq_zero] at e
  exact e.resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))

lemma quantumSerre_braidE_right {i j : I} (hji : j ≠ i) :
    D.quantumSerre q (braidE D q i) j i = 0 := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, D.a i j = -(r : ℤ) :=
    ⟨(-D.a i j).toNat, by have := D.a_nonpos hji.symm; omega⟩
  set g := (qFactorial (q ^ D.d i) r)⁻¹ • iterComm D q i j r with hg
  set β := single i (r : ℤ) + single j (1 : ℤ) with hβ
  set B : QuantumGroup D.rootLattice q := braidE D q i i with hB
  set S := Pos.commutatorSubalgebra D q i
  have hgd : g ∈ Pos.degreePart D q β := Submodule.smul_mem _ _ (iterComm_mem hji r)
  have hgS : g ∈ S := Subalgebra.smul_mem _ (iterComm_mem_commutatorSubalgebra hji r) _
  obtain ⟨W₁, hW₁d, hW₁S, hW₁⟩ : ∃ W₁ ∈ Pos.degreePart D q (β - single i 1), W₁ ∈ S ∧
      B * posHom D q g = qp D q i r • (posHom D q g * B) + posHom D q W₁ := by
    have hK : (K (single i 1) : QuantumGroup D.rootLattice q) * posHom D q g =
        qp D q i r • (posHom D q g * K (single i 1)) := by
      rw [K_mul_posHom, hg, map_smul, twist_iterComm hji hr, ← hg]
      simp only [map_smul, smul_mul_assoc, smul_smul, hg]
      ring_nf
    rcases r with _ | m
    · refine ⟨0, zero_mem _, zero_mem _, ?_⟩
      have hF : (F i : QuantumGroup D.rootLattice q) * posHom D q g = posHom D q g * F i := by
        rw [hg, iterComm_zero, map_smul, posHom_theta, mul_smul_comm, smul_mul_assoc,
          E_mul_F_of_ne hji]
      rw [hB, braidE_self, neg_mul, mul_assoc, hK, mul_smul_comm, ← mul_assoc, hF, mul_assoc,
        mul_neg, smul_neg, map_zero, add_zero]
    · refine ⟨(-qp D q i (m + 1 : ℕ) * (qFactorial (q ^ D.d i) (m + 1))⁻¹ *
          (qNat (q ^ D.d i) (m + 1) * qNat (q ^ D.d i) (m + 1 - m))) • iterComm D q i j m,
        Submodule.smul_mem _ _ ?_,
        Subalgebra.smul_mem _ (iterComm_mem_commutatorSubalgebra hji m) _, ?_⟩
      · rw [hβ, show single i ((m + 1 : ℕ) : ℤ) + single j 1 - single i 1 =
          single i (m : ℤ) + single j 1 by rw [Nat.cast_succ, single_add]; abel]
        exact iterComm_mem hji m
      · have e := F_mul_iterComm_of_lt hji hr hq (show m < m + 1 by omega)
        rw [hB, braidE_self, neg_mul, mul_assoc, hK, mul_smul_comm, ← mul_assoc, hg, map_smul,
          map_smul, mul_smul_comm, e]
        simp only [smul_add, add_mul, smul_mul_assoc, mul_assoc, K_mul_K, neg_add_cancel, K_zero,
          mul_one, mul_neg, smul_neg, smul_smul]
        module
  set M := (1 - D.a j i).toNat with hM
  have hpow : ∀ t : ℕ, ∃ W ∈ Pos.degreePart D q (t • β - single i 1), W ∈ S ∧
      B * posHom D q g ^ t = qp D q i r ^ t • (posHom D q g ^ t * B) + posHom D q W := by
    intro t
    induction t with
    | zero => exact ⟨0, zero_mem _, zero_mem _, by simp⟩
    | succ t ih =>
      obtain ⟨W, hWd, hWS, hW⟩ := ih
      refine ⟨qp D q i r ^ t • (g ^ t * W₁) + W * g, add_mem (Submodule.smul_mem _ _ ?_) ?_,
        add_mem (Subalgebra.smul_mem _ (mul_mem (pow_mem hgS t) hW₁S) _) (mul_mem hWS hgS), ?_⟩
      · have h := Pos.mul_mem_degreePart (pow_mem_degreePart hgd t) hW₁d
        rwa [← add_sub_assoc, ← succ_nsmul] at h
      · have h := Pos.mul_mem_degreePart hWd hgd
        rwa [sub_add_eq_add_sub, ← succ_nsmul] at h
      · rw [pow_succ (posHom D q g), ← mul_assoc, hW, add_mul, smul_mul_assoc, mul_assoc _ B, hW₁,
          map_add, map_smul (posHom D q) (qp D q i r ^ t), map_mul, map_mul, map_pow, mul_add,
          mul_smul_comm, smul_add,
          smul_smul, ← pow_succ, ← mul_assoc, add_assoc]
  choose Wt hWd hWS hW using hpow
  set W : Pos D q := ∑ t ∈ Finset.range (M + 1),
    ((-1 : k) ^ t * qBinom (q ^ D.d j) M t) • (g ^ (M - t) * Wt t)
  have hqr : (q ^ D.d j) ^ ((M : ℤ) - 1) = (q ^ D.d i) ^ (r : ℤ) := by
    rw [← zpow_natCast q (D.d j), ← zpow_natCast q (D.d i), ← zpow_mul, ← zpow_mul, hM,
      Int.toNat_of_nonneg (by have := D.a_nonpos hji; omega), sub_sub_cancel_left, mul_neg,
      D.symmetrizable j i, hr, mul_neg, neg_neg]
  have hz : D.quantumSerre q (braidE D q i) j i = posHom D q W := by
    have hsum : ∑ t ∈ Finset.range (M + 1),
        (-1 : k) ^ t * qBinom (q ^ D.d j) M t * qp D q i r ^ t = 0 := by
      rw [← sum_neg_one_pow_mul_qBinom' (q ^ D.d j) (r := M)
        (by have := D.a_nonpos hji; omega)]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_right_comm]
      congr 2
      rw [qp, ← hqr, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm (t : ℤ)]
    have hterm : ∀ t ∈ Finset.range (M + 1),
        posHom D q g ^ (M - t) * B * posHom D q g ^ t =
          qp D q i r ^ t • (posHom D q g ^ M * B) + posHom D q (g ^ (M - t) * Wt t) :=
              fun t ht => by
      rw [mul_assoc, hW, mul_add, mul_smul_comm, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)), map_mul, map_pow]
    have hj : braidE D q i j = posHom D q g := by rw [braidE_of_ne hq hji hr, hg, map_smul]
    simp only [CartanDatum.quantumSerre, hj, ← hM, ← hB]
    rw [Finset.sum_congr rfl fun t ht => by rw [hterm t ht, smul_add, smul_smul],
      Finset.sum_add_distrib, ← Finset.sum_smul, hsum, zero_smul, zero_add, map_sum]
    simp only [map_smul]
  have hWd' : W ∈ Pos.degreePart D q (M • β - single i 1) := by
    refine sum_mem fun t ht => Submodule.smul_mem _ _ ?_
    have h := Pos.mul_mem_degreePart (pow_mem_degreePart hgd (M - t)) (hWd t)
    rwa [← add_sub_assoc, ← add_nsmul,
      Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))] at h
  have hWS' : W ∈ S :=
    sum_mem fun t _ => Subalgebra.smul_mem _ (mul_mem (pow_mem hgS _) (hWS t)) _
  have hν : M • β - single i 1 ≠ 0 := fun h => by
    have h' := DFunLike.congr_fun h j
    simp [β, hji, hM] at h'
    have := D.a_nonpos hji
    omega
  rw [hz, eq_zero_of_commute_braidF hq hν hWd' (Pos.commutatorSubalgebra_spec hWS').1
    fun l => ?_, map_zero]
  rw [← hz, braidF_mul_quantumSerre_braidE hq hji]

/-- The quantum Serre relations among the images of the `E l`. -/
theorem quantumSerre_braidE (i : I) {a b : I} (hab : a ≠ b) :
    D.quantumSerre q (braidE D q i) a b = 0 := by
  by_cases ha : a = i
  · subst ha; exact quantumSerre_braidE_left hq hab.symm
  by_cases hb : b = i
  · subst hb; exact quantumSerre_braidE_right hq ha
  exact quantumSerre_braidE_of_ne hq ha hb hab

/-! ### The automorphism -/

variable (D) in
/-- The endomorphism given by the formulas for `T_i`. -/
def braidHom (i : I) :
    QuantumGroup D.rootLattice q →ₐ[k] QuantumGroup D.rootLattice q :=
  lift (braidE D q i) (braidF D q i) (fun γ => K (D.rootLattice.reflection i γ)) fun a b h => by
    cases h with
    | K_zero => simp
    | K_add γ δ => rw [K_mul_K, map_add]
    | K_mul_E γ l => rw [K_reflection_mul_braidE hq, ← rootLattice_exponent]
    | K_mul_F γ l => rw [K_reflection_mul_braidF hq, ← rootLattice_exponent]
    | E_mul_F_self l => rw [map_neg]; exact braidE_mul_braidF_self hq i l
    | E_mul_F_ne l m h => exact braidE_mul_braidF_of_ne hq h
    | serre_E l m h => exact quantumSerre_braidE hq i h
    | serre_F l m h =>
      rw [show braidF D q i = fun t => flipScalar D q i t •
          flipHom D.rootLattice q (braidE D q i t) from funext (braidF_eq_flipHom hq i),
        D.quantumSerre_smul_family, ← D.map_quantumSerre, quantumSerre_braidE hq i h,
        map_zero, smul_zero]


lemma braidHom_E (i j : I) : braidHom D hq i (E j) = braidE D q i j := lift_E _ _ _ _ j

lemma braidHom_F (i j : I) : braidHom D hq i (F j) = braidF D q i j := lift_F _ _ _ _ j

lemma braidHom_K (i : I) (γ : I →₀ ℤ) :
    braidHom D hq i (K γ) = K (D.rootLattice.reflection i γ) := lift_K _ _ _ _ γ

omit hq in
variable (D q) in
/-- The product of the scalars `flipScalar` over a degree. -/
def flipChar (i : I) (ν : I →₀ ℤ) : k := ν.prod fun l n => flipScalar D q i l ^ n

omit hq in
lemma flipChar_add (i : I) (μ ν : I →₀ ℤ) :
    flipChar D q i (μ + ν) = flipChar D q i μ * flipChar D q i ν :=
  Finsupp.prod_add_index' (fun _ => zpow_zero _) fun l m n =>
    zpow_add₀ (flipScalar_ne_zero i l) m n

omit hq in
lemma flipChar_single (i j : I) (n : ℤ) :
    flipChar D q i (single j n) = flipScalar D q i j ^ n :=
  Finsupp.prod_single_index (zpow_zero _)

omit hq in
lemma flipChar_ne_zero (i : I) (ν : I →₀ ℤ) : flipChar D q i ν ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (flipScalar_ne_zero i l)

/-- Compatibility with the exchange of the `E j` and the `F j`. -/
lemma braidHom_negHom (i : I) {ν : I →₀ ℤ} {y : Pos D q} (hy : y ∈ Pos.degreePart D q ν) :
    braidHom D hq i (negHom D q y) =
      flipChar D q i ν • flipHom D.rootLattice q (braidHom D hq i (posHom D q y)) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl, rfl⟩ := hy
    induction w with
    | nil => simp [flipChar]
    | cons l w ih =>
      rw [List.map_cons, List.prod_cons, map_mul, map_mul, map_mul, map_mul, map_mul, ih,
        negHom_theta, posHom_theta, braidHom_F, braidHom_E, braidF_eq_flipHom hq,
        Pos.wordDegree_cons, flipChar_add, flipChar_single, zpow_one, smul_mul_smul_comm]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp only [map_smul, ha, smul_comm c]

omit hq in
lemma iterComm_eq_qCommIter {i j : I} (hji : j ≠ i) (n : ℕ) :
    iterComm D q i j n = qCommIter (q ^ D.d i) (D.a i j) (theta D q i) (theta D q j) n :=
  (Pos.qComm_pow_theta hji n).1

/-- The images of the reversed iterated q-commutators. -/
lemma braidHom_posHom_rev_iterComm {i j : I} (hji : j ≠ i) {r : ℕ} (hr : D.a i j = -(r : ℤ))
    {n : ℕ} (hn : n ≤ r) :
    braidHom D hq i (posHom D q (Pos.rev D q (iterComm D q i j n))) =
      ((qFactorial (q ^ D.d i) r)⁻¹ * ∏ u ∈ Finset.range n,
        (qNat (q ^ D.d i) (r - u) * qNat (q ^ D.d i) (u + 1))) •
          posHom D q (iterComm D q i j (r - n)) := by
  refine op_injective ?_
  rw [op_smul, ← (qCommIter_op_braidE hq hji hr).1 n hn, ← revMap_posHom, revMap_apply,
    iterComm_eq_qCommIter hji, map_qCommIter, map_qCommIter]
  refine (map_qCommIter (AlgHom.op (braidHom D hq i)) _ _ _ _ n).trans ?_
  simp [revHom, braidHom_E]

omit hq in
lemma prod_ladder (i : I) (r : ℕ) :
    ∏ u ∈ Finset.range r, (qNat (q ^ D.d i) (r - u) * qNat (q ^ D.d i) (u + 1)) =
      qFactorial (q ^ D.d i) r * qFactorial (q ^ D.d i) r := by
  have hfac : ∏ u ∈ Finset.range r, qNat (q ^ D.d i) (u + 1) = qFactorial (q ^ D.d i) r := by
    simp [qFactorial, ← qInt_natCast]
  rw [Finset.prod_mul_distrib, hfac, ← hfac,
    ← Finset.prod_range_reflect (fun u => qNat (q ^ D.d i) (u + 1))]
  congr 1
  refine Finset.prod_congr rfl fun u hu => ?_
  have := Finset.mem_range.1 hu
  congr 1
  omega

variable (D) in
/-- The conjugate of the endomorphism by the anti-automorphism. -/
def braidInv (i : I) : QuantumGroup D.rootLattice q →ₐ[k] QuantumGroup D.rootLattice q :=
  AlgHom.ofLinearMap
    (revMap D.rootLattice q ∘ₗ (braidHom D hq i).toLinearMap ∘ₗ revMap D.rootLattice q)
    (by simp) (fun x y => by simp)

lemma braidInv_apply (i : I) (x : QuantumGroup D.rootLattice q) :
    braidInv D hq i x = revMap D.rootLattice q (braidHom D hq i (revMap D.rootLattice q x)) :=
  rfl

lemma braidHom_comp_braidInv (i : I) :
    (braidHom D hq i).comp (braidInv D hq i) = AlgHom.id k _ := by
  refine algHom_ext (fun j => ?_) (fun j => ?_) (fun γ => ?_) <;>
    simp only [AlgHom.comp_apply, AlgHom.id_apply, braidInv_apply, revMap_E, revMap_F, revMap_K]
  · rw [braidHom_E]
    by_cases h : j = i
    · subst h
      rw [braidE_self, map_neg, revMap_mul, revMap_F, revMap_K, map_neg, map_mul, braidHom_F,
        braidHom_K, map_neg, reflection_single_self, neg_neg, braidF_self, mul_neg, neg_neg,
        ← mul_assoc, K_mul_K, add_neg_cancel, K_zero, one_mul]
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, D.a i j = -(r : ℤ) :=
        ⟨(-D.a i j).toNat, by have := D.a_nonpos (Ne.symm h); omega⟩
      rw [braidE_of_ne hq h hr, map_smul, map_smul, revMap_posHom,
        braidHom_posHom_rev_iterComm hq h hr le_rfl, prod_ladder, Nat.sub_self,
        iterComm_zero, posHom_theta, smul_smul, inv_mul_cancel_left₀
          (qFactorial_qi_ne_zero hq i r), inv_mul_cancel₀ (qFactorial_qi_ne_zero hq i r), one_smul]
  · rw [braidHom_F]
    by_cases h : j = i
    · subst h
      rw [braidF_self, map_neg, revMap_mul, revMap_E, revMap_K, neg_neg, map_neg, map_mul,
        braidHom_E, braidHom_K, reflection_single_self, braidE_self, neg_mul, neg_neg, mul_assoc,
        K_mul_K, add_neg_cancel, K_zero, mul_one]
    · obtain ⟨r, hr⟩ : ∃ r : ℕ, D.a i j = -(r : ℤ) :=
        ⟨(-D.a i j).toNat, by have := D.a_nonpos (Ne.symm h); omega⟩
      have hf := qFactorial_qi_ne_zero (D := D) hq i r
      rw [braidF_of_ne hq h hr, map_smul, map_smul, ← flipHom_posHom,
        show revMap D.rootLattice q (flipHom D.rootLattice q (posHom D q (iterComm D q i j r))) =
          negHom D q (Pos.rev D q (iterComm D q i j r)) by rw [flipHom_posHom, revMap_negHom],
        braidHom_negHom hq i (Pos.rev_mem (iterComm_mem h r)),
        braidHom_posHom_rev_iterComm hq h hr le_rfl, prod_ladder, Nat.sub_self,
        iterComm_zero, posHom_theta, map_smul, flipHom_E, smul_smul, smul_smul, flipChar_add,
        flipChar_single, flipChar_single, zpow_one, zpow_natCast, flipScalar, if_pos rfl,
        flipScalar, if_neg h, show (-D.a i j).toNat = r by omega]
      rw [show (-qp D q i 1) ^ r * (qFactorial (q ^ D.d i) r)⁻¹ *
            (qp D q i (-2) ^ r * (-qp D q i 1) ^ r) * ((qFactorial (q ^ D.d i) r)⁻¹ *
          (qFactorial (q ^ D.d i) r * qFactorial (q ^ D.d i) r)) = 1 from ?_, one_smul]
      have hp : -qp D q i 1 * qp D q i (-2) * -qp D q i 1 = 1 := by
        rw [neg_mul, neg_mul_neg, ← qp_add, ← qp_add]
        norm_num
      field_simp
      rw [← pow_mul, mul_comm r, pow_mul, ← mul_pow,
        show (-qp D q i 1) ^ 2 * qp D q i (-2) = 1 by linear_combination hp, one_pow]
  · rw [braidHom_K, revMap_K, braidHom_K]
    simp only [map_neg, neg_neg]
    congr 1
    exact (D.rootLattice.reflection i).symm_apply_apply γ

variable (D) in
/-- Jantzen's symmetry `T_i`, as an automorphism of the quantum group of the root lattice. -/
def braidEquiv (i : I) : QuantumGroup D.rootLattice q ≃ₐ[k] QuantumGroup D.rootLattice q :=
  AlgEquiv.ofAlgHom (braidHom D hq i) (braidInv D hq i) (braidHom_comp_braidInv hq i) <|
    AlgHom.ext fun x => by
      have h := fun y => AlgHom.congr_fun (braidHom_comp_braidInv (D := D) hq i) y
      simp only [AlgHom.comp_apply, AlgHom.id_apply, braidInv_apply] at h ⊢
      have e := h (revMap D.rootLattice q x)
      rw [revMap_revMap] at e
      rw [e, revMap_revMap]

/-- The automorphism is induced by the formulas on the free algebra. -/
@[simp] lemma braidEquiv_mk (i : I) (x : D.rootLattice.QuantumGroupFree k) :
    braidEquiv D hq i (mk D.rootLattice q x) =
      mk D.rootLattice q (D.rootLattice.braidLift q i x) := by
  refine AlgHom.congr_fun (φ₁ := (braidHom D hq i).comp (mk D.rootLattice q))
    (φ₂ := (mk D.rootLattice q).comp (D.rootLattice.braidLift q i))
    (FreeAlgebra.hom_ext (funext fun g => ?_)) x
  rcases g with j | j | γ
  · exact braidHom_E hq i j
  · exact braidHom_F hq i j
  · refine (braidHom_K hq i γ).trans ?_
    simp [RootDatum.braidLift, K]

lemma braidEquiv_E (i j : I) : braidEquiv D hq i (E j) = braidE D q i j := braidHom_E hq i j

lemma braidEquiv_F (i j : I) : braidEquiv D hq i (F j) = braidF D q i j := braidHom_F hq i j

lemma braidEquiv_K (i : I) (γ : I →₀ ℤ) :
    braidEquiv D hq i (K γ) = K (D.rootLattice.reflection i γ) := braidHom_K hq i γ

lemma braidEquiv_symm_apply (i : I) (x : QuantumGroup D.rootLattice q) :
    (braidEquiv D hq i).symm x =
      revMap D.rootLattice q (braidEquiv D hq i (revMap D.rootLattice q x)) := rfl

end Canon.QuantumGroup

end
