import Canon.Lemmas.HenningsSmall.RootExponential
import Canon.Models.QuantumSl2.SmallDrinfeld
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The weight basis of the small quantum group of `sl₂`

Let `q` be a primitive root of unity of odd order `ℓ`. In `u_q(sl₂)` the idempotent `π_h`
projects on the weight `h`, where `K` is `q ^ h`. The elements `F ^ a π_h E ^ c` with `a, c < ℓ`
form a basis; we record how the generators multiply on them and the coordinates in this basis.
-/

noncomputable section

open UqSl2

namespace HenningsSmall

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ}

/-- A difference in `u_q(sl₂)` as a linear combination, for rewriting. -/
theorem small_sub_eq (x y : SmallU q ℓ) : x - y = x + (-1 : k) • y :=
  (sub_eq_add_neg x y).trans (congrArg _ (neg_one_smul k y).symm)

/-- A negative in `u_q(sl₂)` as a multiple, for rewriting. -/
theorem small_neg_eq (x : SmallU q ℓ) : -x = (-1 : k) • x :=
  (neg_one_smul k x).symm

variable [NeZero ℓ]

variable (q) in
/-- The idempotent `π_h` of `u_q(sl₂)`, where `K` is `q ^ h`. -/
def weightIdem (h : ZMod ℓ) : SmallU q ℓ :=
  (ℓ : k)⁻¹ • ∑ b : ZMod ℓ, rootExp q (-(b * h)) • toSmall q ℓ (gen Gen.K) ^ b.val

variable (q) in
/-- The element `F ^ a π_h E ^ c`. -/
def weightMon (a : ℕ) (h : ZMod ℓ) (c : ℕ) : SmallU q ℓ :=
  toSmall q ℓ (gen Gen.F) ^ a * weightIdem q h * toSmall q ℓ (gen Gen.E) ^ c

variable [IsSmallRoot q ℓ]

omit [NeZero ℓ] [IsSmallRoot q ℓ] in
/-- `K ^ n` depends on `n` modulo `ℓ` only. -/
theorem K_pow_natCast (n : ℕ) : ((toSmall q ℓ (gen Gen.K)) ^ n : SmallU q ℓ) =
    (toSmall q ℓ (gen Gen.K)) ^ (n : ZMod ℓ).val := by
  rw [ZMod.val_natCast]
  exact pow_eq_pow_mod n SmallR.K_pow_ell

omit [IsSmallRoot q ℓ] in
/-- `K π_h = q ^ h π_h`. -/
theorem K_mul_weightIdem (hq : (q : k) ^ ℓ = 1) (h : ZMod ℓ) :
    (toSmall q ℓ (gen Gen.K)) * weightIdem q h = rootExp q h • weightIdem q h := by
  rw [weightIdem, mul_smul_comm, smul_comm (rootExp q h), Finset.mul_sum,
    Finset.smul_sum (r := rootExp q h)]
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod ℓ)) _ _ fun b => ?_
  rw [Equiv.coe_addRight, mul_smul_comm, smul_smul, ← pow_succ', K_pow_natCast,
    ← rootExp_add hq]
  congr 1
  · congr 1; ring
  · congr 1; simp

omit [IsSmallRoot q ℓ] in
/-- `K ^ n π_h = q ^ (n h) π_h`. -/
theorem K_pow_mul_weightIdem (hq : (q : k) ^ ℓ = 1) (n : ℕ) (h : ZMod ℓ) :
    (toSmall q ℓ (gen Gen.K)) ^ n * weightIdem q h = rootExp q ((n : ZMod ℓ) *
      h) • weightIdem q h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, K_mul_weightIdem hq, mul_smul_comm, ih, smul_smul, ← rootExp_add hq]
    congr 2; push_cast; ring

omit [IsSmallRoot q ℓ] in
/-- `π_h` commutes with `K`. -/
theorem commute_K_weightIdem (h : ZMod ℓ) : Commute (toSmall q ℓ (gen Gen.K)) (weightIdem q h) :=
  ((Commute.sum_right _ _ _ fun _ _ => ((Commute.refl _).pow_right _).smul_right _).smul_right _)

omit [IsSmallRoot q ℓ] in
/-- `π_h K = q ^ h π_h`. -/
theorem weightIdem_mul_K (hq : (q : k) ^ ℓ = 1) (h : ZMod ℓ) :
    weightIdem q h * (toSmall q ℓ (gen Gen.K)) = rootExp q h • weightIdem q h := by
  rw [← (commute_K_weightIdem h).eq, K_mul_weightIdem hq]

omit [IsSmallRoot q ℓ] in
/-- `K⁻¹ π_h = q ^ (-h) π_h`. -/
theorem Kinv_mul_weightIdem (hq : (q : k) ^ ℓ = 1) (h : ZMod ℓ) :
    (toSmall q ℓ (gen Gen.Kinv)) * weightIdem q h = rootExp q (-h) • weightIdem q h := by
  have e := congrArg (fun x => rootExp q (-h) • ((toSmall q ℓ (gen Gen.Kinv)) *
    x)) (K_mul_weightIdem hq h)
  simp only [← mul_assoc, SmallR.Kinv_mul_K', one_mul, mul_smul_comm, smul_smul] at e
  rw [e, ← rootExp_add hq, neg_add_cancel, rootExp_zero, one_smul]

omit [IsSmallRoot q ℓ] in
/-- The `π_h` are orthogonal idempotents. -/
theorem weightIdem_mul_weightIdem (hζ : IsPrimitiveRoot (q : k) ℓ) (h h' : ZMod ℓ) :
    weightIdem q h * weightIdem q h' = if h = h' then weightIdem q h' else 0 := by
  conv_lhs => rw [weightIdem]
  rw [smul_mul_assoc, Finset.sum_mul]
  simp only [smul_mul_assoc, K_pow_mul_weightIdem hζ.pow_eq_one, smul_smul, ← Finset.sum_smul,
    ZMod.natCast_zmod_val, ← rootExp_add hζ.pow_eq_one]
  rw [Finset.sum_congr rfl fun b _ => show rootExp q (-(b * h) + b * h') =
    rootExp q (b * (h' - h)) by congr 1; ring, sum_rootExp_mul hζ]
  simp only [sub_eq_zero, eq_comm (a := h)]
  split_ifs with e
  · rw [inv_mul_cancel₀ (natCast_order_ne_zero hζ), one_smul]
  · rw [mul_zero, zero_smul]

omit [IsSmallRoot q ℓ] in
/-- `∑_h π_h = 1`. -/
theorem sum_weightIdem (hζ : IsPrimitiveRoot (q : k) ℓ) :
    ∑ h : ZMod ℓ, weightIdem q h = (1 : SmallU q ℓ) := by
  simp only [weightIdem, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← mul_neg, fun b : ZMod ℓ =>
    show ∑ h : ZMod ℓ, rootExp q (b * -h) = if b = 0 then (ℓ : k) else 0 by
      rw [← sum_rootExp_mul hζ b]
      exact Fintype.sum_equiv (Equiv.neg _) _ _ fun h => by rw [Equiv.neg_apply, mul_comm]]
  rw [Finset.sum_eq_single 0 (fun b _ hb => by rw [if_neg hb, zero_smul]) (by simp), if_pos rfl,
    ZMod.val_zero, pow_zero, smul_smul, inv_mul_cancel₀ (natCast_order_ne_zero hζ), one_smul]

omit [IsSmallRoot q ℓ] in
/-- `∑_h q ^ (n h) π_h = K ^ n`. -/
theorem sum_rootExp_smul_weightIdem (hζ : IsPrimitiveRoot (q : k) ℓ) (n : ℕ) :
    ∑ h : ZMod ℓ, rootExp q ((n : ZMod ℓ) * h) • weightIdem q h =
      ((toSmall q ℓ (gen Gen.K)) ^ n : SmallU q ℓ) := by
  simp_rw [← K_pow_mul_weightIdem hζ.pow_eq_one]
  rw [← Finset.mul_sum, sum_weightIdem hζ, mul_one]

omit [IsSmallRoot q ℓ] in
/-- `∑_h [h] π_h` is `(K - K⁻¹) / (q - q⁻¹)`, also after a shift of the exponent. -/
theorem sum_quantumNumber_smul (hζ : IsPrimitiveRoot (q : k) ℓ) (m : ZMod ℓ) :
    ∑ h : ZMod ℓ, quantumNumber q (h - m) • weightIdem q h = qc q •
      (rootExp q (-m) • ((toSmall q ℓ (gen Gen.K)) : SmallU q ℓ) - rootExp q m • (toSmall q ℓ (gen
        Gen.Kinv))) := by
  have hq := hζ.pow_eq_one
  calc ∑ h : ZMod ℓ, quantumNumber q (h - m) • weightIdem q h
      = qc q • (rootExp q (-m) • ∑ h : ZMod ℓ, rootExp q h • (weightIdem q h : SmallU q ℓ) -
          rootExp q m • ∑ h : ZMod ℓ, rootExp q (-h) • (weightIdem q h : SmallU q ℓ)) := by
        simp only [small_sub_eq, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [quantumNumber, neg_sub, sub_eq_add_neg h, sub_eq_add_neg m, rootExp_add hq,
          rootExp_add hq, div_eq_inv_mul, qc]
        module
    _ = _ := by
      simp only [← K_mul_weightIdem hq, ← Kinv_mul_weightIdem hq, ← Finset.mul_sum,
        sum_weightIdem hζ, mul_one]

omit [IsSmallRoot q ℓ] in
/-- `E π_h = π_{h+2} E`. -/
theorem E_mul_weightIdem (hq : (q : k) ^ ℓ = 1) (h : ZMod ℓ) :
    (toSmall q ℓ (gen Gen.E)) * weightIdem q h = weightIdem q (h + 2) *
      (toSmall q ℓ (gen Gen.E)) := by
  simp only [weightIdem, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [SmallR.E_mul_K_pow', smul_smul]
  congr 1
  rw [show qm q = rootExp q (-2 : ZMod ℓ) by
    rw [rootExp_neg hq, show (2 : ZMod ℓ) = ((2 : ℕ) : ZMod ℓ) by norm_num,
      rootExp_natCast hq]
    simp [qm], rootExp, rootExp, rootExp, ← pow_mul, ← pow_add, pow_eq_pow_mod _ hq]
  conv_rhs => rw [pow_eq_pow_mod _ hq]
  congr 1
  rw [← ZMod.val_natCast, ← ZMod.val_natCast]
  congr 1
  simp; ring

omit [IsSmallRoot q ℓ] in
/-- `F π_h = π_{h-2} F`. -/
theorem F_mul_weightIdem (hq : (q : k) ^ ℓ = 1) (h : ZMod ℓ) :
    (toSmall q ℓ (gen Gen.F)) * weightIdem q h = weightIdem q (h - 2) *
      (toSmall q ℓ (gen Gen.F)) := by
  simp only [weightIdem, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [SmallR.F_mul_K_pow', smul_smul]
  congr 1
  rw [show qp q = rootExp q (2 : ZMod ℓ) by
    rw [show (2 : ZMod ℓ) = ((2 : ℕ) : ZMod ℓ) by norm_num, rootExp_natCast hq]
    simp [qp], rootExp, rootExp, rootExp, ← pow_mul, ← pow_add, pow_eq_pow_mod _ hq]
  conv_rhs => rw [pow_eq_pow_mod _ hq]
  congr 1
  rw [← ZMod.val_natCast, ← ZMod.val_natCast]
  congr 1
  simp; ring

omit [IsSmallRoot q ℓ] in
/-- `E ^ n π_h = π_{h+2n} E ^ n`. -/
theorem E_pow_mul_weightIdem (hq : (q : k) ^ ℓ = 1) (n : ℕ) (h : ZMod ℓ) :
    (toSmall q ℓ (gen Gen.E)) ^ n * weightIdem q h = weightIdem q (h + 2 * (n : ZMod ℓ)) *
      (toSmall q ℓ (gen Gen.E)) ^ n := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, E_mul_weightIdem hq, ← mul_assoc, ih, mul_assoc]
    congr 2; push_cast; ring

omit [IsSmallRoot q ℓ] in
/-- `F ^ n π_h = π_{h-2n} F ^ n`. -/
theorem F_pow_mul_weightIdem (hq : (q : k) ^ ℓ = 1) (n : ℕ) (h : ZMod ℓ) :
    (toSmall q ℓ (gen Gen.F)) ^ n * weightIdem q h = weightIdem q (h - 2 * (n : ZMod ℓ)) *
      (toSmall q ℓ (gen Gen.F)) ^ n := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, F_mul_weightIdem hq, ← mul_assoc, ih, mul_assoc]
    congr 2; push_cast; ring

/-! ### The generators on the weight basis -/

omit [IsSmallRoot q ℓ] in
/-- `F ^ a π_h E ^ c = 0` unless `a, c < ℓ`. -/
theorem weightMon_eq_zero (h : ZMod ℓ) {a c : ℕ} (hac : ℓ ≤ a ∨ ℓ ≤ c) :
    weightMon q a h c = (0 : SmallU q ℓ) := by
  rcases hac with ha | hc
  · rw [weightMon, pow_eq_zero_of_le ha SmallR.F_pow_ell, zero_mul, zero_mul]
  · rw [weightMon, pow_eq_zero_of_le hc SmallR.E_pow_ell, mul_zero]

omit [IsSmallRoot q ℓ] in
/-- `F (F ^ a π_h E ^ c) = F ^ (a+1) π_h E ^ c`. -/
theorem F_mul_weightMon (a : ℕ) (h : ZMod ℓ) (c : ℕ) :
    (toSmall q ℓ (gen Gen.F)) * weightMon q a h c = weightMon q (a + 1) h c := by
  simp only [weightMon, pow_succ', mul_assoc]

omit [IsSmallRoot q ℓ] in
/-- `(F ^ a π_h E ^ c) E = F ^ a π_h E ^ (c+1)`. -/
theorem weightMon_mul_E (a : ℕ) (h : ZMod ℓ) (c : ℕ) :
    weightMon q a h c * (toSmall q ℓ (gen Gen.E)) = weightMon q a h (c + 1) := by
  simp only [weightMon, pow_succ, mul_assoc]

omit [IsSmallRoot q ℓ] in
/-- `K (F ^ a π_h E ^ c) = q ^ (h-2a) F ^ a π_h E ^ c`. -/
theorem K_mul_weightMon (hq : (q : k) ^ ℓ = 1) (a : ℕ) (h : ZMod ℓ) (c : ℕ) :
    (toSmall q ℓ (gen Gen.K)) * weightMon q a h c = rootExp q (h - 2 *
      (a : ZMod ℓ)) • weightMon q a h c := by
  rw [weightMon, ← mul_assoc, ← mul_assoc, mul_assoc (toSmall q ℓ (gen Gen.K)),
    F_pow_mul_weightIdem hq, ← mul_assoc,
    K_mul_weightIdem hq, smul_mul_assoc, smul_mul_assoc]

omit [IsSmallRoot q ℓ] in
/-- `(F ^ a π_h E ^ c) K = q ^ (h-2c) F ^ a π_h E ^ c`. -/
theorem weightMon_mul_K (hq : (q : k) ^ ℓ = 1) (a : ℕ) (h : ZMod ℓ) (c : ℕ) :
    weightMon q a h c * (toSmall q ℓ (gen Gen.K)) = rootExp q (h - 2 *
      (c : ZMod ℓ)) • weightMon q a h c := by
  rw [weightMon, mul_assoc ((toSmall q ℓ (gen Gen.F)) ^ a), show weightIdem q h *
    (toSmall q ℓ (gen Gen.E)) ^ c =
    (toSmall q ℓ (gen Gen.E)) ^ c * weightIdem q (h - 2 *
      (c : ZMod ℓ)) by rw [E_pow_mul_weightIdem hq, sub_add_cancel]]
  simp only [mul_assoc, weightIdem_mul_K hq, mul_smul_comm]

omit [IsSmallRoot q ℓ] in
/-- `q⁻¹`-sums are quantum numbers: `∑_{i≤a} q ^ (-2i) = [a+1] q ^ (-a)`. -/
theorem sum_qm_pow (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) (a : ℕ) :
    ∑ i ∈ Finset.range (a + 1), qm q ^ i =
      quantumNumber q ((a : ZMod ℓ) + 1) * rootExp q (-(a : ZMod ℓ)) := by
  have hq := hζ.pow_eq_one
  have hc := rootExp_sub_inv_ne_zero hζ hℓ
  have h0 := q.ne_zero
  rw [quantumNumber, rootExp_neg hq, rootExp_neg hq, rootExp_add hq, rootExp_one hq,
    rootExp_natCast hq, div_mul_eq_mul_div, eq_div_iff hc]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    simp only [qm, zpow_neg, Units.val_inv_eq_inv_val, inv_pow]
    rw [show ((q ^ (2 : ℤ) : kˣ) : k) = (q : k) ^ 2 by norm_cast]
    field_simp
    ring

omit [IsSmallRoot q ℓ] in
/-- `∑_{i≤a} q ^ (2i) = [a+1] q ^ a`. -/
theorem sum_qp_pow (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) (a : ℕ) :
    ∑ i ∈ Finset.range (a + 1), qp q ^ i =
      quantumNumber q ((a : ZMod ℓ) + 1) * rootExp q (a : ZMod ℓ) := by
  have hq := hζ.pow_eq_one
  have hc := rootExp_sub_inv_ne_zero hζ hℓ
  have h0 := q.ne_zero
  rw [quantumNumber, rootExp_neg hq, rootExp_add hq, rootExp_one hq, rootExp_natCast hq,
    div_mul_eq_mul_div, eq_div_iff hc]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    simp only [qp, Units.val_pow_eq_pow_val]
    field_simp
    ring

/-- `E F ^ (a+1) = F ^ (a+1) E + ∑_h [a+1][h-a] F ^ a π_h`. -/
theorem E_mul_F_pow (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) (a : ℕ) :
    ((toSmall q ℓ (gen Gen.E)) * (toSmall q ℓ (gen Gen.F)) ^ (a + 1) : SmallU q ℓ) =
      (toSmall q ℓ (gen Gen.F)) ^ (a + 1) * (toSmall q ℓ (gen Gen.E)) +
      (toSmall q ℓ (gen Gen.F)) ^ a *
      ∑ h : ZMod ℓ, (quantumNumber q ((a : ZMod ℓ) + 1) * quantumNumber q (h - (a : ZMod ℓ))) •
        weightIdem q h := by
  rw [SmallR.E_mul_F_pow_succ' (by omega) a, sum_qm_pow hζ hℓ, sum_qp_pow hζ hℓ]
  simp only [mul_smul, ← Finset.smul_sum]
  rw [sum_quantumNumber_smul hζ]
  simp only [small_sub_eq, mul_add, mul_smul_comm]
  module

/-- `E (F ^ (a+1) π_h E ^ c) = F ^ (a+1) π_{h+2} E ^ (c+1) + [a+1][h-a] F ^ a π_h E ^ c`. -/
theorem E_mul_weightMon_succ (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) (a : ℕ)
    (h : ZMod ℓ) (c : ℕ) :
    (toSmall q ℓ (gen Gen.E)) * weightMon q (a + 1) h c = weightMon q (a + 1) (h + 2) (c + 1) +
      (quantumNumber q ((a : ZMod ℓ) + 1) * quantumNumber q (h - (a : ZMod ℓ))) • weightMon q a h c
        := by
  rw [weightMon, ← mul_assoc, ← mul_assoc, E_mul_F_pow hζ hℓ, add_mul, add_mul]
  congr 1
  · rw [weightMon, mul_assoc _ (toSmall q ℓ (gen Gen.E)), E_mul_weightIdem hζ.pow_eq_one, pow_succ']
    simp only [mul_assoc, pow_succ']
  · rw [mul_assoc ((toSmall q ℓ (gen Gen.F)) ^ a), Finset.sum_mul,
      Finset.sum_eq_single h (fun g _ hg => by
        rw [smul_mul_assoc, weightIdem_mul_weightIdem hζ, if_neg hg, smul_zero]) (by simp),
      smul_mul_assoc, weightIdem_mul_weightIdem hζ, if_pos rfl, mul_smul_comm, smul_mul_assoc,
      weightMon]

omit [IsSmallRoot q ℓ] in
/-- `E (π_h E ^ c) = π_{h+2} E ^ (c+1)`. -/
theorem E_mul_weightMon_zero (hq : (q : k) ^ ℓ = 1) (h : ZMod ℓ) (c : ℕ) :
    (toSmall q ℓ (gen Gen.E)) * weightMon q 0 h c = weightMon q 0 (h + 2) (c + 1) := by
  simp only [weightMon, pow_zero, one_mul, pow_succ', ← mul_assoc, E_mul_weightIdem hq]

/-- `E ^ (c+1) F = F E ^ (c+1) + ∑_h [c+1][h-c] π_h E ^ c`. -/
theorem E_pow_mul_F (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) (c : ℕ) :
    ((toSmall q ℓ (gen Gen.E)) ^ (c + 1) * (toSmall q ℓ (gen Gen.F)) : SmallU q ℓ) =
      (toSmall q ℓ (gen Gen.F)) * (toSmall q ℓ (gen Gen.E)) ^ (c + 1) +
      (∑ h : ZMod ℓ, (quantumNumber q ((c : ZMod ℓ) + 1) * quantumNumber q (h - (c : ZMod ℓ))) •
        weightIdem q h) * (toSmall q ℓ (gen Gen.E)) ^ c := by
  rw [SmallR.E_pow_succ_mul_F' (by omega) c, sum_qm_pow hζ hℓ, sum_qp_pow hζ hℓ]
  simp only [mul_smul, ← Finset.smul_sum]
  rw [sum_quantumNumber_smul hζ]
  simp only [small_sub_eq, add_mul, smul_mul_assoc]
  module

/-- `(F ^ a π_h E ^ (c+1)) F = F ^ (a+1) π_{h+2} E ^ (c+1) + [c+1][h-c] F ^ a π_h E ^ c`. -/
theorem weightMon_succ_mul_F (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) (a : ℕ)
    (h : ZMod ℓ) (c : ℕ) :
    weightMon q a h (c + 1) * (toSmall q ℓ (gen Gen.F)) = weightMon q (a + 1) (h + 2) (c + 1) +
      (quantumNumber q ((c : ZMod ℓ) + 1) * quantumNumber q (h - (c : ZMod ℓ))) • weightMon q a h c
        := by
  rw [weightMon, mul_assoc, E_pow_mul_F hζ hℓ, mul_add]
  congr 1
  · rw [weightMon, ← mul_assoc, mul_assoc ((toSmall q ℓ (gen Gen.F)) ^ a) (weightIdem q h) (toSmall
      q ℓ (gen Gen.F)), pow_succ (toSmall q ℓ (gen Gen.F)) a,
      mul_assoc ((toSmall q ℓ (gen Gen.F)) ^ a) (toSmall q ℓ (gen Gen.F)),
        F_mul_weightIdem hζ.pow_eq_one, add_sub_cancel_right]
  · rw [mul_assoc ((toSmall q ℓ (gen Gen.F)) ^ a), ← mul_assoc (weightIdem q h), Finset.mul_sum,
      Finset.sum_eq_single h (fun g _ hg => by
        rw [mul_smul_comm, weightIdem_mul_weightIdem hζ, if_neg (Ne.symm hg), smul_zero])
        (by simp), mul_smul_comm, weightIdem_mul_weightIdem hζ, if_pos rfl, smul_mul_assoc,
      mul_smul_comm, weightMon, ← mul_assoc]

omit [IsSmallRoot q ℓ] in
/-- `(F ^ a π_h) F = F ^ (a+1) π_{h+2}`. -/
theorem weightMon_zero_mul_F (hq : (q : k) ^ ℓ = 1) (a : ℕ) (h : ZMod ℓ) :
    weightMon q a h 0 * (toSmall q ℓ (gen Gen.F)) = weightMon q (a + 1) (h + 2) 0 := by
  simp only [weightMon, pow_zero, mul_one, pow_succ, mul_assoc, F_mul_weightIdem hq,
    add_sub_cancel_right]

/-! ### Coordinates -/

variable (q) in
/-- The family `F ^ a π_h E ^ c`, `a, c < ℓ`. -/
def weightFamily (σ : Fin ℓ × ZMod ℓ × Fin ℓ) : SmallU q ℓ :=
  weightMon q (σ.1 : ℕ) σ.2.1 (σ.2.2 : ℕ)

/-- The weight family spans `u_q(sl₂)`. -/
theorem weightFamily_span (hζ : IsPrimitiveRoot (q : k) ℓ) :
    ⊤ ≤ Submodule.span k (Set.range (weightFamily (k := k) (ℓ := ℓ) q)) := by
  rw [← (smallPbwBasis q ℓ).span_eq, Submodule.span_le]
  rintro _ ⟨σ, rfl⟩
  rw [smallPbwBasis_apply, map_mul, map_mul, map_pow, map_pow, map_pow,
    ← sum_rootExp_smul_weightIdem hζ, Finset.mul_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun h _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(σ.1, h, σ.2.2), rfl⟩)

/-- The weight family as a basis of `u_q(sl₂)`. -/
def weightBasis (hζ : IsPrimitiveRoot (q : k) ℓ) :
    Module.Basis (Fin ℓ × ZMod ℓ × Fin ℓ) k (SmallU q ℓ) :=
  basisOfTopLeSpanOfCardEqFinrank (weightFamily q) (weightFamily_span hζ) (by
    rw [Module.finrank_eq_card_basis (smallPbwBasis q ℓ)])

/-- The coordinate of `z` at `F ^ a π_h E ^ c`; it is `0` unless `a, c < ℓ`. -/
def weightCoeff (hζ : IsPrimitiveRoot (q : k) ℓ) (a : ℕ) (h : ZMod ℓ) (c : ℕ) :
    SmallU q ℓ →ₗ[k] k :=
  if hac : a < ℓ ∧ c < ℓ then (weightBasis hζ).coord (⟨a, hac.1⟩, h, ⟨c, hac.2⟩) else 0

/-- The coordinates of a basis element. -/
theorem weightCoeff_weightMon (hζ : IsPrimitiveRoot (q : k) ℓ) {a a' c c' : ℕ} (ha : a < ℓ)
    (hc : c < ℓ) (h h' : ZMod ℓ) :
    weightCoeff hζ a h c (weightMon q a' h' c') =
      if a' = a ∧ h' = h ∧ c' = c then 1 else 0 := by
  rw [weightCoeff, dif_pos ⟨ha, hc⟩]
  by_cases hb : a' < ℓ ∧ c' < ℓ
  · rw [Module.Basis.coord_apply, show weightMon q a' h' c' =
      weightBasis hζ (⟨a', hb.1⟩, h', ⟨c', hb.2⟩) by
        rw [weightBasis, coe_basisOfTopLeSpanOfCardEqFinrank]; rfl,
      Module.Basis.repr_self, Finsupp.single_apply]
    simp [Prod.ext_iff, Fin.ext_iff]
  · rw [weightMon_eq_zero h' (by omega), map_zero, if_neg]
    rintro ⟨rfl, -, rfl⟩; exact hb ⟨ha, hc⟩

/-- An element is determined by its coordinates. -/
theorem weightCoeff_ext (hζ : IsPrimitiveRoot (q : k) ℓ) {x y : SmallU q ℓ}
    (hxy : ∀ a h c, a < ℓ → c < ℓ → weightCoeff hζ a h c x = weightCoeff hζ a h c y) : x = y := by
  refine (weightBasis hζ).ext_elem fun σ => ?_
  simpa [weightCoeff] using hxy (σ.1 : ℕ) σ.2.1 (σ.2.2 : ℕ) σ.1.isLt σ.2.2.isLt

/-- An element is the sum of its coordinates times the basis elements. -/
theorem sum_weightCoeff_smul (hζ : IsPrimitiveRoot (q : k) ℓ) (z : SmallU q ℓ) :
    ∑ σ : Fin ℓ × ZMod ℓ × Fin ℓ,
      weightCoeff hζ (σ.1 : ℕ) σ.2.1 (σ.2.2 : ℕ) z •
        weightMon q (σ.1 : ℕ) σ.2.1 (σ.2.2 : ℕ) = z := by
  conv_rhs => rw [← (weightBasis hζ).sum_repr z]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [weightBasis, coe_basisOfTopLeSpanOfCardEqFinrank]
  simp [weightCoeff, weightBasis, weightFamily]

end HenningsSmall

namespace UqSl2

open HenningsSmall

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} [NeZero ℓ]

namespace TruncU

/-- `q ^ n` at an integer exponent. -/
theorem rootExp_intCast (hq : (q : k) ^ ℓ = 1) (n : ℤ) :
    rootExp q (n : ZMod ℓ) = (q : k) ^ n := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp [rootExp_natCast hq]
  · simp [rootExp_neg hq, rootExp_natCast hq]

end TruncU

open TruncU

/-- `P_j = π_{2j}`. -/
theorem kProj_eq_weightIdem (hq : (q : k) ^ ℓ = 1) (j : ℕ) :
    kProj q ℓ j = weightIdem q (2 * (j : ZMod ℓ)) := by
  rw [kProj, weightIdem]
  congr 1
  refine Finset.sum_bij' (fun i _ => (i : ZMod ℓ)) (fun b _ => b.val) (fun i _ => Finset.mem_univ _)
    (fun b _ => Finset.mem_range.mpr (ZMod.val_lt b))
    (fun i hi => ZMod.val_natCast_of_lt (Finset.mem_range.mp hi))
    (fun b _ => ZMod.natCast_zmod_val b) fun i hi => ?_
  rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)]
  congr 1
  rw [show -((i : ZMod ℓ) * (2 * (j : ZMod ℓ))) = ((-(2 : ℤ) * (i * j : ℕ) : ℤ) : ZMod ℓ) by
    push_cast; ring, rootExp_intCast hq, zpow_mul, zpow_natCast, UqSl2.qm,
    Units.val_zpow_eq_zpow_val]

end UqSl2
