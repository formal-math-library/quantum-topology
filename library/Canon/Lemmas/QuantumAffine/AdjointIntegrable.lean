import Canon.Lemmas.QuantumAffine.AdjointAction
import Canon.Lemmas.QuantumGroup.SerreTwisted

/-!
# The integrable part of the adjoint action

In any algebra the weight vectors on which all `y ↦ (e y - y e) k⁻¹` and `y ↦ f y - k⁻¹ y k f`
are nilpotent are closed under products, and, when the Serre relations hold, under these
operators.  They carry the strings of the nodes without any bound on the dimension.

## Main definitions

* `QuantumAffine.adIntegrable`: the integrable vectors of one weight.

## Main statements

* `QuantumAffine.mul_mem_adIntegrable`.
* `QuantumAffine.ChevalleyTriples.string_integrable`, `degreeOne`.
-/

open Module QuantumGroup

namespace QuantumAffine

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- A twisted derivation is nilpotent on the product of two vectors on which it is. -/
theorem exists_pow_mul_eq_zero {T κ κ' : End ℂ A} {c c' : ℂ}
    (hT : ∀ y z, T (y * z) = T y * κ z + κ' y * T z) (hκ : ∀ z, T (κ z) = c • κ (T z))
    (hκ' : ∀ y, T (κ' y) = c' • κ' (T y)) {y z : A} (hy : ∃ n, (T ^ n) y = 0)
    (hz : ∃ n, (T ^ n) z = 0) : ∃ n, (T ^ n) (y * z) = 0 := by
  obtain ⟨n, hn⟩ := hy
  obtain ⟨m, hm⟩ := hz
  have hpow : ∀ {S : End ℂ A} {d : ℂ}, (∀ w, T (S w) = d • S (T w)) →
      ∀ (a : ℕ) (w : A), (T ^ a) (S w) = d ^ a • S ((T ^ a) w) := by
    intro S d hS a w
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ', End.mul_apply, ih, map_smul, hS, smul_smul, pow_succ, End.mul_apply]
  suffices h : ∀ (N : ℕ) (a b : ℕ) (y z : A), a + b = N → (T ^ a) y = 0 → (T ^ b) z = 0 →
      (T ^ N) (y * z) = 0 from ⟨n + m, h _ n m y z rfl hn hm⟩
  intro N
  induction N with
  | zero =>
    intro a b y z hab hy _
    obtain rfl : a = 0 := by omega
    simp_all
  | succ N ih =>
    intro a b y z hab hy hz
    rw [pow_succ, End.mul_apply, hT, map_add]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp_all
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp_all
    rw [ih (a - 1) b (T y) (κ z) (by omega) ?_ ?_, ih a (b - 1) (κ' y) (T z) (by omega) ?_ ?_,
      add_zero]
    · rw [hpow hκ', hy, map_zero, smul_zero]
    · rwa [← End.mul_apply, ← pow_succ, Nat.sub_add_cancel hb]
    · rwa [← End.mul_apply, ← pow_succ, Nat.sub_add_cancel ha]
    · rw [hpow hκ, hz, map_zero, smul_zero]

/-- Raising is a twisted derivation. -/
theorem adRaise_mul (e : A) (k : Aˣ) (y z : A) :
    adRaise e k (y * z) = adRaise e k y * adCartan k z + y * adRaise e k z := by
  simp only [adRaise_apply, adCartan, LinearMap.comp_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, sub_mul, mul_sub, mul_assoc, Units.inv_mul_cancel_left]
  abel

/-- Lowering is a twisted derivation. -/
theorem adLower_mul (f : A) (k : Aˣ) (y z : A) :
    adLower f k (y * z) = adLower f k y * z + adCartan k⁻¹ y * adLower f k z := by
  simp only [adLower_apply, adCartan, LinearMap.comp_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, inv_inv, sub_mul, mul_sub, mul_assoc, Units.mul_inv_cancel_left]
  abel

/-- An iterate of raising as a quantum Serre element. -/
theorem adRaise_pow_mul (w : ℂˣ) {x : A} (z : A) {g K : Aˣ} (m : ℕ)
    (hg : (g : A) * x = ((w ^ (2 : ℤ) : ℂˣ) : ℂ) • (x * g))
    (hK : (K : A) * x = ((w ^ (m : ℤ) : ℂˣ) : ℂ) • (x * K)) :
    (adRaise x g ^ (m + 1)) (z * K) =
      qSerre ℂ w (m + 1) x z * ((K * g⁻¹ ^ (m + 1) : Aˣ) : A) := by
  set p : ℂ := ((w ^ (-2 : ℤ) : ℂˣ) : ℂ)
  set c : ℂ := ((w ^ (m : ℤ) : ℂˣ) : ℂ) with hc
  have hKn : ∀ n : ℕ, ((K * g⁻¹ ^ n : Aˣ) : A) * x =
      (c * p ^ n) • (x * ((K * g⁻¹ ^ n : Aˣ) : A)) := by
    intro n
    induction n with
    | zero => rw [pow_zero, mul_one, pow_zero, mul_one, hK]
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, Units.val_mul, mul_assoc, inv_mul_smul hg, ← zpow_neg,
        mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul, mul_assoc, ← Units.val_mul,
        pow_succ, ← mul_assoc c, mul_comm (c * p ^ n)]
  have hpow : ∀ n : ℕ, (adRaise x g ^ n) (z * K) =
      twAd x (serreTwists c p n) z * ((K * g⁻¹ ^ n : Aˣ) : A) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', End.mul_apply, ih, adRaise_apply, serreTwists_succ, twAd_cons,
        mul_assoc (twAd _ _ _), hKn, mul_smul_comm, ← mul_assoc, ← mul_assoc, pow_succ,
        ← mul_assoc K, ← smul_mul_assoc, ← sub_mul, mul_assoc, ← Units.val_mul]
  have hperm := serreTwists_perm ((w ^ (1 - ((m + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ)
    ((w ^ (2 : ℤ) : ℂˣ) : ℂ) p (by rw [← Units.val_mul, ← zpow_add]; simp) m
  have hc' : c = ((w ^ (1 - ((m + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ) * ((w ^ (2 : ℤ) : ℂˣ) : ℂ) ^ m := by
    rw [hc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast (w ^ (2 : ℤ)), ← zpow_mul,
      ← zpow_add]
    congr 2
    push_cast
    ring
  rw [hpow, hc', twAd_perm _ _ hperm, ← qSerre_eq_twAd]

variable {I : Type} [Fintype I] (C : CartanDatum I) (v : I → ℂˣ)

/-- The vectors of weight `μ` on which all raising and lowering operators are nilpotent. -/
def adIntegrable (k : I → Aˣ) (e f : I → A) (μ : I → ℤ) : Submodule ℂ A :=
  adWeight C v k μ ⊓ ⨅ i, (adRaise (e i) (k i)).maxGenEigenspace 0 ⊓
    (adLower (f i) (k i)).maxGenEigenspace 0

variable {C v} {k : I → Aˣ} {e f : I → A}

/-- Membership of the integrable part. -/
theorem mem_adIntegrable {μ : I → ℤ} {y : A} :
    y ∈ adIntegrable C v k e f μ ↔ y ∈ adWeight C v k μ ∧
      ∀ i, (∃ n, (adRaise (e i) (k i) ^ n) y = 0) ∧ ∃ n, (adLower (f i) (k i) ^ n) y = 0 := by
  simp [adIntegrable]

/-- An integrable vector has its weight. -/
theorem adIntegrable_le (μ : I → ℤ) : adIntegrable C v k e f μ ≤ adWeight C v k μ :=
  inf_le_left

variable [DecidableEq I]

namespace ChevalleyTriples

variable (H : ChevalleyTriples C v k e f)
include H

/-- Raising commutes with conjugation up to a scalar. -/
theorem adRaise_adCartan (i : I) (z : A) :
    adRaise (e i) (k i) (adCartan (k i) z) =
      (((v i ^ (2 : ℤ))⁻¹ : ℂˣ) : ℂ) • adCartan (k i) (adRaise (e i) (k i) z) := by
  set c : ℂˣ := v i ^ (2 : ℤ)
  have hk : (k i : A) * e i = (c : ℂ) • (e i * k i) := by
    simpa [C.cartan_diag, c] using H.k_mul_e i i
  have h1 : ∀ x, e i * ((k i : A) * x) = ((c⁻¹ : ℂˣ) : ℂ) • ((k i : A) * (e i * x)) := fun x => by
    rw [← mul_assoc (k i : A), hk, smul_mul_assoc, smul_smul, Units.inv_mul, one_smul, mul_assoc]
  have h2 : ∀ x, (((k i)⁻¹ : Aˣ) : A) * (e i * x) =
      ((c⁻¹ : ℂˣ) : ℂ) • (e i * ((((k i)⁻¹ : Aˣ) : A) * x)) := fun x => by
    rw [← mul_assoc, inv_mul_smul hk, smul_mul_assoc, mul_assoc]
  simp only [adRaise_apply, adCartan, LinearMap.comp_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, mul_sub, sub_mul, mul_assoc, h1, h2, mul_smul_comm, smul_mul_assoc,
    smul_sub]

/-- Lowering commutes with the inverse conjugation up to a scalar. -/
theorem adLower_adCartan_inv (i : I) (z : A) :
    adLower (f i) (k i) (adCartan (k i)⁻¹ z) =
      (((v i ^ (2 : ℤ))⁻¹ : ℂˣ) : ℂ) • adCartan (k i)⁻¹ (adLower (f i) (k i) z) := by
  set c : ℂˣ := v i ^ (2 : ℤ)
  have hk : (((k i)⁻¹ : Aˣ) : A) * f i = (c : ℂ) • (f i * ((k i)⁻¹ : Aˣ)) := by
    simpa [C.cartan_diag, c] using inv_mul_smul (H.k_mul_f i i)
  have h1 : ∀ x, f i * ((((k i)⁻¹ : Aˣ) : A) * x) =
      ((c⁻¹ : ℂˣ) : ℂ) • ((((k i)⁻¹ : Aˣ) : A) * (f i * x)) := fun x => by
    rw [← mul_assoc _ (f i), hk, smul_mul_assoc, smul_smul, Units.inv_mul, one_smul, mul_assoc]
  have h2 : f i * (k i : A) = (c : ℂ) • ((k i : A) * f i) := by
    rw [H.k_mul_f i i, C.cartan_diag, zpow_neg, smul_smul, Units.mul_inv, one_smul]
  simp only [adLower_apply, adCartan, LinearMap.comp_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, inv_inv, mul_sub, sub_mul, mul_assoc, h1, h2, mul_smul_comm,
    smul_sub, smul_smul, Units.inv_mul, one_smul]

/-- **Integrable vectors are closed under products.** -/
theorem mul_mem_adIntegrable {μ ν : I → ℤ} {y z : A}
    (hy : y ∈ adIntegrable C v k e f μ) (hz : z ∈ adIntegrable C v k e f ν) :
    y * z ∈ adIntegrable C v k e f (μ + ν) := by
  rw [mem_adIntegrable] at hy hz ⊢
  refine ⟨mul_mem_adWeight hy.1 hz.1, fun i => ⟨?_, ?_⟩⟩
  · exact exists_pow_mul_eq_zero (κ' := 1) (c' := 1) (adRaise_mul (e i) (k i))
      (H.adRaise_adCartan i) (fun y => by simp) (hy.2 i).1 (hz.2 i).1
  · exact exists_pow_mul_eq_zero (κ := 1) (c := 1) (adLower_mul (f i) (k i)) (fun y => by simp)
      (H.adLower_adCartan_inv i) (hy.2 i).2 (hz.2 i).2

/-- The raising element of another node with its inverse unit is killed by lowering. -/
theorem adLower_e_inv {i l : I} (h : i ≠ l) :
    adLower (f i) (k i) (e l * ((k l)⁻¹ : Aˣ)) = 0 := by
  have h1 : ∀ x, (((k i)⁻¹ : Aˣ) : A) * (e l * x) =
      ((v i ^ (-C.cartan i l) : ℂˣ) : ℂ) • (e l * ((((k i)⁻¹ : Aˣ) : A) * x)) := fun x => by
    rw [← mul_assoc, inv_mul_smul (H.k_mul_e i l), zpow_neg, smul_mul_assoc, mul_assoc]
  have h2 : ∀ x, (((k l)⁻¹ : Aˣ) : A) * ((k i : A) * x) = (k i : A) * ((((k l)⁻¹ : Aˣ) : A) * x) :=
    fun x => by
      rw [← mul_assoc, ← Units.val_mul, ((H.k_comm l i).inv_left).eq, Units.val_mul, mul_assoc]
  have h3 : (((k l)⁻¹ : Aˣ) : A) * f i =
      ((v i ^ C.cartan i l : ℂˣ) : ℂ) • (f i * ((k l)⁻¹ : Aˣ)) := by
    rw [inv_mul_smul (H.k_mul_f l i), zpow_neg, inv_inv, H.symm l i]
  simp only [adLower_apply, mul_assoc, h1, smul_mul_assoc, h2, Units.inv_mul_cancel_left, h3,
    mul_smul_comm, smul_smul]
  rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  rw [← mul_assoc, ← mul_assoc, ← sub_mul, ← neg_sub, H.comm l i, if_neg h.symm, neg_zero,
    zero_mul]

/-- Raising at one node kills the lowering element of another. -/
theorem adRaise_f {i l : I} (h : i ≠ l) : adRaise (e i) (k i) (f l) = 0 := by
  rw [adRaise_apply, H.comm i l, if_neg h, zero_mul]

/-- The Serre relation makes raising nilpotent on `e_l k_l⁻¹`. -/
theorem exists_adRaise_pow_e_inv {i l : I} (h : i ≠ l)
    (hS : qSerre ℂ (v i) (C.serreExp i l) (e i) (e l) = 0) :
    ∃ n, (adRaise (e i) (k i) ^ n) (e l * ((k l)⁻¹ : Aˣ)) = 0 := by
  have hle : C.cartan i l ≤ 0 := C.cartan_nonpos i l h
  obtain ⟨m, hm⟩ : ∃ m : ℕ, C.serreExp i l = m + 1 :=
    ⟨(-C.cartan i l).toNat, by simp only [CartanDatum.serreExp]; omega⟩
  have hm' : C.cartan i l = -(m : ℤ) := by
    simp only [CartanDatum.serreExp] at hm; omega
  refine ⟨m + 1, ?_⟩
  rw [adRaise_pow_mul (v i) (e l) m (by simpa [C.cartan_diag] using H.k_mul_e i i) (by
    rw [inv_mul_smul (H.k_mul_e l i), H.symm l i, ← zpow_neg, hm', neg_neg]), ← hm, hS, zero_mul]

/-- The Serre relation makes lowering nilpotent on a vector of the pairing of `f_l`. -/
theorem exists_adLower_pow {i l : I} (h : i ≠ l) {μ : I → ℤ} {y : A}
    (hy : y ∈ adWeight C v k μ) (hμ : C.toWeight μ i = -C.cartan i l)
    (hS : qSerre ℂ (v i) (C.serreExp i l) (f i) y = 0) :
    ∃ n, (adLower (f i) (k i) ^ n) y = 0 := by
  set a := C.cartan i l with ha
  have hpow : ∀ m : ℕ, (adLower (f i) (k i) ^ m) y =
      twAd (f i) (serreTwists ((v i ^ a : ℂˣ) : ℂ) ((v i ^ (2 : ℤ) : ℂˣ) : ℂ) m) y ∧
      (adLower (f i) (k i) ^ m) y ∈ adWeight C v k (μ - (m : ℤ) • Pi.single i 1) := by
    intro m
    induction m with
    | zero => simpa using hy
    | succ m ih =>
      refine ⟨?_, ?_⟩
      · rw [pow_succ', End.mul_apply, serreTwists_succ, twAd_cons, ← ih.1, adLower_apply,
          inv_mul_smul (mem_adWeight.1 ih.2 i), smul_mul_assoc, mul_assoc,
          Units.inv_mul_cancel_left, ← zpow_neg, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
          ← zpow_natCast, ← zpow_mul, ← zpow_add]
        congr 4
        rw [C.toWeight_sub, C.toWeight_smul]
        simp [toWeight_single_apply, C.cartan_diag, hμ]
        ring
      · rw [pow_succ', End.mul_apply, Nat.cast_succ, add_smul, one_smul, ← sub_sub]
        exact H.adLower_mem i ih.2
  have hle : C.cartan i l ≤ 0 := C.cartan_nonpos i l h
  have hm : a = 1 - (C.serreExp i l : ℤ) := by
    simp only [CartanDatum.serreExp, ha]; omega
  exact ⟨C.serreExp i l, by rw [(hpow _).1, hm, ← qSerre_eq_twAd, hS]⟩

variable (hv : ∀ i, ¬ IsOfFinOrder (v i))
include hv

/-- Raising is nilpotent on what lowering at the same node makes of such a vector. -/
theorem exists_adRaise_pow_adLower (i : I) {μ : I → ℤ} {y : A} (hy : y ∈ adWeight C v k μ)
    (h : ∃ n, (adRaise (e i) (k i) ^ n) y = 0) :
    ∃ n, (adRaise (e i) (k i) ^ n) (adLower (f i) (k i) y) = 0 := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n + 1, ?_⟩
  induction n generalizing μ y with
  | zero => simp_all
  | succ n ih =>
    rw [pow_succ, End.mul_apply] at hn
    rw [pow_succ, End.mul_apply, sub_eq_iff_eq_add'.1 (H.comm_adjoint hv i hy), map_add, map_smul,
      ih (H.adRaise_mem i hy) hn, zero_add, pow_succ, End.mul_apply, hn, smul_zero]

/-- Lowering is nilpotent on what raising at the same node makes of such a vector. -/
theorem exists_adLower_pow_adRaise (i : I) {μ : I → ℤ} {y : A} (hy : y ∈ adWeight C v k μ)
    (h : ∃ n, (adLower (f i) (k i) ^ n) y = 0) :
    ∃ n, (adLower (f i) (k i) ^ n) (adRaise (e i) (k i) y) = 0 := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n + 1, ?_⟩
  induction n generalizing μ y with
  | zero => simp_all
  | succ n ih =>
    have hc := H.comm_adjoint hv i hy
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add'] at hc
    rw [pow_succ, End.mul_apply] at hn
    rw [pow_succ, End.mul_apply, ← hc, map_sub, map_smul, ih (H.adLower_mem i hy) hn, zero_sub,
      pow_succ, End.mul_apply, hn, smul_zero, neg_zero]

variable (hSe : ∀ i l, i ≠ l → qSerre ℂ (v i) (C.serreExp i l) (e i) (e l) = 0)
  (hSf : ∀ i l, i ≠ l → qSerre ℂ (v i) (C.serreExp i l) (f i) (f l) = 0)
include hSe hSf

omit hSf in
/-- Raising keeps a vector integrable. -/
theorem adRaise_mem_adIntegrable (l : I) {μ : I → ℤ} {y : A}
    (hy : y ∈ adIntegrable C v k e f μ) :
    adRaise (e l) (k l) y ∈ adIntegrable C v k e f (μ + Pi.single l 1) := by
  rw [mem_adIntegrable] at hy ⊢
  refine ⟨H.adRaise_mem l hy.1, fun i => ?_⟩
  rcases eq_or_ne i l with rfl | h
  · refine ⟨?_, H.exists_adLower_pow_adRaise hv i hy.1 (hy.2 i).2⟩
    obtain ⟨n, hn⟩ := (hy.2 i).1
    exact ⟨n, by rw [← End.mul_apply, ← pow_succ, pow_succ', End.mul_apply, hn, map_zero]⟩
  have hsplit : adRaise (e l) (k l) y =
      ((v l ^ C.toWeight μ l : ℂˣ) : ℂ) • (e l * ((k l)⁻¹ : Aˣ) * y) - y *
          (e l * ((k l)⁻¹ : Aˣ)) := by
    rw [adRaise_apply, sub_mul, mul_assoc y, mul_assoc (e l) _ y,
      inv_mul_smul (mem_adWeight.1 hy.1 l), mul_smul_comm, smul_smul, Units.mul_inv, one_smul,
      mul_assoc]
  have hsub : ∀ (T : End ℂ A) (a b : A), (∃ n, (T ^ n) a = 0) → (∃ n, (T ^ n) b = 0) →
      ∀ s : ℂ, ∃ n, (T ^ n) (s • a - b) = 0 := fun T a b ha hb s => by
    have : s • a - b ∈ T.maxGenEigenspace 0 :=
      sub_mem (Submodule.smul_mem _ _ (by simpa using ha)) (by simpa using hb)
    simpa using this
  have hR := H.exists_adRaise_pow_e_inv h (hSe i l h)
  have hL : ∃ n, (adLower (f i) (k i) ^ n) (e l * ((k l)⁻¹ : Aˣ)) = 0 :=
    ⟨1, by rw [pow_one, H.adLower_e_inv h]⟩
  rw [hsplit]
  refine ⟨hsub _ _ _ ?_ ?_ _, hsub _ _ _ ?_ ?_ _⟩
  · exact exists_pow_mul_eq_zero (κ' := 1) (c' := 1) (adRaise_mul (e i) (k i))
      (H.adRaise_adCartan i) (fun y => by simp) hR (hy.2 i).1
  · exact exists_pow_mul_eq_zero (κ' := 1) (c' := 1) (adRaise_mul (e i) (k i))
      (H.adRaise_adCartan i) (fun y => by simp) (hy.2 i).1 hR
  · exact exists_pow_mul_eq_zero (κ := 1) (c := 1) (adLower_mul (f i) (k i)) (fun y => by simp)
      (H.adLower_adCartan_inv i) hL (hy.2 i).2
  · exact exists_pow_mul_eq_zero (κ := 1) (c := 1) (adLower_mul (f i) (k i)) (fun y => by simp)
      (H.adLower_adCartan_inv i) (hy.2 i).2 hL

omit hSe in
/-- Lowering keeps a vector integrable. -/
theorem adLower_mem_adIntegrable (l : I) {μ : I → ℤ} {y : A}
    (hy : y ∈ adIntegrable C v k e f μ) :
    adLower (f l) (k l) y ∈ adIntegrable C v k e f (μ - Pi.single l 1) := by
  rw [mem_adIntegrable] at hy ⊢
  refine ⟨H.adLower_mem l hy.1, fun i => ?_⟩
  rcases eq_or_ne i l with rfl | h
  · refine ⟨H.exists_adRaise_pow_adLower hv i hy.1 (hy.2 i).1, ?_⟩
    obtain ⟨n, hn⟩ := (hy.2 i).2
    exact ⟨n, by rw [← End.mul_apply, ← pow_succ, pow_succ', End.mul_apply, hn, map_zero]⟩
  have hsplit : adLower (f l) (k l) y =
      f l * y - (((v l ^ C.toWeight μ l)⁻¹ : ℂˣ) : ℂ) • (y * f l) := by
    rw [adLower_apply, inv_mul_smul (mem_adWeight.1 hy.1 l), smul_mul_assoc, mul_assoc,
      Units.inv_mul_cancel_left]
  have hR : ∃ n, (adRaise (e i) (k i) ^ n) (f l) = 0 := ⟨1, by rw [pow_one, H.adRaise_f h]⟩
  have hL := H.exists_adLower_pow h (H.f_mem l)
    (by rw [C.toWeight_neg, Pi.neg_apply, toWeight_single_apply]) (hSf i l h)
  have hsub : ∀ (T : End ℂ A) (a b : A), (∃ n, (T ^ n) a = 0) → (∃ n, (T ^ n) b = 0) →
      ∀ s : ℂ, ∃ n, (T ^ n) (a - s • b) = 0 := fun T a b ha hb s => by
    have : a - s • b ∈ T.maxGenEigenspace 0 :=
      sub_mem (by simpa using ha) (Submodule.smul_mem _ _ (by simpa using hb))
    simpa using this
  rw [hsplit]
  refine ⟨hsub _ _ _ ?_ ?_ _, hsub _ _ _ ?_ ?_ _⟩
  · exact exists_pow_mul_eq_zero (κ' := 1) (c' := 1) (adRaise_mul (e i) (k i))
      (H.adRaise_adCartan i) (fun y => by simp) hR (hy.2 i).1
  · exact exists_pow_mul_eq_zero (κ' := 1) (c' := 1) (adRaise_mul (e i) (k i))
      (H.adRaise_adCartan i) (fun y => by simp) (hy.2 i).1 hR
  · exact exists_pow_mul_eq_zero (κ := 1) (c := 1) (adLower_mul (f i) (k i)) (fun y => by simp)
      (H.adLower_adCartan_inv i) hL (hy.2 i).2
  · exact exists_pow_mul_eq_zero (κ := 1) (c := 1) (adLower_mul (f i) (k i)) (fun y => by simp)
      (H.adLower_adCartan_inv i) (hy.2 i).2 hL

/-- The integrable part carries a string at each node. -/
theorem string_integrable (hC : C.IsFiniteType) (i : I) :
    WeightString (v i) (adIntegrable C v k e f) (Pi.single i 1) (corootHom C i)
      (adRaise (e i) (k i)) (adLower (f i) (k i)) where
  indep := (iSupIndep_adWeight hC hv H.k_comm).mono adIntegrable_le
  ev_root := by rw [corootHom_apply, toWeight_single_apply, C.cartan_diag]
  raise_mem _ _ hy := H.adRaise_mem_adIntegrable hv hSe i hy
  lower_mem _ _ hy := H.adLower_mem_adIntegrable hv hSf i hy
  comm _ _ hy := H.comm_adjoint hv i (adIntegrable_le _ hy)
  raise_nilpotent _ _ hy := ((mem_adIntegrable.1 hy).2 i).1
  lower_nilpotent _ _ hy := ((mem_adIntegrable.1 hy).2 i).2

/-- **The degree one system of an adjoint action.** -/
theorem degreeOne (hC : C.IsFiniteType) (X : I → A)
    (hX : ∀ i, X i ∈ adIntegrable C v k e f (-Pi.single i 1))
    (hEX : ∀ i l, i ≠ l → e i * X l = X l * e i) (hFX : ∀ i, adLower (f i) (k i) (X i) = 0)
    (hFH : ∀ i l, ∃ c : ℂ, adLower (f i) (k i) (adRaise (e l) (k l) (X l)) = c • X i) :
    DegreeOne C v (adIntegrable C v k e f) (fun i => adRaise (e i) (k i))
      (fun i => adLower (f i) (k i)) X where
  string := H.string_integrable hv hSe hSf hC
  comm_ne _ _ h _ y _ := H.comm_adjoint_ne h y
  not_root := hv
  X_mem := hX
  E_X i l h := by rw [adRaise_apply, hEX i l h, sub_self, zero_mul]
  F_X := hFX
  F_H := hFH

end ChevalleyTriples

end QuantumAffine
