import Canon.Lemmas.QuantumAffine.Borel.DegreeTwo
import Canon.Lemmas.QuantumAffine.Borel.Nonvanishing
import Canon.Lemmas.RootSystem.RootNorm

/-!
# The Drinfeld–Jimbo relations of the node zero

In the quantum loop algebra of an indecomposable datum of finite type, `q` not a root of unity,
the elements `e₀`, `f₀` along any path to the highest root agree up to one factor with those
along any other path, and satisfy the Drinfeld–Jimbo relations with the generators of the other
nodes.

## Main statements

* `QuantumGroup.QuantumAffine.exists_toLoop_eq_smul`: the paths give proportional elements.
* `QuantumGroup.QuantumAffine.exists_toLoop_commutator_zero`: `[e₀, f₀]`.
* `QuantumGroup.QuantumAffine.toLoop_qSerre_x_eZero`, `toLoop_qSerre_eZero_x` and their `f`
  versions: the Serre relations at the node zero.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {A : Type*} [Ring A] [Algebra ℂ A]
  {π : QuantumAffine C q →ₐ[ℂ] A}

/-- An identity of the quantum loop algebra holds at central charge one. -/
theorem map_eq_of_toLoop (hπ : π (cHalf C q 1) = 1) {u v : QuantumAffine C q}
    (h : toLoop C q u = toLoop C q v) : π u = π v :=
  sub_eq_zero.1 (by rw [← map_sub]; exact map_eq_zero_of_toLoop hπ (by rw [map_sub, h, sub_self]))

/-- The parameters of the nodes are not roots of unity. -/
theorem not_isOfFinOrder_qPow (hq : ¬ IsOfFinOrder q) (i : I) : ¬ IsOfFinOrder (qPow C q i) :=
  fun h => hq (h.of_pow (C.d_pos i).ne')

/-- The quantum Serre element of multiples. -/
theorem qSerre_smul_smul_eq {B : Type*} [Ring B] [Algebra ℂ B] (v : ℂˣ) (n : ℕ) (a b : ℂ)
    (x y : B) : qSerre ℂ v n (a • x) (b • y) = (a ^ n * b) • qSerre ℂ v n x y := by
  simp only [qSerre, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ n := Finset.mem_range_succ_iff.1 hl
  rw [smul_pow, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm, smul_smul, smul_smul]
  congr 1
  rw [← pow_sub_mul_pow a hl']
  ring

variable [Fintype I] [DecidableEq I]

/-- The top vector as `e₀ k_θ` in units. -/
theorem map_eZero_kTheta (l : List I) (j : I) :
    π (eZero C q l j * kTheta C q l j 1) =
        π (eZero C q l j) *
          (Units.map (π : QuantumAffine C q →* A) (kWeight C q (pathSum l j)) : A) ∧
      π (eZero C q l j) = π (eZero C q l j * kTheta C q l j 1) *
        π (kWeight C q (-pathSum l j) : QuantumAffine C q) := by
  refine ⟨by rw [map_mul, kTheta_one]; rfl, ?_⟩
  rw [← map_mul, kTheta_one, mul_assoc, kWeight_mul_neg, mul_one]

section Central

variable (hπ : π (cHalf C q 1) = 1) (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
  (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) {l : List I} {j : I} (hpath : IsHighestRootPath C l j)
include hπ hC hind hq hpath

/-- `f_i` and `e₀` commute. -/
theorem map_x_neg_mul_eZero (i : I) :
    π (x C q (-1) i 0) * π (eZero C q l j) = π (eZero C q l j) * π (x C q (-1) i 0) := by
  obtain ⟨-, hZ, hlow⟩ := top_lowering hπ hC hind hq hpath
  have h := (adLower_eq_zero_iff hZ i _).1 (hlow i)
  have hk := map_kWeight_mul_x π (-pathSum l j) (-1) i
  simp only [CartanDatum.toWeight_neg, Pi.neg_apply, neg_neg, Units.val_neg, Units.val_one,
    neg_mul_neg, one_mul] at h hk
  rw [(map_eZero_kTheta l j).2, ← mul_assoc, h, smul_mul_assoc, mul_assoc, mul_assoc, hk,
    mul_smul_comm]

/-- **The Serre relation of `e_i` and `e₀`.** -/
theorem qSerre_x_eZero (i : I) {n : ℕ} (hn : C.toWeight C.highestRoot i = n) :
    qSerre ℂ (qPow C q i) (n + 1) (π (x C q 1 i 0)) (π (eZero C q l j)) = 0 := by
  obtain ⟨h1, hZw, hlow⟩ := top_lowering hπ hC hind hq hpath
  have D := degreeOne_lowering hπ hC hq
  set Z := π (eZero C q l j * kTheta C q l j 1) with hZdef
  set K := Units.map (π : QuantumAffine C q →* A) (kWeight C q (pathSum l j)) with hK
  have hZe : Z = π (eZero C q l j) * K := (map_eZero_kTheta l j).1
  have hg : (kImage π i : A) * π (x C q 1 i 0) =
      ((qPow C q i ^ (2 : ℤ) : ℂˣ) : ℂ) • (π (x C q 1 i 0) * kImage π i) := by
    simpa [C.cartan_diag] using (chevalleyTriples π).k_mul_e i i
  have hKe : (K : A) * π (x C q 1 i 0) =
      ((qPow C q i ^ (n : ℤ) : ℂˣ) : ℂ) • (π (x C q 1 i 0) * K) := by
    have h := map_kWeight_mul_x π (pathSum l j) 1 i
    rw [Units.val_one, one_mul, hpath.2, hn] at h
    rw [hK, hpath.2]
    exact h
  have hkill : (adRaise (π (x C q 1 i 0)) (kImage π i) ^ (n + 1)) Z = 0 := by
    by_cases hZ0 : Z = 0
    · rw [hZ0, map_zero]
    have hmem : Z ∈ DegreeOne.part (fun i => adRaise (π (x C q 1 i 0)) (kImage π i))
        (fun i => adLower (π (x C q (-1) i 0)) (kImage π i)) (fun i => π (x C q (-1) i 1))
        (-C.highestRoot) := by
      rw [h1, ← hpath.2]; exact foldr_mem_part D j l
    obtain ⟨p, hp, -, hp1⟩ := (D.string_part i).symm.ev_nonneg_of_raise_eq_zero (hq i) hmem hZ0
      (hlow i)
    simp only [AddMonoidHom.neg_apply, corootHom_apply, CartanDatum.toWeight_neg, Pi.neg_apply,
      neg_neg, hn] at hp
    rwa [Int.natCast_inj.1 hp]
  rw [hZe, adRaise_pow_mul (qPow C q i) _ n hg hKe] at hkill
  exact (Units.mul_left_eq_zero _).1 hkill

omit hq in
/-- **The Serre relation of `e₀` and `e_i` when `θ = α_i`.** -/
theorem qSerre_eZero_x_three (hq : ¬ IsOfFinOrder q) {i : I} (hi : C.highestRoot = Pi.single i 1) :
    qSerre ℂ (qPow C q i) 3 (π (eZero C q l j)) (π (x C q 1 i 0)) = 0 := by
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  have hθ := hC.isGreatest_highestRoot hind
  have hall : ∀ a, a = i := fun a => by
    by_contra ha
    have := hθ.2 (C.single_mem_roots a) a
    simp [hi, ha] at this
  obtain rfl := hall j
  obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun a ha => by
    obtain rfl := hall a
    have h := congrFun hpath.2 a
    have := List.count_pos_iff.2 ha
    simp [pathSum, hi] at h
    omega
  set v := qPow C q j with hv
  set K : A := (((kImage π j)⁻¹ : Aˣ) : A) with hK
  set e := π (x C q 1 j 0) with he
  set y₁ := π (x C q (-1) j 1)
  set y₂ := π (x C q (-1) j 2)
  set H := π (h C q j ⟨1, one_ne_zero⟩) with hH
  have he0 : π (eZero C q [] j) = y₁ * K := by
    rw [eZero, kTheta_neg_one, List.foldr_nil, map_mul, pathSum_nil, hK, kImage_inv_val]
    congr 1
    rw [show (-Pi.single j 1 : I → ℤ) = Pi.single j (-1) by rw [Pi.single_neg]]
    simp [kWeight]
    rw [← Finsupp.single_neg, kMonomial_single, zpow_neg_one]
    rfl
  have hKy : ∀ r, K * π (x C q (-1) j r) = ((v ^ (2 : ℤ) : ℂˣ) : ℂ) • (π (x C q (-1) j r) * K) :=
    fun r => by
      have h := inv_mul_smul (mem_adWeight.1 (map_x_mem_adWeight π (-1) j r) j)
      rwa [Units.val_neg, Units.val_one, neg_one_smul, C.toWeight_neg, Pi.neg_apply,
        ChevalleyTriples.toWeight_single_apply, C.cartan_diag, zpow_neg, inv_inv] at h
  have hKe : K * e = (((v ^ (2 : ℤ))⁻¹ : ℂˣ) : ℂ) • (e * K) := by
    have h := inv_mul_smul ((chevalleyTriples π).k_mul_e j j)
    rwa [C.cartan_diag] at h
  have hKH : K * H = H * K := by
    rw [hK, kImage_inv_val, hH, ← map_mul, (commute_k_of_commute (k_mul_h_comm j j _) (-1)).eq,
      map_mul]
  rw [he0]
  -- three twisted commutators with `e₀`, the last one zero
  have hD1 : e * (y₁ * K) - ((v ^ (2 : ℤ) : ℂˣ) : ℂ) • (y₁ * K * e) = H := by
    rw [mul_assoc y₁, hKe, mul_smul_comm, smul_smul, Units.mul_inv, one_smul,
      hH, ← adRaise_lowering hπ hqi j, adRaise_apply, sub_mul, hK]
    simp only [mul_assoc]
    rfl
  obtain ⟨c, hD2⟩ : ∃ c : ℂ, H * (y₁ * K) - (y₁ * K) * H = c • (y₂ * K) := by
    have hh := map_h_commutator_x hπ (-1) j j ⟨1, one_ne_zero⟩ 1
    exact ⟨_, by
      rw [mul_assoc y₁, hKH, ← mul_assoc, ← mul_assoc, ← sub_mul, hh, smul_mul_assoc]; rfl⟩
  have hD3 : y₂ * K * (y₁ * K) - (((v ^ (2 : ℤ))⁻¹ : ℂˣ) : ℂ) • (y₁ * K * (y₂ * K)) = 0 := by
    have hxx := map_x_mul_x_succ (π := π) (-1) j 1
    rw [one_add_one_eq_two, Units.val_neg, Units.val_one, neg_one_mul, zpow_neg] at hxx
    rw [mul_assoc y₂, ← mul_assoc K y₁, hKy, mul_assoc y₁ K, ← mul_assoc K y₂, hKy]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc]
    rw [hxx, ← hv]
    simp only [mul_assoc, smul_mul_assoc, smul_smul, Units.mul_inv, Units.inv_mul, one_smul,
      y₁, sub_self]
  have key := congrArg (c • ·) hD3
  simp only [smul_sub, smul_zero] at key
  rw [← smul_mul_assoc c (y₂ * K), smul_comm c, ← mul_smul_comm c (y₁ * K) (y₂ * K), ← hD2,
    ← hD1] at key
  simp only [qSerre, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp [qBinomial, pow_succ]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, mul_assoc]
    at key ⊢
  linear_combination (norm := (match_scalars <;> simp <;> field_simp <;> ring)) (-1 : ℂ) • key

end Central

section Loop

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  {l : List I} {j : I} (hpath : IsHighestRootPath C l j)

omit [Fintype I] [DecidableEq I] in
/-- The units of the exchange. -/
theorem kImage_swapHom (hπ : π (cHalf C q 1) = 1) (i : I) :
    kImage (swapHom hπ) i = (kImage π i)⁻¹ :=
  Units.ext (by rw [kImage_val, swapHom_k, kImage_inv_val])

include hC hind hq hpath

/-- The exchange carries `e₀` to a multiple of `f₀`, the same for all paths. -/
theorem swapHom_eZero (hπ : π (cHalf C q 1) = 1) :
    π (fZero C q l j) =
      ((∏ i, (qPow C q i ^ C.toWeight C.highestRoot i) ^ C.highestRoot i : ℂˣ) : ℂ) •
        swapHom hπ (eZero C q l j) := by
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  obtain ⟨h1, hw, -⟩ := top_raising hπ hC hind hqi hpath
  rw [kTheta_neg_one, fZero, kTheta_one, ← mul_assoc, kWeight_neg_mul, one_mul] at h1 hw
  have hfold : swapHom hπ (l.foldr (wOperator C q (-1)) (x C q (-1) j 1)) =
      π (l.foldr (wOperator C q 1) (x C q 1 j (-1))) := by
    simp [map_foldr_lowering, map_foldr_raising, kImage_swapHom]
  have hk : ∀ ν : I →₀ ℤ, swapHom hπ (kMonomial C q ν : QuantumAffine C q) =
      π (kMonomial C q (-ν) : QuantumAffine C q) := by
    intro ν
    induction ν using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [neg_add, kMonomial_add, Units.val_mul, map_mul, ha, hb, kMonomial_add,
        Units.val_mul, map_mul]
    | single i n =>
      rw [← Finsupp.single_neg, kMonomial_single, kMonomial_single]
      have h := congrArg (fun u : Aˣ => ((u ^ n : Aˣ) : A)) (kImage_swapHom hπ i)
      simp only [kImage, inv_zpow', ← map_zpow] at h
      exact h
  have hkθ : swapHom hπ (kTheta C q l j (-1)) = π (kTheta C q l j 1) := by
    rw [kTheta, kTheta, hk]
    congr 3
    ext a
    simp
  rw [eZero, map_mul, hfold, hkθ, fZero, map_mul, kTheta_one, map_kWeight_mul_of_mem π hw, hpath.2]

/-- **Two paths give proportional generators of the node zero**, with one factor for both. -/
theorem exists_toLoop_eq_smul {l' : List I} {j' : I} (hpath' : IsHighestRootPath C l' j') :
    ∃ c : ℂ, c ≠ 0 ∧ toLoop C q (eZero C q l' j') = c • toLoop C q (eZero C q l j) ∧
      toLoop C q (fZero C q l' j') = c • toLoop C q (fZero C q l j) := by
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  have hπ := CategoryO.toLoop_cHalf_one C q
  have D := degreeOne_lowering hπ hC hqi
  have hX : ∀ i, toLoop C q (x C q (-1) i 1) ≠ 0 := fun i => by
    simpa using toLoop_x_neg_pow_ne_zero hC hq i 1 1
  obtain ⟨hm, hm0, -⟩ := D.foldr_F hC hX j l hpath.1
  obtain ⟨hm', hm0', -⟩ := D.foldr_F hC hX j' l' hpath'.1
  rw [hpath.2, ← (top_lowering hπ hC hind hqi hpath).1] at hm
  rw [← (top_lowering hπ hC hind hqi hpath).1] at hm0
  rw [hpath'.2, ← (top_lowering hπ hC hind hqi hpath').1] at hm'
  rw [← (top_lowering hπ hC hind hqi hpath').1] at hm0'
  rw [D.part_eq_span hC (neg_ne_zero.2 (CartanDatum.ne_zero_of_mem_roots
    (hC.isGreatest_highestRoot hind).1)) hm hm0, Submodule.mem_span_singleton] at hm'
  obtain ⟨c, hc⟩ := hm'
  have hc0 : c ≠ 0 := fun h => hm0' (by rw [← hc, h, zero_smul])
  have he : toLoop C q (eZero C q l' j') = c • toLoop C q (eZero C q l j) := by
    rw [(map_eZero_kTheta l' j').2, ← hc, smul_mul_assoc, hpath'.2, ← hpath.2,
      ← (map_eZero_kTheta l j).2]
  refine ⟨c, hc0, he, ?_⟩
  rw [swapHom_eZero hC hind hq hpath hπ, swapHom_eZero hC hind hq hpath' hπ,
    map_eq_of_toLoop (swapHom_cHalf hπ 1) (v := c • eZero C q l j) (by rw [map_smul, he]), map_smul,
    smul_comm]

/-- **`[e₀, f₀]` is a nonzero multiple of `k₀ - k₀⁻¹`.** -/
theorem exists_toLoop_commutator_zero : ∃ lam : ℂ, lam ≠ 0 ∧
    toLoop C q (eZero C q l j) * toLoop C q (fZero C q l j) -
        toLoop C q (fZero C q l j) * toLoop C q (eZero C q l j) =
      lam • (toLoop C q (kTheta C q l j (-1)) - toLoop C q (kTheta C q l j 1)) := by
  obtain ⟨l₀, j₀, lam, hlam, h₀, hcom⟩ :=
    exists_path_commutator.{0} hC hind (not_isOfFinOrder_qPow (C := C) hq)
  obtain ⟨c, hc0, he, hf⟩ := exists_toLoop_eq_smul hC hind hq h₀ hpath
  refine ⟨c * c * lam, mul_ne_zero (mul_ne_zero hc0 hc0) hlam, ?_⟩
  rw [he, hf, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub,
    hcom _ _ (CategoryO.toLoop_cHalf_one C q), smul_smul]
  congr 3 <;> simp [kTheta, hpath.2, h₀.2]

/-- `f_i` and `e₀` commute in the quantum loop algebra. -/
theorem toLoop_x_neg_mul_eZero (i : I) :
    toLoop C q (x C q (-1) i 0) * toLoop C q (eZero C q l j) =
      toLoop C q (eZero C q l j) * toLoop C q (x C q (-1) i 0) :=
  map_x_neg_mul_eZero (CategoryO.toLoop_cHalf_one C q) hC hind (not_isOfFinOrder_qPow hq) hpath i

/-- `e_i` and `f₀` commute in the quantum loop algebra. -/
theorem toLoop_x_pos_mul_fZero (i : I) :
    toLoop C q (x C q 1 i 0) * toLoop C q (fZero C q l j) =
      toLoop C q (fZero C q l j) * toLoop C q (x C q 1 i 0) := by
  have hπ := CategoryO.toLoop_cHalf_one C q
  have h := map_x_neg_mul_eZero (swapHom_cHalf hπ 1) hC hind (not_isOfFinOrder_qPow hq) hpath i
  rw [swapHom_x, neg_neg, neg_zero] at h
  rw [swapHom_eZero hC hind hq hpath hπ, mul_smul_comm, smul_mul_assoc, h]

/-- The Serre relation of `e_i` and `e₀` in the quantum loop algebra. -/
theorem toLoop_qSerre_x_eZero (i : I) {n : ℕ} (hn : C.toWeight C.highestRoot i = n) :
    qSerre ℂ (qPow C q i) (n + 1) (toLoop C q (x C q 1 i 0)) (toLoop C q (eZero C q l j)) = 0 :=
  qSerre_x_eZero (CategoryO.toLoop_cHalf_one C q) hC hind (not_isOfFinOrder_qPow hq) hpath i hn

/-- The Serre relation of `f_i` and `f₀` in the quantum loop algebra. -/
theorem toLoop_qSerre_x_fZero (i : I) {n : ℕ} (hn : C.toWeight C.highestRoot i = n) :
    qSerre ℂ (qPow C q i) (n + 1) (toLoop C q (x C q (-1) i 0))
      (toLoop C q (fZero C q l j)) = 0 := by
  have hπ := CategoryO.toLoop_cHalf_one C q
  have h := qSerre_x_eZero (swapHom_cHalf hπ 1) hC hind (not_isOfFinOrder_qPow hq) hpath i hn
  rw [swapHom_x, neg_zero] at h
  rw [swapHom_eZero hC hind hq hpath hπ, ← one_smul ℂ (toLoop C q (x C q (-1) i 0)),
    qSerre_smul_smul_eq, h, smul_zero]

/-- **The Serre relation of `e₀` and `e_i` in the quantum loop algebra**: `(θ,θ) = 2 d₀` and
`(θ,α_i) = m d₀`. -/
theorem toLoop_qSerre_eZero_x (i : I) {d₀ m : ℕ} (hd : C.rootNorm C.highestRoot = 2 * d₀)
    (hm : (C.d i : ℤ) * C.toWeight C.highestRoot i = m * d₀) :
    qSerre ℂ (q ^ d₀) (m + 1) (toLoop C q (eZero C q l j)) (toLoop C q (x C q 1 i 0)) = 0 := by
  have hπ := CategoryO.toLoop_cHalf_one C q
  have hqi := not_isOfFinOrder_qPow (C := C) hq
  have hθ := hC.isGreatest_highestRoot hind
  have hd0 : 0 < (d₀ : ℤ) := by
    have := hC C.highestRoot (CartanDatum.ne_zero_of_mem_roots hθ.1)
    omega
  have hdi : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hle : (C.d i : ℤ) ≤ d₀ := by
    have := hC.rootNorm_le_rootNorm_highestRoot C hind (C.single_mem_roots i)
    rw [C.rootNorm_single, hd] at this
    omega
  have hm2 : m ≤ 2 := by
    have h := hC.form_toWeight_sq_le C.highestRoot (Pi.single i 1)
    rw [C.form_toWeight_comm, C.form_single_left, hm] at h
    rw [hd, C.rootNorm_single] at h
    by_contra hm3
    have hm3' : (3 : ℤ) ≤ m := by omega
    nlinarith [mul_le_mul hm3' hm3' (by norm_num) (by positivity), mul_pos hd0 hd0,
      mul_le_mul_of_nonneg_left hle hd0.le]
  interval_cases m
  · have hk : C.toWeight C.highestRoot i = 0 := by
      rcases mul_eq_zero.1 (show (C.d i : ℤ) * C.toWeight C.highestRoot i = 0 by simpa using hm)
        with h | h
      · omega
      · exact h
    have h := toLoop_qSerre_x_eZero hC hind hq hpath i (n := 0) (by exact_mod_cast hk)
    simp only [qSerre, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h ⊢
    simp [qBinomial] at h ⊢
    linear_combination (norm := module) (-1 : ℂ) • h
  · have hpos : 0 < C.toWeight C.highestRoot i := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos hdi.le (not_lt.1 h)
      push_cast at hm
      omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hpos.le
    have hv : q ^ d₀ = qPow C q i ^ C.toWeight C.highestRoot i := by
      rw [qPow, ← zpow_natCast q, ← zpow_natCast q, ← zpow_mul, hm]
      simp
    rw [hv]
    exact qSerre_eZero_x hπ hC hqi (fun a => by
        simpa using toLoop_x_pos_pow_ne_zero hC hq a 1 1) hind hpos
      (by rw [hd, mul_assoc, hm]; simp) hpath
      fun a => by simpa [pow_two] using toLoop_x_neg_pow_ne_zero hC hq a 1 2
  · have hi : C.highestRoot = Pi.single i 1 := sub_eq_zero.1 <| by
      by_contra h
      have h' := hC _ h
      rw [C.rootNorm_sub, C.form_toWeight_comm, C.form_single_left, C.rootNorm_single, hd, hm] at h'
      push_cast at h'
      omega
    have hdd : d₀ = C.d i := by
      rw [hi, C.rootNorm_single] at hd
      omega
    rw [hdd]
    exact qSerre_eZero_x_three hπ hC hind hpath hq hi

/-- The Serre relation of `f₀` and `f_i` in the quantum loop algebra. -/
theorem toLoop_qSerre_fZero_x (i : I) {d₀ m : ℕ} (hd : C.rootNorm C.highestRoot = 2 * d₀)
    (hm : (C.d i : ℤ) * C.toWeight C.highestRoot i = m * d₀) :
    qSerre ℂ (q ^ d₀) (m + 1) (toLoop C q (fZero C q l j)) (toLoop C q (x C q (-1) i 0)) = 0 := by
  have hπ := CategoryO.toLoop_cHalf_one C q
  have h0 : toLoop C q (qSerre ℂ (q ^ d₀) (m + 1) (eZero C q l j) (x C q 1 i 0)) = 0 := by
    rw [map_qSerre]; exact toLoop_qSerre_eZero_x hC hind hq hpath i hd hm
  have h := map_eq_zero_of_toLoop (swapHom_cHalf hπ 1) h0
  rw [map_qSerre, swapHom_x, neg_zero] at h
  rw [swapHom_eZero hC hind hq hpath hπ, ← one_smul ℂ (toLoop C q (x C q (-1) i 0)),
    qSerre_smul_smul_eq, h, smul_zero]

end Loop

end QuantumGroup.QuantumAffine
