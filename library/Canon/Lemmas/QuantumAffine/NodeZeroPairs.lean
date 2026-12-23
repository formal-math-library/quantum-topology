import Canon.Lemmas.QuantumAffine.Borel.Nonvanishing
import Canon.Lemmas.QuantumAffine.LoopExistence.TopVectors
import Canon.Lemmas.QuantumAffine.NodeZeroIndependence
import Canon.Lemmas.QuantumAffine.TensorRestriction
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.QuantumGroup.QuantumAffineTransferMatrix

/-!
# The pairs of generators of the node `0`

For `C` indecomposable of finite type and `q` generic, every path to the highest root gives a pair
`e₀`, `f₀` of generators of the node `0` of the quantum loop algebra, and two pairs differ by a
scalar and its inverse.

## Main statements

* `QuantumGroup.QuantumAffine.exists_isNodeZeroPair_of_path`.
* `QuantumGroup.QuantumAffine.IsNodeZeroPair.exists_eq_smul`.
-/

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)

/-- `k_0 = k_θ⁻¹` along any path. -/
theorem coe_kZero {l : List I} {j : I} (hpath : IsHighestRootPath C l j) (s : ℤˣ) :
    (Borel.kZero C q s : QuantumLoop C q) = toLoop C q (kTheta C q l j (-s)) := by
  simp only [Borel.kZero, kTheta, ← hpath.2]
  congr

/-- **`k_0 e_0 k_0⁻¹ = q_0² e_0`**: `k_0` moves `e_0` by `q^{(θ,θ)}`. -/
theorem kZero_mul_eZero {l : List I} {j : I} (hpath : IsHighestRootPath C l j) :
    (Borel.kZero C q 1 : QuantumLoop C q) * toLoop C q (eZero C q l j) =
      ((q ^ C.rootNorm C.highestRoot : ℂˣ) : ℂ) •
        (toLoop C q (eZero C q l j) * (Borel.kZero C q 1 : QuantumLoop C q)) := by
  have hmem : eZero C q l j ∈ adWeight C (qPow C q) (kImage (AlgHom.id ℂ (QuantumAffine C q)))
      (-pathSum l j) :=
    mem_adWeight.2 fun i => by
      rw [C.toWeight_neg, Pi.neg_apply, kImage_val, AlgHom.id_apply]
      exact k_mul_eZero l j i
  have h := map_kWeight_mul_of_mem (AlgHom.id ℂ (QuantumAffine C q)) hmem (-pathSum l j)
  simp only [AlgHom.id_apply] at h
  rw [coe_kZero hpath, kTheta_neg_one, ← map_mul, h, map_smul, map_mul]
  congr 2
  have hsum : ∀ (t : Finset I) (f : I → ℤ), q ^ ∑ i ∈ t, f i = ∏ i ∈ t, q ^ f i := fun t f => by
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]
  rw [← hpath.2, CartanDatum.rootNorm, CartanDatum.form, hsum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [qPow, ← zpow_natCast, ← zpow_mul, ← zpow_mul, C.toWeight_neg, Pi.neg_apply, Pi.neg_apply]
  congr 1
  ring

include hC hq

/-- Inverse monomials in the `k_i` differ in the quantum loop algebra. -/
theorem toLoop_kWeight_ne {ν : I → ℤ} {i : I} (hi : C.toWeight ν i ≠ 0) :
    toLoop C q (kWeight C q (-ν) : QuantumAffine C q) ≠
      toLoop C q (kWeight C q ν : QuantumAffine C q) := by
  intro h
  have hx := congrArg (toLoop C q) (kWeight_mul_x (C := C) (q := q) ν (-1) i)
  have hx' := congrArg (toLoop C q) (kWeight_mul_x (C := C) (q := q) (-ν) (-1) i)
  rw [map_mul, map_smul, map_mul] at hx hx'
  rw [h, hx, ← sub_eq_zero, ← sub_smul] at hx'
  refine (smul_eq_zero.1 hx').elim (fun h0 => hi ?_) fun h0 => ?_
  · have h1 := Units.ext (sub_eq_zero.1 h0)
    rw [C.toWeight_neg, Pi.neg_apply, Units.val_neg, Units.val_one] at h1
    have := injective_zpow_iff_not_isOfFinOrder.2
      (fun h' => hq (h'.of_pow (C.d_pos i).ne') : ¬ IsOfFinOrder (qPow C q i)) h1
    omega
  · refine toLoop_x_neg_pow_ne_zero hC hq i 0 1 ?_
    rw [pow_one]
    have hinv : toLoop C q (kWeight C q ν : QuantumAffine C q) *
        toLoop C q (kWeight C q (-ν) : QuantumAffine C q) = 1 := by
      rw [← map_mul, kWeight_mul_neg, map_one]
    rw [← mul_one (toLoop C q (x C q (-1) i 0)), ← hinv, ← mul_assoc, h0, zero_mul]

include hind

/-- The two powers of `k_θ` differ in the quantum loop algebra. -/
theorem toLoop_kTheta_ne {l : List I} {j : I} (hpath : IsHighestRootPath C l j) :
    toLoop C q (kTheta C q l j (-1)) ≠ toLoop C q (kTheta C q l j 1) := by
  obtain ⟨i, hi⟩ : ∃ i, C.toWeight (pathSum l j) i ≠ 0 := by
    by_contra hall
    push Not at hall
    refine CartanDatum.ne_zero_of_mem_roots
      (hpath.2 ▸ (hC.isGreatest_highestRoot hind).1 : pathSum l j ∈ C.roots) ?_
    exact hC.toWeight_injective (by rw [C.toWeight_zero]; exact funext hall)
  rw [kTheta_one, kTheta_neg_one]
  exact toLoop_kWeight_ne hC hq hi

/-- **A pair of generators of the node `0` on every path.** -/
theorem exists_isNodeZeroPair_of_path {l : List I} {j : I} (hpath : IsHighestRootPath C l j) :
    ∃ (e₀ : borel C q) (f₀ : QuantumLoop C q), IsNodeZeroPair C q e₀ f₀ ∧
      ∃ c : ℂˣ, (e₀ : QuantumLoop C q) = (c : ℂ) • toLoop C q (eZero C q l j) := by
  have hqi : ∀ i, ¬ IsOfFinOrder (qPow C q i) := fun i h => hq (h.of_pow (C.d_pos i).ne')
  have hπ := CategoryO.toLoop_cHalf_one C q
  obtain ⟨l₁, j₁, lam, hlam, hpath₁, hcom⟩ := exists_path_commutator.{0} (q := q) hC hind hqi
  obtain ⟨a, ha⟩ := exists_toLoop_eZero_eq_smul hC hind hqi hpath₁ hpath
  obtain ⟨b, hb⟩ := exists_toLoop_fZero_eq_smul hC hind hqi hpath₁ hpath
  obtain ⟨i, hi, -⟩ := C.exists_rootNorm_eq_and_dvd_form (hC.isGreatest_highestRoot hind).1
  set v₀ := q ^ (C.rootNorm C.highestRoot / 2) with hv₀
  have hv : (v₀ : ℂ) - ((v₀⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
    rw [hv₀, hi, Int.mul_ediv_cancel_left _ two_ne_zero, zpow_natCast, Units.val_inv_eq_inv_val]
    exact sub_inv_ne_zero_of_not_isOfFinOrder (hqi i)
  set c : ℂ := ((v₀ : ℂ) - ((v₀⁻¹ : ℂˣ) : ℂ))⁻¹ * (lam * a * b)⁻¹
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero hv)
    (inv_ne_zero (mul_ne_zero (mul_ne_zero hlam a.ne_zero) b.ne_zero))
  let e₀ : borel C q := ⟨c • toLoop C q (eZero C q l j),
    (borel C q).smul_mem (Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, hpath, rfl⟩))) c⟩
  refine ⟨e₀, toLoop C q (fZero C q l j), ⟨l, j, hpath, ⟨Units.mk0 c hc, rfl⟩,
    ⟨1, (one_smul ℂ _).symm⟩, ?_⟩, Units.mk0 c hc, rfl⟩
  rw [← eq_inv_smul_iff₀ hv, coe_kZero hpath, coe_kZero hpath, neg_neg, kTheta_eq_of_path hpath hpath₁,
    kTheta_eq_of_path hpath hpath₁]
  show c • toLoop C q (eZero C q l j) * _ - _ * (c • toLoop C q (eZero C q l j)) = _
  rw [ha, hb]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm ((b : ℂˣ) : ℂ) (c * _), ← smul_sub, hcom _ _ hπ, smul_smul]
  congr 1
  simp only [c, ← hv₀]
  field_simp

/-- **Two pairs differ by a scalar and its inverse.** -/
theorem IsNodeZeroPair.exists_eq_smul {e₀ e₀' : borel C q} {f₀ f₀' : QuantumLoop C q}
    (h : IsNodeZeroPair C q e₀ f₀) (h' : IsNodeZeroPair C q e₀' f₀') :
    ∃ c : ℂˣ, (e₀' : QuantumLoop C q) = (c : ℂ) • (e₀ : QuantumLoop C q) ∧
      f₀' = ((c⁻¹ : ℂˣ) : ℂ) • f₀ := by
  have hqi : ∀ i, ¬ IsOfFinOrder (qPow C q i) := fun i h => hq (h.of_pow (C.d_pos i).ne')
  obtain ⟨l, j, hpath, ⟨a, ha⟩, ⟨b, hb⟩, hcom⟩ := h
  obtain ⟨l', j', hpath', ⟨a', ha'⟩, ⟨b', hb'⟩, hcom'⟩ := h'
  obtain ⟨u, hu⟩ := exists_toLoop_eZero_eq_smul hC hind hqi hpath hpath'
  obtain ⟨w, hw⟩ := exists_toLoop_fZero_eq_smul hC hind hqi hpath hpath'
  have he : (e₀' : QuantumLoop C q) = ((a' * u * a⁻¹ : ℂˣ) : ℂ) • (e₀ : QuantumLoop C q) := by
    rw [ha', hu, ha, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]
  have hf : f₀' = ((b' * w * b⁻¹ : ℂˣ) : ℂ) • f₀ := by
    rw [hb', hw, hb, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]
  refine ⟨_, he, ?_⟩
  obtain ⟨i, hi, -⟩ := C.exists_rootNorm_eq_and_dvd_form (hC.isGreatest_highestRoot hind).1
  have hne : (Borel.kZero C q 1 : QuantumLoop C q) - (Borel.kZero C q (-1) : QuantumLoop C q) ≠ 0 := by
    rw [coe_kZero hpath, coe_kZero hpath, neg_neg, sub_ne_zero]
    exact toLoop_kTheta_ne hC hind hq hpath
  have hcoef : (((q ^ (C.rootNorm C.highestRoot / 2) : ℂˣ) : ℂ) -
      ((q ^ (C.rootNorm C.highestRoot / 2))⁻¹ : ℂˣ))⁻¹ ≠ 0 := by
    rw [hi, Int.mul_ediv_cancel_left _ two_ne_zero, zpow_natCast, Units.val_inv_eq_inv_val]
    exact inv_ne_zero (sub_inv_ne_zero_of_not_isOfFinOrder (hqi i))
  rw [← eq_inv_smul_iff₀ fun h => hcoef (inv_eq_zero.2 h)] at hcom hcom'
  rw [he, hf] at hcom'
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul] at hcom'
  rw [mul_comm (((b' * w * b⁻¹ : ℂˣ) : ℂ)), ← smul_sub, hcom, smul_smul, ← sub_eq_zero, ← sub_smul]
    at hcom'
  have h1 := (smul_eq_zero.1 hcom').resolve_right hne
  rw [← sub_one_mul, mul_eq_zero, or_iff_left hcoef, sub_eq_zero, ← Units.val_mul,
    Units.val_eq_one] at h1
  rw [hf, eq_inv_of_mul_eq_one_right h1]

end QuantumGroup.QuantumAffine
