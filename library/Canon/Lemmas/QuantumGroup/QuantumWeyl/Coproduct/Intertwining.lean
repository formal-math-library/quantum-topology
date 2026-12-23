/-
The R-matrix of quantum `sl₂` followed by two string reversals.
-/
import Canon.Lemmas.QuantumGroup.QuantumWeyl.Coproduct.StringOperator

/-!
# The R-matrix of quantum `sl₂` and string reversals

Let `V`, `W` be integrable modules of quantum `sl₂` at `v = r ^ 4` and let `EM`, `FM`, `TM` be the
operators `E ⊗ T + 1 ⊗ E`, `F ⊗ 1 + T⁻¹ ⊗ F`, `T ⊗ T` on `V ⊗ W`, given by their values on weight
vectors.  Let `R = Q Θ` be the R-matrix, with `Θ = ∑ k, c_k E^k ⊗ F^k` and `Q` multiplying the
product of vectors of weights `m` and `n` by `r ^ (2 m n)`.  For string reversals `w₁`, `w₂`, the
map `(w₁ ⊗ w₂) R` satisfies the same commutation rules with `EM` and `FM` as a string reversal.

* `Crystal.thetaCoeff`: the coefficients `c_k = v^(k choose 2) (v - v⁻¹)^k / [k]!`.
* `Crystal.IsTensorRMatrix`: the conditions on `EM`, `FM`, `TM` and `R`.
* `Crystal.IsTensorRMatrix.apply_lower`, `Crystal.IsTensorRMatrix.apply_raise`: the rules.
-/

namespace Crystal

open QuantumGroup
open scoped TensorProduct

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The coefficient `v^(k choose 2) (v - v⁻¹)^k / [k]!` of `E^k ⊗ F^k` in the quasi R-matrix of
quantum `sl₂`. -/
noncomputable def thetaCoeff (v : Kˣ) (k : ℕ) : K :=
  ((v ^ (k.choose 2) : Kˣ) : K) * ((v : K) - ((v⁻¹ : Kˣ) : K)) ^ k * (qFactorial v k)⁻¹

/-- `c_(k+1) [k+1] = v^k (v - v⁻¹) c_k`. -/
theorem thetaCoeff_succ {v : Kˣ} (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1) (k : ℕ) :
    thetaCoeff v (k + 1) * qInt v ((k : ℤ) + 1) =
      thetaCoeff v k * ((v ^ (k : ℤ) : Kˣ) : K) * ((v : K) - ((v⁻¹ : Kˣ) : K)) := by
  have h1 : qInt v ((k : ℤ) + 1) ≠ 0 := qInt_ne_zero_of_not_root hv (by omega)
  have h2 : qFactorial v k ≠ 0 := qFactorial_ne_zero_of_not_root hv k
  have h3 : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
  simp only [thetaCoeff, h3, qFactorial_succ, pow_add, pow_succ, zpow_natCast, Units.val_mul]
  field_simp

/-- `E^(k+1) F x = F E^(k+1) x + [k+1] [m+k] E^k x` on a vector `x` of weight `m`. -/
theorem IsSl2.raise_pow_succ_lower {v : Kˣ} {E F T : Module.End K V} (h : IsSl2 v E F T) {m : ℤ}
    {x : V} (hx : T x = ((v ^ m : Kˣ) : K) • x) (k : ℕ) :
    (E ^ (k + 1)) (F x) =
      F ((E ^ (k + 1)) x) + (qInt v ((k : ℤ) + 1) * qInt v (m + k)) • (E ^ k) x := by
  induction k with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Module.End.one_apply, Nat.cast_zero, add_zero,
      qInt_one, one_mul]
    rw [← h.comm m x hx, add_sub_cancel]
  | succ k ih =>
    have hw : ∀ j : ℕ, T ((E ^ j) x) = ((v ^ (m + 2 * j) : Kˣ) : K) • (E ^ j) x := by
      intro j
      induction j with
      | zero => simpa using hx
      | succ j ihj =>
        rw [pow_succ', Module.End.mul_apply, h.weight_raise _ _ ihj]
        congr 3
        push_cast
        ring
    have hc := qInt_mul_qInt_sub_cyclic v 1 (-(m + k)) ((k : ℤ) + 2)
    rw [show -(m + (k : ℤ)) - ((k : ℤ) + 2) = -(m + 2 * ((k : ℤ) + 1)) by ring,
      show (k : ℤ) + 2 - 1 = (k : ℤ) + 1 by ring, show 1 - -(m + (k : ℤ)) = m + ((k : ℤ) + 1) by ring,
      qInt_neg, qInt_neg, qInt_one] at hc
    have h' := h.comm _ _ (hw (k + 1))
    rw [sub_eq_iff_eq_add] at h'
    have e1 : ∀ j (y : V), (E ^ (j + 1)) y = E ((E ^ j) y) := fun j y => by
      rw [pow_succ', Module.End.mul_apply]
    rw [e1 (k + 1), ih, map_add, map_smul, h', ← e1 (k + 1), ← e1 k,
      add_comm (qInt v (m + 2 * ((k + 1 : ℕ) : ℤ)) • (E ^ (k + 1)) x), add_assoc, ← add_smul]
    congr 2
    push_cast at hc ⊢
    rw [show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by ring]
    linear_combination (-1 : K) * hc

/-- `EM`, `FM`, `TM` are the operators of quantum `sl₂` on a tensor product and `R` is its
R-matrix, all given by their values on the products of weight vectors. -/
structure IsTensorRMatrix (r : Kˣ) (E₁ F₁ T₁ : Module.End K V) (E₂ F₂ T₂ : Module.End K W)
    (EM FM TM R : Module.End K (V ⊗[K] W)) : Prop where
  /-- The operator `E ⊗ T + 1 ⊗ E`. -/
  raise_tmul : ∀ (x : V) (y : W) (n : ℤ), T₂ y = (((r ^ 4) ^ n : Kˣ) : K) • y →
    EM (x ⊗ₜ[K] y) = (((r ^ 4) ^ n : Kˣ) : K) • (E₁ x ⊗ₜ[K] y) + x ⊗ₜ[K] E₂ y
  /-- The operator `F ⊗ 1 + T⁻¹ ⊗ F`. -/
  lower_tmul : ∀ (x : V) (y : W) (m : ℤ), T₁ x = (((r ^ 4) ^ m : Kˣ) : K) • x →
    FM (x ⊗ₜ[K] y) = F₁ x ⊗ₜ[K] y + (((r ^ 4) ^ (-m) : Kˣ) : K) • (x ⊗ₜ[K] F₂ y)
  /-- The operator `T ⊗ T`. -/
  torus_tmul : ∀ (x : V) (y : W), TM (x ⊗ₜ[K] y) = T₁ x ⊗ₜ[K] T₂ y
  /-- The R-matrix on a product of weight vectors. -/
  rmatrix_tmul : ∀ (x : V) (y : W) (m n : ℤ) (N : ℕ),
    T₁ x = (((r ^ 4) ^ m : Kˣ) : K) • x → T₂ y = (((r ^ 4) ^ n : Kˣ) : K) • y → (E₁ ^ N) x = 0 →
      R (x ⊗ₜ[K] y) = ∑ k ∈ Finset.range N,
        (thetaCoeff (r ^ 4) k * ((r ^ (2 * (m + 2 * k) * (n - 2 * k)) : Kˣ) : K)) •
          ((E₁ ^ k) x ⊗ₜ[K] (F₂ ^ k) y)

variable {r : Kˣ} {E₁ F₁ T₁ w₁ : Module.End K V} {E₂ F₂ T₂ w₂ : Module.End K W}
  {EM FM TM R : Module.End K (V ⊗[K] W)}

/-- The weight of `E^k x`. -/
theorem IsSl2.weight_raise_pow {v : Kˣ} {E F T : Module.End K V} (h : IsSl2 v E F T) {m : ℤ}
    {x : V} (hx : T x = ((v ^ m : Kˣ) : K) • x) (k : ℕ) :
    T ((E ^ k) x) = ((v ^ (m + 2 * k) : Kˣ) : K) • (E ^ k) x := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, h.weight_raise _ _ ih]
    congr 3
    push_cast
    ring

/-- Linear maps on a tensor product of integrable modules that agree on the products of weight
vectors are equal. -/
theorem IsSl2.tmul_ext {U : Type*} [AddCommGroup U] [Module K U] (h₁ : IsSl2 (r ^ 4) E₁ F₁ T₁)
    (h₂ : IsSl2 (r ^ 4) E₂ F₂ T₂) {f g : V ⊗[K] W →ₗ[K] U}
    (hfg : ∀ (x : V) (y : W) (m n : ℤ), T₁ x = (((r ^ 4) ^ m : Kˣ) : K) • x →
      T₂ y = (((r ^ 4) ^ n : Kˣ) : K) • y → f (x ⊗ₜ[K] y) = g (x ⊗ₜ[K] y)) : f = g := by
  refine TensorProduct.ext (h₁.linearMap_ext fun m x hx => h₂.linearMap_ext fun n y hy => ?_)
  exact hfg x y m n hx hy

namespace IsTensorRMatrix

variable (hR : IsTensorRMatrix r E₁ F₁ T₁ E₂ F₂ T₂ EM FM TM R)
  (h₁ : IsSl2 (r ^ 4) E₁ F₁ T₁) (h₂ : IsSl2 (r ^ 4) E₂ F₂ T₂)

include hR h₁ h₂

/-- `R` carries `FM` to the opposite coproduct of `F`. -/
theorem rmatrix_lower {x : V} {y : W} {m n : ℤ} {N : ℕ}
    (hx : T₁ x = (((r ^ 4) ^ m : Kˣ) : K) • x) (hy : T₂ y = (((r ^ 4) ^ n : Kˣ) : K) • y)
    (hN : (E₁ ^ N) x = 0) :
    R (FM (x ⊗ₜ[K] y)) = ∑ k ∈ Finset.range (N + 1),
      (thetaCoeff (r ^ 4) k * ((r ^ (2 * (m + 2 * k) * (n - 2 * k)) : Kˣ) : K)) •
        ((((r ^ 4) ^ (-(n - 2 * k)) : Kˣ) : K) • (F₁ ((E₁ ^ k) x) ⊗ₜ[K] (F₂ ^ k) y) +
          (E₁ ^ k) x ⊗ₜ[K] (F₂ ^ (k + 1)) y) := by
  set v : Kˣ := r ^ 4 with hvdef
  have hN1 : (E₁ ^ (N + 1)) (F₁ x) = 0 := by
    rw [h₁.raise_pow_succ_lower hx N, hN, smul_zero, add_zero, pow_succ',
      Module.End.mul_apply, hN, map_zero, map_zero]
  rw [hR.lower_tmul x y m hx, map_add, map_smul,
    hR.rmatrix_tmul _ _ _ _ _ (h₁.weight_lower m x hx) hy hN1,
    hR.rmatrix_tmul _ _ _ _ _ hx (h₂.weight_lower n y hy)
      (pow_apply_eq_zero_of_le hN (Nat.le_succ N)), Finset.smul_sum]
  -- move the second part of `E^k F x` one step down
  let G : ℕ → V ⊗[K] W := fun k =>
    (thetaCoeff v k * ((r ^ (2 * (m - 2 + 2 * k) * (n - 2 * k)) : Kˣ) : K) *
      (qInt v (k : ℤ) * qInt v (m + k - 1))) • ((E₁ ^ (k - 1)) x ⊗ₜ[K] (F₂ ^ k) y)
  have hsplit : ∀ k : ℕ,
      (thetaCoeff v k * ((r ^ (2 * (m - 2 + 2 * k) * (n - 2 * k)) : Kˣ) : K)) •
          ((E₁ ^ k) (F₁ x) ⊗ₜ[K] (F₂ ^ k) y) =
        (thetaCoeff v k * ((r ^ (2 * (m - 2 + 2 * k) * (n - 2 * k)) : Kˣ) : K)) •
          (F₁ ((E₁ ^ k) x) ⊗ₜ[K] (F₂ ^ k) y) + G k := by
    intro k
    rcases k with _ | k
    · simp [G]
    · rw [h₁.raise_pow_succ_lower hx k, TensorProduct.add_tmul, smul_add,
        ← TensorProduct.smul_tmul', smul_smul]
      simp only [G, Nat.add_sub_cancel]
      congr 3
      push_cast
      ring_nf
  have hG : ∑ k ∈ Finset.range (N + 1), G k = ∑ k ∈ Finset.range (N + 1), G (k + 1) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ _ N]
    simp [G, hN, qInt_zero]
  rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib, hG,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hF : (F₂ ^ k) (F₂ y) = (F₂ ^ (k + 1)) y := by rw [pow_succ, Module.End.mul_apply]
  simp only [G, Nat.add_sub_cancel, hF, smul_add, smul_smul]
  rw [add_assoc, ← add_smul]
  congr 2
  · have e : (v ^ (-(n - 2 * k)) : Kˣ) * r ^ (2 * (m + 2 * k) * (n - 2 * k)) =
        r ^ (2 * (m - 2 + 2 * k) * (n - 2 * k)) := by
      rw [hvdef, ← zpow_natCast r 4, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    rw [← e, Units.val_mul]
    ring
  · simp only [Nat.cast_add, Nat.cast_one, ← hvdef]
    have hs := thetaCoeff_succ h₁.not_root k
    have hq := sub_inv_mul_qInt v (m + k)
    rw [show m + ((k : ℤ) + 1) - 1 = m + k by ring,
      show m - 2 + 2 * ((k : ℤ) + 1) = m + 2 * k by ring,
      show n - 2 * ((k : ℤ) + 1) = n - 2 - 2 * k by ring]
    set P : Kˣ := r ^ (2 * (m + 2 * (k : ℤ)) * (n - 2 - 2 * k)) with hP
    have e1 : r ^ (2 * (m + 2 * (k : ℤ)) * (n - 2 * k)) = v ^ (m + 2 * (k : ℤ)) * P := by
      rw [hP, hvdef, ← zpow_natCast r 4, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    have e2 := val_zpow_mul_val_zpow v (show (k : ℤ) + (m + k) = m + 2 * k by ring)
    have e3 := val_zpow_mul_val_zpow v (show (k : ℤ) + -(m + k) = -m by ring)
    rw [e1, Units.val_mul]
    linear_combination ((P : K) * qInt v (m + k)) * hs +
      (thetaCoeff v k * ((v ^ (k : ℤ) : Kˣ) : K) * (P : K)) * hq +
      (thetaCoeff v k * (P : K)) * e2 - (thetaCoeff v k * (P : K)) * e3

/-- `R` carries `EM` to the opposite coproduct of `E`. -/
theorem rmatrix_raise {x : V} {y : W} {m n : ℤ} {N : ℕ}
    (hx : T₁ x = (((r ^ 4) ^ m : Kˣ) : K) • x) (hy : T₂ y = (((r ^ 4) ^ n : Kˣ) : K) • y)
    (hN : (E₁ ^ N) x = 0) :
    R (EM (x ⊗ₜ[K] y)) = ∑ k ∈ Finset.range N,
      (thetaCoeff (r ^ 4) k * ((r ^ (2 * (m + 2 * k) * (n - 2 * k)) : Kˣ) : K)) •
        ((((r ^ 4) ^ (m + 2 * k) : Kˣ) : K) • ((E₁ ^ k) x ⊗ₜ[K] E₂ ((F₂ ^ k) y)) +
          (E₁ ^ (k + 1)) x ⊗ₜ[K] (F₂ ^ k) y) := by
  set v : Kˣ := r ^ 4 with hvdef
  have hN1 : (E₁ ^ N) (E₁ x) = 0 := by
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hN, map_zero]
  rw [hR.raise_tmul x y n hy, map_add, map_smul,
    hR.rmatrix_tmul _ _ _ _ _ (h₁.weight_raise m x hx) hy hN1,
    hR.rmatrix_tmul _ _ _ _ _ hx (h₂.weight_raise n y hy) hN, Finset.smul_sum]
  -- `F^k E y = E F^k y - [k] [n-k+1] F^(k-1) y`
  let G : ℕ → V ⊗[K] W := fun k =>
    (thetaCoeff v k * ((r ^ (2 * (m + 2 * k) * (n + 2 - 2 * k)) : Kˣ) : K) *
      (qInt v (k : ℤ) * qInt v (n - k + 1))) • ((E₁ ^ k) x ⊗ₜ[K] (F₂ ^ (k - 1)) y)
  have hsplit : ∀ k : ℕ,
      (thetaCoeff v k * ((r ^ (2 * (m + 2 * k) * (n + 2 - 2 * k)) : Kˣ) : K)) •
          ((E₁ ^ k) x ⊗ₜ[K] (F₂ ^ k) (E₂ y)) =
        (thetaCoeff v k * ((r ^ (2 * (m + 2 * k) * (n + 2 - 2 * k)) : Kˣ) : K)) •
          ((E₁ ^ k) x ⊗ₜ[K] E₂ ((F₂ ^ k) y)) - G k := by
    intro k
    rcases k with _ | k
    · simp [G]
    · rw [raise_pow_lower_succ h₂.weight_lower h₂.comm hy k, TensorProduct.tmul_add,
        TensorProduct.tmul_smul, smul_add, smul_smul]
      simp only [G, Nat.add_sub_cancel]
      rw [show n - ((k + 1 : ℕ) : ℤ) + 1 = n - k by push_cast; ring]
      push_cast
      abel
  have hG : ∑ k ∈ Finset.range N, G k = ∑ k ∈ Finset.range N, G (k + 1) := by
    have hlast : G N = 0 := by simp [G, hN]
    have h0 := Finset.sum_range_succ G N
    rw [hlast, add_zero, Finset.sum_range_succ'] at h0
    have hz : G 0 = 0 := by simp [G, qInt_zero]
    rw [hz, add_zero] at h0
    exact h0.symm
  rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_sub_distrib, hG,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hE : (E₁ ^ k) (E₁ x) = (E₁ ^ (k + 1)) x := by rw [pow_succ, Module.End.mul_apply]
  simp only [G, Nat.add_sub_cancel, hE, smul_add, smul_smul]
  rw [add_sub, add_sub_right_comm, ← sub_smul, add_comm]
  congr 2
  · have e : (v ^ (m + 2 * (k : ℤ)) : Kˣ) * r ^ (2 * (m + 2 * (k : ℤ)) * (n - 2 * k)) =
        r ^ (2 * (m + 2 * (k : ℤ)) * (n + 2 - 2 * k)) := by
      rw [hvdef, ← zpow_natCast r 4, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    rw [← e, Units.val_mul]
    ring
  · simp only [Nat.cast_add, Nat.cast_one, ← hvdef]
    have hs := thetaCoeff_succ h₁.not_root k
    have hq := sub_inv_mul_qInt v (n - k)
    rw [show n - ((k : ℤ) + 1) + 1 = n - k by ring,
      show n + 2 - 2 * ((k : ℤ) + 1) = n - 2 * k by ring,
      show m + 2 * ((k : ℤ) + 1) = m + 2 + 2 * k by ring]
    set P : Kˣ := r ^ (2 * (m + 2 * (k : ℤ)) * (n - 2 * k)) with hP
    have e1 : r ^ (2 * (m + 2 + 2 * (k : ℤ)) * (n - 2 * k)) = v ^ (n - 2 * (k : ℤ)) * P := by
      rw [hP, hvdef, ← zpow_natCast r 4, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    set A : K := ((v ^ (n - 2 * (k : ℤ)) : Kˣ) : K)
    have e2 : A * (((v ^ (k : ℤ) : Kˣ) : K) * ((v ^ (-(n - k)) : Kˣ) : K)) = 1 := by
      simp only [A, ← Units.val_mul, ← zpow_add]
      rw [show n - 2 * (k : ℤ) + ((k : ℤ) + -(n - k)) = 0 by ring, zpow_zero, Units.val_one]
    have e3 := val_zpow_mul_val_zpow v (show (k : ℤ) + (n - k) = n by ring)
    rw [e1, Units.val_mul]
    linear_combination (-(A * (P : K) * qInt v (n - k))) * hs -
      (thetaCoeff v k * ((v ^ (k : ℤ) : Kˣ) : K) * A * (P : K)) * hq -
      (thetaCoeff v k * A * (P : K)) * e3 + (thetaCoeff v k * (P : K)) * e2

variable (hw₁ : IsStringReversal r E₁ F₁ T₁ w₁) (hw₂ : IsStringReversal r E₂ F₂ T₂ w₂)

include hw₁ hw₂

/-- `(w₁ ⊗ w₂) R FM = -v EM (w₁ ⊗ w₂) R`. -/
theorem apply_lower (z : V ⊗[K] W) :
    TensorProduct.map w₁ w₂ (R (FM z)) =
      -(((r ^ 4 : Kˣ) : K) • EM (TensorProduct.map w₁ w₂ (R z))) := by
  suffices h : TensorProduct.map w₁ w₂ ∘ₗ R ∘ₗ FM =
      -(((r ^ 4 : Kˣ) : K) • (EM ∘ₗ TensorProduct.map w₁ w₂ ∘ₗ R)) from
    LinearMap.congr_fun h z
  refine h₁.tmul_ext h₂ fun x y m n hx hy => ?_
  obtain ⟨N, hN⟩ := h₁.nilpotent_raise x
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply]
  rw [hR.rmatrix_lower h₁ h₂ hx hy hN,
    hR.rmatrix_tmul x y m n (N + 1) hx hy (pow_apply_eq_zero_of_le hN (Nat.le_succ N)),
    map_sum, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_smul, map_add, TensorProduct.map_tmul, hw₁.apply_lower h₁, pow_succ',
    Module.End.mul_apply, hw₂.apply_lower h₂,
    hR.raise_tmul _ _ _ (hw₂.weight_apply h₂ (weight_pow_lower h₂.weight_lower hy k)),
    TensorProduct.neg_tmul, TensorProduct.tmul_neg, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_neg, smul_add, smul_smul, neg_add]
  congr 2 <;> congr 1 <;> ring

/-- `(w₁ ⊗ w₂) R EM = -v⁻¹ FM (w₁ ⊗ w₂) R`. -/
theorem apply_raise (z : V ⊗[K] W) :
    TensorProduct.map w₁ w₂ (R (EM z)) =
      -((((r ^ 4)⁻¹ : Kˣ) : K) • FM (TensorProduct.map w₁ w₂ (R z))) := by
  suffices h : TensorProduct.map w₁ w₂ ∘ₗ R ∘ₗ EM =
      -((((r ^ 4)⁻¹ : Kˣ) : K) • (FM ∘ₗ TensorProduct.map w₁ w₂ ∘ₗ R)) from
    LinearMap.congr_fun h z
  refine h₁.tmul_ext h₂ fun x y m n hx hy => ?_
  obtain ⟨N, hN⟩ := h₁.nilpotent_raise x
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply]
  rw [hR.rmatrix_raise h₁ h₂ hx hy hN, hR.rmatrix_tmul x y m n N hx hy hN,
    map_sum, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_smul, map_add, TensorProduct.map_tmul, pow_succ', Module.End.mul_apply,
    hw₁.apply_raise h₁, hw₂.apply_raise h₂,
    hR.lower_tmul _ _ _ (hw₁.weight_apply h₁ (h₁.weight_raise_pow hx k)), neg_neg,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_neg, smul_add, smul_smul, neg_add]
  rw [add_comm]
  congr 2 <;> congr 1 <;> ring

end IsTensorRMatrix

end Crystal
