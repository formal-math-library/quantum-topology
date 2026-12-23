/-
Lusztig's operators on a tensor product with a primitive second factor.
-/
import Canon.Lemmas.QuantumGroup.BraidEltConj
import Canon.Lemmas.QuantumGroup.KMatrix.Braid
import Canon.Lemmas.QuantumGroup.KMatrix.GeneratorImages
import Canon.Lemmas.QuantumGroup.QuantumWeyl.Coproduct.AlternatingSum
import Canon.Lemmas.QuantumGroup.SymmetricPair.CoidealGen
import Canon.Lemmas.RootSystem.LongestRotation
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Lusztig's braid element on `m ⊗ n` for a primitive `n`

Let `V`, `W` and `V ⊗ W` be modules over quantum `sl₂` with finitely many weights, the last one
through `Δ E = E ⊗ 1 + K ⊗ E` and `Δ F = F ⊗ K⁻¹ + 1 ⊗ F`, and let `n` be a primitive vector of
`W`.  Then `T (m ⊗ n) = T m ⊗ T n` for every `m`
(`QuantumGroup.IsSl2WeightModule.braidElt_tmul_of_primitive`).  On the objects of `O_int` this
gives `T_w (m ⊗ n) = T_w m ⊗ T_w n` for a reduced word `w` and a weight vector `n` killed by the
`E_j` of the letters `j` of `w` (`QuantumGroup.OIntRep.wordOp_tensor_tmul`): for
`w = i w'` the element `T_(w')⁻¹ E_i` lies in `U⁺` in a positive degree supported on the letters
of `w`, so it kills `n`.

Both sides agree as soon as their difference on the string vectors `m = F^(j) η` vanishes; by
induction on `j` this difference is killed by `Δ F`, so it suffices that it lies in the image of
`Δ E`, and modulo this image both sides are multiples of `F^(a-j) η ⊗ F^(b) n` whose scalars
agree by an alternating sum of Gaussian binomial coefficients.
-/

namespace QuantumGroup

open scoped TensorProduct

universe u

namespace IsSl2WeightModule

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {v : kˣ}
  {E F K K' : Module.End k V} {P : ℤ → Module.End k V}

/-- Linear maps out of a module over quantum `sl₂` with finitely many weights are equal if they
agree on the strings of the primitive vectors. -/
theorem linearMap_ext_string (h : IsSl2WeightModule v E F K K' P) {X : Type*} [AddCommGroup X]
    [Module k X] {A B : V →ₗ[k] X}
    (hAB : ∀ (N : ℕ) (η : V), K η = (v : k) ^ (N : ℤ) • η → E η = 0 → ∀ j, j ≤ N →
      A (dividedPowerB v F j η) = B (dividedPowerB v F j η)) : A = B := by
  refine LinearMap.ext_on (span_dividedPower_apply_primitive_eq_top h.not_root h.K_mul_K'
    h.K'_mul_K h.K_mul_E h.K_mul_F h.E_mul_F h.proj_mul h.proj_finite h.proj_sum h.K_mul_proj) ?_
  rintro _ ⟨n, η, j, hη, hE, rfl⟩
  rcases h.eq_zero_or_exists_nat hη hE with rfl | ⟨N, rfl⟩
  · rw [map_zero, map_zero, map_zero]
  rcases le_or_gt j N with hj | hj
  · exact hAB N η hη hE j hj
  · rw [h.dividedPower_apply_eq_zero hη hE hj, map_zero, map_zero]

/-- A vector of weight `-l`, `l ≥ 0`, that is killed by `F` and lies in the image of `E`
vanishes. -/
theorem eq_zero_of_mem_range_E (h : IsSl2WeightModule v E F K K' P) {z : V} {l : ℕ}
    (hz : K z = (v : k) ^ (-(l : ℤ)) • z) (hF : F z = 0) (hmem : z ∈ LinearMap.range E) :
    z = 0 := by
  obtain ⟨x, rfl⟩ := hmem
  set y := P (-(l : ℤ) - 2) x with hy_def
  have hy : K y = (v : k) ^ (-(l : ℤ) - 2) • y := h.K_proj_apply _ _
  have hEy : E x = E y := by
    have h1 : P (-(l : ℤ)) (E x) = E y := by
      conv_lhs => rw [← sum_proj_apply h.proj_finite h.proj_sum x]
      rw [map_sum, map_sum]
      have h2 : ∀ m : ℤ, P (-(l : ℤ)) (E (P m x)) =
          if m = -(l : ℤ) - 2 then E (P m x) else 0 := fun m => by
        rw [h.proj_apply (n := m + 2)]
        · exact if_congr (by omega) rfl rfl
        · rw [apply_apply_of_mul_eq_smul_mul h.K_mul_E (h.K_proj_apply m x),
            ← zpow_add₀ v.ne_zero, add_comm]
      rw [Finset.sum_congr rfl fun m _ => h2 m, Finset.sum_ite_eq']
      split_ifs with hm
      · rfl
      · have hP : P (-(l : ℤ) - 2) = 0 := by simpa using hm
        rw [hy_def, hP, LinearMap.zero_apply, map_zero]
    rwa [h.proj_apply hz, if_pos rfl] at h1
  obtain ⟨M, -, hFM⟩ := h.exists_dividedPower_eq_zero
  have hdown : ∀ d, d ≤ M → dividedPowerB v F (M - d) y = 0 := by
    intro d
    induction d with
    | zero => exact fun _ => by rw [Nat.sub_zero, hFM M le_rfl, LinearMap.zero_apply]
    | succ d ih =>
      intro hd
      obtain ⟨p, hp, hp'⟩ : ∃ p, M - (d + 1) = p ∧ M - d = p + 1 :=
        ⟨M - (d + 1), rfl, by omega⟩
      have h0 := ih (by omega)
      rw [hp'] at h0
      have h1 := dividedPower_apply_dividedPower_apply h.not_root h.K_mul_K' h.K'_mul_K
        h.K_mul_E h.K_mul_F h.E_mul_F hy 1 (p + 1)
      rw [h0, map_zero, show min 1 (p + 1) + 1 = 2 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
      simp only [Finset.prod_range_zero, Finset.prod_range_one, Nat.sub_zero, dividedPower_one,
        Nat.sub_self, dividedPower_zero, Module.End.one_apply, one_smul, Nat.cast_zero, zero_add,
        qInt_one, inv_one, one_mul, Nat.add_sub_cancel, sub_zero] at h1
      rw [← hEy, dividedPower_succ_apply_eq_zero hF p, zero_add] at h1
      rw [hp]
      exact (smul_eq_zero.mp h1.symm).resolve_left
        (KBinomial.qInt_ne_zero h.not_root (by push_cast; omega))
  have h0 := hdown M le_rfl
  rw [Nat.sub_self, dividedPower_zero, Module.End.one_apply] at h0
  rw [hEy, h0, map_zero]

/-- Modulo the image of `E`, the braid element agrees on the vectors of weight `l ≥ 0` with
`(-1)^l v^l F^(l)`. -/
theorem braidElt_sub_mem_range_E (h : IsSl2WeightModule v E F K K' P) {x : V} {l : ℕ}
    (hx : K x = (v : k) ^ (l : ℤ) • x) :
    braidElt v (dividedPowerB v E) (dividedPowerB v F) P x -
      ((-1 : k) ^ l * (v : k) ^ (l : ℤ)) • dividedPowerB v F l x ∈ LinearMap.range E := by
  obtain ⟨L, hL⟩ := h.exists_isStringSum_proj l x
  rw [h.proj_apply hx, if_pos rfl] at hL
  obtain ⟨η, hη, rfl⟩ := hL
  rw [map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun t _ => ?_
  have hηt : K (η t) = (v : k) ^ ((l + 2 * t : ℕ) : ℤ) • η t := by
    rw [(hη t).2]
    push_cast
    rfl
  rw [h.braidElt_apply_string hηt (hη t).1 (by omega)]
  rcases t with _ | t
  · simp [dividedPower_zero]
  · have hr : dividedPowerB v F (l + (t + 1)) (η (t + 1)) ∈ LinearMap.range E := by
      refine ⟨(qInt v ((t : ℤ) + 1))⁻¹ • dividedPowerB v F (l + (t + 1) + 1) (η (t + 1)), ?_⟩
      rw [map_smul, apply_dividedPower_succ_apply_of_primitive h.not_root h.K_mul_K' h.K'_mul_K
        h.K_mul_E h.K_mul_F h.E_mul_F hηt (hη (t + 1)).1, smul_smul,
        show ((l + 2 * (t + 1) : ℕ) : ℤ) - ((l + (t + 1) : ℕ) : ℤ) = (t : ℤ) + 1 by omega,
        inv_mul_cancel₀ (KBinomial.qInt_ne_zero h.not_root (by omega)), one_smul]
    rw [← Module.End.mul_apply (dividedPowerB v F l),
      dividedPower_mul_dividedPower v F (KBinomial.qFactorial_ne_zero h.not_root _),
      LinearMap.smul_apply, show l + 2 * (t + 1) - (t + 1) = l + (t + 1) by omega]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hr)
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hr))

end IsSl2WeightModule

/-- `[j + i + 1] [j + i choose j] = [i + 1] [j + i + 1 choose j]`. -/
theorem qInt_mul_qBinomial_add {k : Type*} [Field k] {v : kˣ}
    (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (j i : ℕ) :
    qInt v ((j : ℤ) + i + 1) * qBinomial v (j + i) j =
      qInt v ((i : ℤ) + 1) * qBinomial v (j + i + 1) j := by
  have h1 := qBinomial_mul_qFactorial v (show j ≤ j + i by omega)
  have h2 := qBinomial_mul_qFactorial v (show j ≤ j + i + 1 by omega)
  rw [show j + i - j = i by omega] at h1
  rw [show j + i + 1 - j = i + 1 by omega, qFactorial_succ, qFactorial_succ,
    Nat.cast_add] at h2
  refine mul_right_cancel₀ (mul_ne_zero (KBinomial.qFactorial_ne_zero hv j)
    (KBinomial.qFactorial_ne_zero hv i)) ?_
  linear_combination qInt v ((j : ℤ) + i + 1) * h1 - h2

namespace IsSl2WeightModule

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {v : kˣ} {E₁ F₁ K₁ K₁' : Module.End k V} {P₁ : ℤ → Module.End k V}
  {E₂ F₂ K₂ K₂' : Module.End k W} {P₂ : ℤ → Module.End k W}
  {E F K K' : Module.End k (V ⊗[k] W)} {P : ℤ → Module.End k (V ⊗[k] W)}
  (h₁ : IsSl2WeightModule v E₁ F₁ K₁ K₁' P₁) (h₂ : IsSl2WeightModule v E₂ F₂ K₂ K₂' P₂)
  {η : V} {z : W} {a b : ℕ} (hη : K₁ η = (v : k) ^ (a : ℤ) • η) (hEη : E₁ η = 0)
  (hz : K₂ z = (v : k) ^ (b : ℤ) • z) (hEz : E₂ z = 0)

include h₁ h₂ hz

/-- The expansion of `(Δ F)^(l) (F^(j) η ⊗ z)`. -/
theorem dividedPower_apply_string_tmul
    (hF : ∀ x y, F (x ⊗ₜ[k] y) = F₁ x ⊗ₜ[k] K₂' y + x ⊗ₜ[k] F₂ y) (η : V) (j l : ℕ) :
    dividedPowerB v F l (dividedPowerB v F₁ j η ⊗ₜ[k] z) =
      ∑ i ∈ Finset.range (l + 1),
        ((v : k) ^ ((i : ℤ) * (((l - i : ℕ) : ℤ) - b)) * qBinomial v (j + i) j) •
          (dividedPowerB v F₁ (j + i) η ⊗ₜ[k] dividedPowerB v F₂ (l - i) z) := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  induction l with
  | zero => simp [dividedPower_zero, qBinomial_self]
  | succ l ih =>
    have hne : qInt v ((l : ℤ) + 1) ≠ 0 := KBinomial.qInt_ne_zero h₁.not_root (by omega)
    refine smul_right_injective _ hne ?_
    dsimp only
    rw [← LinearMap.smul_apply, ← KBinomial.mul_dividedPower h₁.not_root, Module.End.mul_apply,
      ih, map_sum]
    let A : ℕ → V ⊗[k] W := fun i =>
      (qInt v (i : ℤ) * (v : k) ^ ((l + 1 - i : ℕ) : ℤ) *
          (v : k) ^ ((i : ℤ) * (((l + 1 - i : ℕ) : ℤ) - b)) * qBinomial v (j + i) j) •
        (dividedPowerB v F₁ (j + i) η ⊗ₜ[k] dividedPowerB v F₂ (l + 1 - i) z)
    have hsum : ∑ i ∈ Finset.range (l + 1), A (i + 1) =
        ∑ i ∈ Finset.range (l + 1), A i + A (l + 1) := by
      have h0 := Finset.sum_range_succ A (l + 1)
      rw [Finset.sum_range_succ'] at h0
      simpa [A, qInt_zero] using h0
    have hL : ∀ i ∈ Finset.range (l + 1),
        F (((v : k) ^ ((i : ℤ) * (((l - i : ℕ) : ℤ) - b)) * qBinomial v (j + i) j) •
          (dividedPowerB v F₁ (j + i) η ⊗ₜ[k] dividedPowerB v F₂ (l - i) z)) =
          A (i + 1) + ((v : k) ^ ((i : ℤ) * (((l - i : ℕ) : ℤ) - b)) * qBinomial v (j + i) j *
              qInt v (((l - i : ℕ) : ℤ) + 1)) •
            (dividedPowerB v F₁ (j + i) η ⊗ₜ[k] dividedPowerB v F₂ (l + 1 - i) z) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [map_smul, hF, inv_apply_of_apply_eq_zpow_smul h₂.K'_mul_K
        (apply_dividedPower_apply_of_mul_eq_smul_mul h₂.K_mul_F hz (l - i)),
        ← Module.End.mul_apply F₁, ← Module.End.mul_apply F₂,
        KBinomial.mul_dividedPower h₁.not_root, KBinomial.mul_dividedPower h₁.not_root,
        LinearMap.smul_apply, LinearMap.smul_apply, TensorProduct.smul_tmul_smul,
        TensorProduct.tmul_smul, smul_add, smul_smul, smul_smul,
        show l - i + 1 = l + 1 - i by omega]
      simp only [A, Nat.add_sub_add_right, ← add_assoc]
      congr 2
      have hq := qInt_mul_qBinomial_add h₁.not_root j i
      have e : (v : k) ^ ((i : ℤ) * (((l - i : ℕ) : ℤ) - b)) *
          (v : k) ^ (-((b : ℤ) + ((l - i : ℕ) : ℤ) * (-2))) =
          (v : k) ^ ((l - i : ℕ) : ℤ) * (v : k) ^ (((i : ℤ) + 1) * (((l - i : ℕ) : ℤ) - b)) := by
        rw [← zpow_add₀ hv0, ← zpow_add₀ hv0]
        congr 1
        ring
      push_cast at hq ⊢
      linear_combination (qInt v ((j : ℤ) + i + 1) * qBinomial v (j + i) j) * e +
        ((v : k) ^ ((l - i : ℕ) : ℤ) * (v : k) ^ (((i : ℤ) + 1) * (((l - i : ℕ) : ℤ) - b))) * hq
    rw [Finset.sum_congr rfl hL, Finset.sum_add_distrib, hsum,
      Finset.sum_range_succ _ (l + 1), smul_add, Finset.smul_sum, add_right_comm,
      ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp only [A]
      rw [← add_smul, smul_smul]
      congr 1
      obtain ⟨t, rfl⟩ : ∃ t, l = i + t := ⟨l - i, by omega⟩
      rw [show i + t + 1 - i = t + 1 by omega, show i + t - i = t by omega]
      have ha := qInt_add v (i : ℤ) ((t : ℤ) + 1)
      rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at ha
      have e : (v : k) ^ ((i : ℤ) * ((t : ℤ) - b)) =
          (v : k) ^ (-(i : ℤ)) * (v : k) ^ ((i : ℤ) * ((t : ℤ) + 1 - b)) := by
        rw [← zpow_add₀ hv0]
        congr 1
        ring
      rw [show ((i + t : ℕ) : ℤ) + 1 = (i : ℤ) + ((t : ℤ) + 1) by push_cast; ring, ha]
      push_cast
      linear_combination (qBinomial v (j + i) j * qInt v ((t : ℤ) + 1)) * e
    · simp [A, mul_assoc, smul_smul]

variable (hEF : IsSl2WeightModule v E F K K' P)
  (hE : ∀ x y, E (x ⊗ₜ[k] y) = E₁ x ⊗ₜ[k] y + K₁ x ⊗ₜ[k] E₂ y)
  (hF : ∀ x y, F (x ⊗ₜ[k] y) = F₁ x ⊗ₜ[k] K₂' y + x ⊗ₜ[k] F₂ y)
  (hK : ∀ x y, K (x ⊗ₜ[k] y) = K₁ x ⊗ₜ[k] K₂ y)

include hη hEη hEz hE

/-- The classes of `F^(a-j+e) η ⊗ F^(b-e) z` modulo the image of `Δ E`. -/
theorem mkQ_string_tmul {j : ℕ} (hja : j ≤ a) {e : ℕ} (hej : e ≤ j) (heb : e ≤ b) :
    (LinearMap.range E).mkQ
        (dividedPowerB v F₁ (a - j + e) η ⊗ₜ[k] dividedPowerB v F₂ (b - e) z) =
      ((-1 : k) ^ e * (v : k) ^ ((e : ℤ) * ((a : ℤ) - 2 * j + e + 1)) * qBinomial v j e) •
        (LinearMap.range E).mkQ
          (dividedPowerB v F₁ (a - j) η ⊗ₜ[k] dividedPowerB v F₂ b z) := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  induction e with
  | zero => simp
  | succ e ih =>
    have h0 : (LinearMap.range E).mkQ (E (dividedPowerB v F₁ (a - j + e + 1) η ⊗ₜ[k]
        dividedPowerB v F₂ (b - (e + 1) + 1) z)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range_self _ _
    rw [hE, apply_dividedPower_succ_apply_of_primitive h₁.not_root h₁.K_mul_K' h₁.K'_mul_K
        h₁.K_mul_E h₁.K_mul_F h₁.E_mul_F hη hEη,
      apply_dividedPower_succ_apply_of_primitive h₂.not_root h₂.K_mul_K' h₂.K'_mul_K
        h₂.K_mul_E h₂.K_mul_F h₂.E_mul_F hz hEz,
      apply_dividedPower_apply_of_mul_eq_smul_mul h₁.K_mul_F hη (a - j + e + 1),
      TensorProduct.smul_tmul_smul, ← TensorProduct.smul_tmul', map_add, map_smul, map_smul,
      show b - (e + 1) + 1 = b - e by omega, ih (by omega) (by omega), smul_smul,
      show (a : ℤ) - ((a - j + e : ℕ) : ℤ) = (j : ℤ) - e by omega,
      show (b : ℤ) - ((b - (e + 1) : ℕ) : ℤ) = (e : ℤ) + 1 by omega,
      show (a : ℤ) + ((a - j + e + 1 : ℕ) : ℤ) * (-2) = -((a : ℤ) - 2 * j + 2 * e + 2) by omega,
      add_eq_zero_iff_neg_eq, ← neg_smul] at h0
    have hne : (v : k) ^ (-((a : ℤ) - 2 * j + 2 * e + 2)) * qInt v ((e : ℤ) + 1) ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ hv0) (KBinomial.qInt_ne_zero h₁.not_root (by omega))
    rw [show a - j + (e + 1) = a - j + e + 1 by omega]
    refine smul_right_injective _ hne ?_
    dsimp only
    rw [← h0, smul_smul]
    congr 1
    have hb := qInt_mul_qBinomial_succ v j e
    have h1 : (v : k) ^ (-((a : ℤ) - 2 * j + 2 * e + 2)) *
        (v : k) ^ (((e + 1 : ℕ) : ℤ) * ((a : ℤ) - 2 * j + (e + 1 : ℕ) + 1)) =
        (v : k) ^ ((e : ℤ) * ((a : ℤ) - 2 * j + e + 1)) := by
      rw [← zpow_add₀ hv0]
      congr 1
      push_cast
      ring
    rw [pow_succ (-1 : k)]
    linear_combination ((-1 : k) ^ e * qInt v ((e : ℤ) + 1) * qBinomial v j (e + 1)) * h1 +
      ((-1 : k) ^ e * (v : k) ^ ((e : ℤ) * ((a : ℤ) - 2 * j + e + 1))) * hb

/-- For `b < j` the class of `F^(a-j) η ⊗ F^(b) z` modulo the image of `Δ E` vanishes. -/
theorem mkQ_string_tmul_eq_zero {j : ℕ} (hja : j ≤ a) (hbj : b < j) :
    (LinearMap.range E).mkQ (dividedPowerB v F₁ (a - j) η ⊗ₜ[k] dividedPowerB v F₂ b z) = 0 := by
  have h0 : (LinearMap.range E).mkQ (E (dividedPowerB v F₁ (a - j + b + 1) η ⊗ₜ[k] z)) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range_self _ _
  have h1 := mkQ_string_tmul h₁ h₂ hη hEη hz hEz hE hja hbj.le le_rfl
  rw [Nat.sub_self, dividedPower_zero, Module.End.one_apply] at h1
  rw [hE, hEz, TensorProduct.tmul_zero, add_zero,
    apply_dividedPower_succ_apply_of_primitive h₁.not_root h₁.K_mul_K' h₁.K'_mul_K
      h₁.K_mul_E h₁.K_mul_F h₁.E_mul_F hη hEη, ← TensorProduct.smul_tmul', map_smul, h1,
    smul_smul] at h0
  refine (smul_eq_zero.mp h0).resolve_left (mul_ne_zero ?_ (mul_ne_zero ?_ ?_))
  · exact KBinomial.qInt_ne_zero h₁.not_root (by omega)
  · exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (zpow_ne_zero _ v.ne_zero)
  · intro h
    have h2 := qBinomial_mul_qFactorial v hbj.le
    rw [h, zero_mul] at h2
    exact KBinomial.qFactorial_ne_zero h₁.not_root j h2.symm

include hF

/-- The class of `(Δ F)^(l) (F^(j) η ⊗ z)`, `l = a + b - 2 j`, modulo the image of `Δ E`. -/
theorem mkQ_dividedPower_apply_string_tmul {j l : ℕ} (hja : j ≤ a) (hl : l + 2 * j = a + b) :
    (LinearMap.range E).mkQ (dividedPowerB v F l (dividedPowerB v F₁ j η ⊗ₜ[k] z)) =
      ((-1 : k) ^ j * (v : k) ^ ((j : ℤ) * ((a : ℤ) - j + 1))) •
        (LinearMap.range E).mkQ
          (dividedPowerB v F₁ (a - j) η ⊗ₜ[k] dividedPowerB v F₂ b z) := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have hsum := sum_alternating_qBinomial_mul_self v (KBinomial.qFactorial_ne_zero h₁.not_root)
    j (a - j)
  rw [Units.val_zpow_eq_zpow_val, show ((a - j : ℕ) : ℤ) + 1 = (a : ℤ) - j + 1 by omega] at hsum
  rw [← hsum, dividedPower_apply_string_tmul h₁ h₂ hz hF, map_sum, alternatingQSum,
    Finset.sum_smul]
  simp only [map_smul]
  refine Eq.trans (Finset.sum_filter_of_ne (p := fun i => a ≤ i + 2 * j ∧ j + i ≤ a)
    fun i hi hne => ?_).symm (Eq.trans ?_ (Finset.sum_filter_of_ne
      (p := fun e => 2 * j ≤ a + e ∧ e ≤ b) fun e he hne => ?_))
  · rw [Finset.mem_range] at hi
    by_contra hcon
    refine hne ?_
    rcases Nat.lt_or_ge a (j + i) with h | h
    · rw [h₁.dividedPower_apply_eq_zero hη hEη h, TensorProduct.zero_tmul, map_zero, smul_zero]
    · rw [h₂.dividedPower_apply_eq_zero hz hEz (show b < l - i by omega), TensorProduct.tmul_zero,
        map_zero, smul_zero]
  swap
  · rw [Finset.mem_range] at he
    refine ⟨?_, ?_⟩
    · by_contra hcon
      exact hne (by rw [qBinomial_eq_zero_of_lt v (show a - j + e < j by omega), mul_zero,
        zero_smul])
    · by_contra hcon
      exact hne (by rw [mkQ_string_tmul_eq_zero h₁ h₂ hη hEη hz hEz hE hja (by omega), smul_zero])
  refine Finset.sum_nbij' (fun i => i + 2 * j - a) (fun e => a + e - 2 * j) (fun i hi => ?_)
    (fun e he => ?_) (fun i hi => ?_) (fun e he => ?_) (fun i hi => ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega
  · simp only [Finset.mem_filter, Finset.mem_range] at he ⊢
    omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hi
    omega
  · simp only [Finset.mem_filter, Finset.mem_range] at he
    omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hi
    set e := i + 2 * j - a with he
    rw [show j + i = a - j + e by omega, show l - i = b - e by omega,
      mkQ_string_tmul h₁ h₂ hη hEη hz hEz hE hja (show e ≤ j by omega) (show e ≤ b by omega),
      smul_smul, Units.val_zpow_eq_zpow_val]
    congr 1
    have h1 : (v : k) ^ ((i : ℤ) * (((b - e : ℕ) : ℤ) - b)) *
        (v : k) ^ ((e : ℤ) * ((a : ℤ) - 2 * j + e + 1)) = (v : k) ^ (1 * (e : ℤ)) := by
      rw [← zpow_add₀ hv0]
      congr 1
      rw [show ((b - e : ℕ) : ℤ) = (b : ℤ) - e by omega,
        show (i : ℤ) = (a : ℤ) - 2 * j + e by omega]
      ring
    linear_combination ((-1 : k) ^ e * qBinomial v j e * qBinomial v (a - j + e) j) * h1

include hEF hK

/-- On a string vector of the first factor `T (m ⊗ z) = T m ⊗ T z`. -/
theorem braidElt_string_tmul_of_primitive (j : ℕ) (hj : j ≤ a) :
    braidElt v (dividedPowerB v E) (dividedPowerB v F) P (dividedPowerB v F₁ j η ⊗ₜ[k] z) =
      braidElt v (dividedPowerB v E₁) (dividedPowerB v F₁) P₁ (dividedPowerB v F₁ j η) ⊗ₜ[k]
        braidElt v (dividedPowerB v E₂) (dividedPowerB v F₂) P₂ z := by
  have hv0 : (v : k) ≠ 0 := v.ne_zero
  have hT2 : braidElt v (dividedPowerB v E₂) (dividedPowerB v F₂) P₂ z =
      ((-1 : k) ^ b * (v : k) ^ (b : ℤ)) • dividedPowerB v F₂ b z := by
    simpa [dividedPower_zero] using h₂.braidElt_apply_string hz hEz (Nat.zero_le b)
  set T := braidElt v (dividedPowerB v E) (dividedPowerB v F) P
  set T₁ := braidElt v (dividedPowerB v E₁) (dividedPowerB v F₁) P₁
  set T₂ := braidElt v (dividedPowerB v E₂) (dividedPowerB v F₂) P₂
  have hF2 : F₂ (T₂ z) = 0 := by
    rw [hT2, map_smul, ← Module.End.mul_apply, KBinomial.mul_dividedPower h₁.not_root,
      LinearMap.smul_apply, h₂.dividedPower_apply_eq_zero hz hEz (Nat.lt_succ_self b), smul_zero,
      smul_zero]
  have hK2 : K₂ (T₂ z) = (v : k) ^ (-(b : ℤ)) • T₂ z := by
    rw [hT2, map_smul, apply_dividedPower_apply_of_mul_eq_smul_mul h₂.K_mul_F hz b, smul_comm]
    congr 3
    ring
  -- the difference of the two sides and the operator `Δ E`
  have hδ : ∀ m, T (E₁ m ⊗ₜ[k] z) - T₁ (E₁ m) ⊗ₜ[k] T₂ z =
      -F (K (T (m ⊗ₜ[k] z) - T₁ m ⊗ₜ[k] T₂ z)) := by
    intro m
    have e1 : T (E₁ m ⊗ₜ[k] z) = -F (K (T (m ⊗ₜ[k] z))) := by
      have h1 := congrArg (fun A : Module.End k (V ⊗[k] W) => A (m ⊗ₜ[k] z)) hEF.braidElt_mul_E
      simp only [Module.End.mul_apply, LinearMap.neg_apply, hE, hEz, TensorProduct.tmul_zero,
        add_zero] at h1
      exact h1
    have e2 : T₁ (E₁ m) = -F₁ (K₁ (T₁ m)) := by
      have h1 := congrArg (fun A : Module.End k V => A m) h₁.braidElt_mul_E
      simpa only [Module.End.mul_apply, LinearMap.neg_apply] using h1
    rw [e1, e2, map_sub, map_sub, hK, hF, ← Module.End.mul_apply K₂', h₂.K'_mul_K,
      Module.End.one_apply, hK2, map_smul, hF2, smul_zero, TensorProduct.tmul_zero, add_zero,
      TensorProduct.neg_tmul]
    abel
  -- the difference vanishes on `F^(j) η` once it does on `E F^(j) η`
  have key : ∀ j, j ≤ a →
      T (E₁ (dividedPowerB v F₁ j η) ⊗ₜ[k] z) = T₁ (E₁ (dividedPowerB v F₁ j η)) ⊗ₜ[k] T₂ z →
      T (dividedPowerB v F₁ j η ⊗ₜ[k] z) = T₁ (dividedPowerB v F₁ j η) ⊗ₜ[k] T₂ z := by
    intro j hj hjE
    refine sub_eq_zero.mp ?_
    set D := T (dividedPowerB v F₁ j η ⊗ₜ[k] z) - T₁ (dividedPowerB v F₁ j η) ⊗ₜ[k] T₂ z with hD
    have hx : K (dividedPowerB v F₁ j η ⊗ₜ[k] z) =
        (v : k) ^ ((a : ℤ) + b - 2 * j) • (dividedPowerB v F₁ j η ⊗ₜ[k] z) := by
      rw [hK, apply_dividedPower_apply_of_mul_eq_smul_mul h₁.K_mul_F hη j, hz,
        TensorProduct.smul_tmul_smul, ← zpow_add₀ hv0]
      congr 2
      ring
    have hT1 : T₁ (dividedPowerB v F₁ j η) = ((-1 : k) ^ (a + j) *
        (v : k) ^ ((a : ℤ) - 2 * j + j * ((a : ℤ) - j + 1))) • dividedPowerB v F₁ (a - j) η :=
      h₁.braidElt_apply_string hη hEη hj
    have hKD : K D = (v : k) ^ (-((a : ℤ) + b - 2 * j)) • D := by
      have e1 : K' (T (dividedPowerB v F₁ j η ⊗ₜ[k] z)) =
          (v : k) ^ ((a : ℤ) + b - 2 * j) • T (dividedPowerB v F₁ j η ⊗ₜ[k] z) := by
        have h1 := congrArg (fun A : Module.End k (V ⊗[k] W) =>
          A (dividedPowerB v F₁ j η ⊗ₜ[k] z)) hEF.braidElt_mul_K
        simp only [Module.End.mul_apply] at h1
        rw [← h1, hx, map_smul]
      rw [hD, map_sub, inv_apply_of_apply_eq_zpow_smul hEF.K_mul_K' e1, hK, hT1, map_smul,
        apply_dividedPower_apply_of_mul_eq_smul_mul h₁.K_mul_F hη (a - j), hK2, smul_comm,
        TensorProduct.smul_tmul_smul, ← zpow_add₀ hv0, smul_sub]
      congr 3
      rw [Nat.cast_sub hj]
      ring
    have hFD : F D = 0 := by
      have h1 := hδ (dividedPowerB v F₁ j η)
      rw [hjE, sub_self, ← hD, hKD, map_smul, eq_comm, neg_eq_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_left (zpow_ne_zero _ hv0)
    rcases lt_or_ge ((a : ℤ) + b - 2 * j) 0 with hl | hl
    · -- a lowest vector of positive weight
      rcases hEF.swap.eq_zero_or_exists_nat
        (inv_apply_of_apply_eq_zpow_smul hEF.K'_mul_K hKD) hFD with h0 | ⟨N, hN⟩
      · exact h0
      · omega
    obtain ⟨l, hl'⟩ := Int.eq_ofNat_of_zero_le hl
    rw [hl'] at hKD hx
    refine hEF.eq_zero_of_mem_range_E hKD hFD ?_
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, hD, map_sub, sub_eq_zero]
    have h1 := hEF.braidElt_sub_mem_range_E hx
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero, map_smul,
      mkQ_dividedPower_apply_string_tmul h₁ h₂ hη hEη hz hEz hE hF hj (by omega), smul_smul] at h1
    rw [h1, hT1, hT2, TensorProduct.smul_tmul_smul, map_smul]
    congr 1
    have e1 : (-1 : k) ^ (a + j) * (-1 : k) ^ b = (-1 : k) ^ l * (-1 : k) ^ j := by
      rw [← pow_add, ← pow_add, neg_one_pow_eq_pow_mod_two,
        neg_one_pow_eq_pow_mod_two (n := l + j)]
      congr 1
      omega
    have e2 : (v : k) ^ ((a : ℤ) - 2 * j + j * ((a : ℤ) - j + 1)) * (v : k) ^ (b : ℤ) =
        (v : k) ^ (l : ℤ) * (v : k) ^ ((j : ℤ) * ((a : ℤ) - j + 1)) := by
      rw [← zpow_add₀ hv0, ← zpow_add₀ hv0]
      congr 1
      omega
    linear_combination -((v : k) ^ ((a : ℤ) - 2 * j + j * ((a : ℤ) - j + 1)) *
      (v : k) ^ (b : ℤ)) * e1 - ((-1 : k) ^ l * (-1 : k) ^ j) * e2
  induction j with
  | zero =>
    refine key 0 hj ?_
    rw [dividedPower_zero, Module.End.one_apply, hEη, TensorProduct.zero_tmul, map_zero, map_zero,
      TensorProduct.zero_tmul]
  | succ j ih =>
    refine key (j + 1) hj ?_
    rw [apply_dividedPower_succ_apply_of_primitive h₁.not_root h₁.K_mul_K' h₁.K'_mul_K
      h₁.K_mul_E h₁.K_mul_F h₁.E_mul_F hη hEη, ← TensorProduct.smul_tmul', map_smul,
      ih (by omega), map_smul, TensorProduct.smul_tmul']

omit hη hEη

/-- **Lusztig's braid element on a tensor with a primitive second factor**:
`T (m ⊗ z) = T m ⊗ T z` for a primitive vector `z` of the second factor. -/
theorem braidElt_tmul_of_primitive (m : V) :
    braidElt v (dividedPowerB v E) (dividedPowerB v F) P (m ⊗ₜ[k] z) =
      braidElt v (dividedPowerB v E₁) (dividedPowerB v F₁) P₁ m ⊗ₜ[k]
        braidElt v (dividedPowerB v E₂) (dividedPowerB v F₂) P₂ z := by
  have h : braidElt v (dividedPowerB v E) (dividedPowerB v F) P ∘ₗ
      (TensorProduct.mk k V W).flip z = (TensorProduct.mk k V W).flip
        (braidElt v (dividedPowerB v E₂) (dividedPowerB v F₂) P₂ z) ∘ₗ
      braidElt v (dividedPowerB v E₁) (dividedPowerB v F₁) P₁ :=
    h₁.linearMap_ext_string fun N η hη hEη j hj =>
      braidElt_string_tmul_of_primitive h₁ h₂ hη hEη hz hEz hEF hE hF hK j hj
  exact LinearMap.congr_fun h m

end IsSl2WeightModule

namespace Uq

open Finsupp

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ} {V : Type*}
  [AddCommGroup V] [Module k V]
  (ρ : Uq k q (RootDatum.rootLattice C) →ₐ[k] Module.End k V)

/-- The image under `σ` of an element of `U⁺` of degree `β ≠ 0` kills a vector that is killed by
`E_a` for every `a` in the support of `β`. -/
theorem map_sigma_apply_eq_zero {x : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ posSub q (RootDatum.rootLattice C)) {β : I →₀ ℤ}
    (hxβ : x ∈ gradedPart k q (RootDatum.rootLattice C) β) (hβ : β ≠ 0) {n : V}
    (hn : ∀ a, β a ≠ 0 → ρ (E k q (RootDatum.rootLattice C) a) n = 0) :
    ρ (sigma k q (RootDatum.rootLattice C) x) n = 0 := by
  classical
  rw [← degreeProj_self hxβ]
  obtain ⟨c, rfl⟩ := hx
  clear hxβ
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, LinearMap.add_apply, hc, hd, add_zero]
  | single l r =>
    rw [Words.eval_single, map_smul, degreeProj_of_mem k q _ (prod_E_mem_gradedPart q _ l),
      map_smul, map_smul, LinearMap.smul_apply]
    split_ifs with h
    · rcases l with _ | ⟨a, l⟩
      · exact absurd (by simpa using h.symm) hβ
      · rw [List.map_cons, List.prod_cons, sigma_mul, map_mul, Module.End.mul_apply, sigma_E, hn a,
          map_zero, smul_zero]
        have hl : 0 ≤ ((l.map (RootDatum.rootLattice C).root).sum) a := by
          clear h
          induction l with
          | nil => simp
          | cons b l ih =>
            rw [List.map_cons, List.sum_cons, Finsupp.add_apply, LatticeDatum.rootLattice_root]
            refine add_nonneg ?_ ih
            rw [Finsupp.single_apply]
            split <;> norm_num
        have h1 := DFunLike.congr_fun h a
        rw [List.map_cons, List.sum_cons, Finsupp.add_apply, LatticeDatum.rootLattice_root,
          Finsupp.single_eq_same] at h1
        omega
    · simp

end Uq

namespace OIntRep

open Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {q : kˣ} [hfin : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

omit [DecidableEq I] in
/-- `T_i (m ⊗ n) = T_i m ⊗ T_i n` for a weight vector `n` killed by `E_i`. -/
theorem braidOp_tensor_tmul (M N : OIntRep C q) [FiniteDimensional k M.V]
    [FiniteDimensional k N.V] {i : I} {y : I → ℤ} {n : N.V} (hn : n ∈ N.weightPiece y)
    (hE : N.ρ (Uq.E k q (RootDatum.rootLattice C) i) n = 0) (m : M.V) :
    braidOp (M.tensor N) i (m ⊗ₜ[k] n) = braidOp M i m ⊗ₜ[k] braidOp N i n := by
  have : FiniteDimensional k (M.tensor N).V :=
    inferInstanceAs (FiniteDimensional k (M.V ⊗[k] N.V))
  rcases (isSl2WeightModule N i).eq_zero_or_exists_nat (K_single_apply hn i) hE with
    rfl | ⟨b, hb⟩
  · rw [map_zero, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
    exact map_zero _
  have hK := K_single_apply hn i
  rw [hb] at hK
  refine IsSl2WeightModule.braidElt_tmul_of_primitive (isSl2WeightModule M i)
    (isSl2WeightModule N i) hK hE (isSl2WeightModule (M.tensor N) i) (fun x z => ?_)
    (fun x z => ?_) (fun x z => ?_) m
  · change tensorRho M.ρ N.ρ _ (x ⊗ₜ[k] z) = _
    rw [tensorRho_apply, Uq.comulOp_E, map_add, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one, LatticeDatum.rootLattice_root]
    simp [Module.endTensorEndAlgHom_apply]
  · change tensorRho M.ρ N.ρ _ (x ⊗ₜ[k] z) = _
    rw [tensorRho_apply, Uq.comulOp_F, map_add, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one, LatticeDatum.rootLattice_root, single_neg]
    simp [Module.endTensorEndAlgHom_apply]
  · change tensorRho M.ρ N.ρ _ (x ⊗ₜ[k] z) = _
    rw [tensorRho_apply, Uq.comulOp_K, Algebra.TensorProduct.map_tmul]
    simp [Module.endTensorEndAlgHom_apply]

/-- `T_w (m ⊗ n) = T_w m ⊗ T_w n` for a reduced word `w` and a weight vector `n` killed by the
`E_j` of its letters. -/
theorem wordOp_tensor_tmul (hC : C.IsFiniteType) (M N : OIntRep C q)
    [FiniteDimensional k M.V] [FiniteDimensional k N.V] {y : I → ℤ} {n : N.V}
    (hn : n ∈ N.weightPiece y) : ∀ {w : List I}, C.IsReducedWord w →
      (∀ j ∈ w, N.ρ (Uq.E k q (RootDatum.rootLattice C) j) n = 0) → ∀ m : M.V,
        wordOp (M.tensor N) w (m ⊗ₜ[k] n) = wordOp M w m ⊗ₜ[k] wordOp N w n
  | [], _, _, m => rfl
  | i :: w, hw, hE, m => by
    have hw' : C.IsReducedWord w :=
      CartanDatum.IsReducedWord.of_append_right C (u := [i]) hw
    have hrev : C.IsReducedWord (w.reverse ++ [i]) := by
      rw [← List.reverse_cons]
      exact CartanDatum.IsReducedWord.reverse C hw
    have hEi : N.ρ (Uq.E k q (RootDatum.rootLattice C) i) (wordOp N w n) = 0 := by
      have h0 : N.ρ (Uq.sigma k q (RootDatum.rootLattice C) (Uq.braidImageE k q C w.reverse i)) n =
          0 := by
        refine Uq.map_sigma_apply_eq_zero N.ρ
          (Uq.braidImageE_mem_posSub_and_gradedPart hC hq.out hrev).1
          (Uq.braidImageE_mem_posSub_and_gradedPart hC hq.out hrev).2
          (C.wordProd_single_ne_zero _ _) fun a ha => hE a ?_
        by_contra hcon
        rw [List.mem_cons, not_or] at hcon
        rw [C.wordProd_apply_of_not_mem (by simpa using hcon.2),
          Finsupp.single_apply, if_neg (Ne.symm hcon.1)] at ha
        exact ha rfl
      have hT : Uq.braidWord k q hC hq.out w
          (Uq.sigma k q (RootDatum.rootLattice C) (Uq.braidImageE k q C w.reverse i)) =
          Uq.E k q (RootDatum.rootLattice C) i := by
        have h := Uq.braidWord_symm_apply hC hq.out w (Uq.E k q (RootDatum.rootLattice C) i)
        rw [Uq.sigma_E, ← Uq.braidImageE_eq_braidWord] at h
        rw [← h, AlgEquiv.apply_symm_apply]
      rw [← hT, ← Module.End.mul_apply, ← wordOp_mul hC N w, Module.End.mul_apply, h0, map_zero]
    rw [wordOp_cons, wordOp_cons, wordOp_cons, Module.End.mul_apply, Module.End.mul_apply]
    change braidOp (M.tensor N) i (wordOp (M.tensor N) w (m ⊗ₜ[k] n)) = _
    rw [wordOp_tensor_tmul hC M N hn hw' (fun j hj => hE j (List.mem_cons_of_mem _ hj)) m]
    exact braidOp_tensor_tmul M N (wordOp_mem_weightPiece hC w hn) hEi _

end OIntRep

end QuantumGroup
