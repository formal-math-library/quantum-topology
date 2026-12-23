/-
The dimensions of the objects of the Verlinde category of quantum `sl₂` at `q = e^{πi/ℓ}`.
-/
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumSl2.WeylObject
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Dimensions at `q = e^{πi/ℓ}`

At `v = e^{iθ}` the quantum integer `[n]` is `sin (n θ) / sin θ`. So in the Verlinde category at
`q = e^{πi/ℓ}`, with the square root `s = e^{πi/(2ℓ)}`, the simple object `V_n` has the
dimension `sin ((n + 1) π / ℓ) / sin (π / ℓ) ≥ 1`, and every non-zero object, a direct sum of
simple objects, has a real dimension at least `1`. This belongs to this root: at
`q = e^{3πi/5}` the dimension of `V_1` is negative.

* `QuantumGroup.qInt_eq_sin_div_sin`: the quantum integers at `e^{iθ}`.
* `QuantumSl2.VerlindeCat.ribbonDim_twist_weyl_of_eq_exp`: the dimension of `V_n` at
  `q = e^{πi/ℓ}`.
* `QuantumSl2.VerlindeCat.exists_one_le_ribbonDim_twist_of_eq_exp`: at `q = e^{πi/ℓ}` the
  dimension of a non-zero object is a real number at least `1`.
* `QuantumSl2.VerlindeCat.exists_ribbonDim_twist_weyl_one_neg`: at `q = e^{3πi/5}` the
  dimension of `V_1` is a negative real number.
-/

namespace QuantumGroup

/-- At `v = e^{iθ}` with `sin θ ≠ 0` the quantum integer `[n]` is `sin (n θ) / sin θ`. -/
theorem qInt_eq_sin_div_sin (v : ℂˣ) (θ : ℝ) (hv : (v : ℂ) = Complex.exp (θ * Complex.I))
    (hθ : Real.sin θ ≠ 0) (n : ℤ) :
    qInt v n = ((Real.sin (n * θ) / Real.sin θ : ℝ) : ℂ) := by
  have hinv : (v : ℂ)⁻¹ = Complex.exp (-(θ * Complex.I)) := by rw [hv, Complex.exp_neg]
  have hpow : ∀ m : ℤ, (v : ℂ) ^ m = Complex.exp ((m * θ : ℝ) * Complex.I) := fun m => by
    rw [hv, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have hsub : ∀ x : ℝ, Complex.exp (x * Complex.I) - Complex.exp (-(x * Complex.I)) =
      2 * Complex.I * (Real.sin x : ℂ) := fun x => by
    rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_sin]
    ring
  have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hsin : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  have hden : (v : ℂ) - (v : ℂ)⁻¹ ≠ 0 := by
    rw [hinv, hv, hsub]
    exact mul_ne_zero hI hsin
  rw [qInt_eq_div v hden, hpow, hpow, hinv, hv, hsub]
  have e : (((-n : ℤ) : ℝ) * θ : ℝ) = -((n : ℝ) * θ) := by push_cast; ring
  rw [e, Complex.ofReal_neg, neg_mul, hsub, Complex.ofReal_div, mul_div_mul_left _ _ hI]

end QuantumGroup

namespace QuantumSl2.VerlindeCat

open CategoryTheory MonoidalCategory Limits TensorCat

variable {s : ℂˣ} {ℓ : ℕ}

/-- For `s = e^{2πi/(4ℓ)}` and `ℓ ≥ 2` the fourth power of `s` is a primitive root of unity of
order `ℓ`. -/
theorem isPrimitiveRoot_pow_four_of_eq_exp_four_mul (hℓ : 2 ≤ ℓ)
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * ℓ))) :
    IsPrimitiveRoot ((s : ℂ) ^ 4) ℓ := by
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h4 : (s : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / ℓ) := by
    rw [hs, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [h4]
  exact Complex.isPrimitiveRoot_exp ℓ (by omega)

/-- **The dimensions at `q = e^{πi/ℓ}`.** For `s = e^{πi/(2ℓ)}` and `ℓ ≥ 2` the dimension of
`V_n`, `n < ℓ`, taken with the twist and any choice of duals, is
`sin ((n + 1) π / ℓ) / sin (π / ℓ)`. -/
theorem ribbonDim_twist_weyl_of_eq_exp (hℓ : 2 ≤ ℓ)
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * ℓ)))
    [RightRigidCategory (VerlindeCat s)] {n : ℕ} (hn : n < ℓ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ n → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    ribbonDim (twist s) (weyl s n h) =
      ((Real.sin ((n + 1 : ℕ) * Real.pi / ℓ) / Real.sin (Real.pi / ℓ) : ℝ) : ℂ) •
        𝟙 (𝟙_ (VerlindeCat s)) := by
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have h2 : ((s ^ 2 : ℂˣ) : ℂ) = Complex.exp ((Real.pi / ℓ : ℝ) * Complex.I) := by
    rw [Units.val_pow_eq_pow_val, hs, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    ring
  have hsin0 : 0 < Real.sin (Real.pi / ℓ) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hℓR)
      (div_lt_self Real.pi_pos (by exact_mod_cast hℓ))
  rw [ribbonDim_twist_weyl hℓ (isPrimitiveRoot_pow_four_of_eq_exp_four_mul hℓ hs) hn h,
    QuantumGroup.qInt_eq_sin_div_sin (s ^ 2) (Real.pi / ℓ) h2 hsin0.ne']
  congr 4
  push_cast
  ring

/-- **Positivity of dimensions at `q = e^{πi/ℓ}`.** For `s = e^{πi/(2ℓ)}` and `ℓ ≥ 2` the
dimension of every non-zero object, taken with the twist and any choice of duals, is a real
number `d ≥ 1`. -/
theorem exists_one_le_ribbonDim_twist_of_eq_exp (hℓ : 2 ≤ ℓ)
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * ℓ)))
    [RightRigidCategory (VerlindeCat s)] (X : VerlindeCat s) (hX : ¬ IsZero X) :
    ∃ d : ℝ, 1 ≤ d ∧ ribbonDim (twist s) X = (d : ℂ) • 𝟙 (𝟙_ (VerlindeCat s)) := by
  have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have hω := isPrimitiveRoot_pow_four_of_eq_exp_four_mul hℓ hs
  have hθ0 : 0 < Real.pi / ℓ := div_pos Real.pi_pos hℓR
  have hθ2 : Real.pi / ℓ ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by exact_mod_cast hℓ)
  have hsin0 : 0 < Real.sin (Real.pi / ℓ) :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
  -- the dimension of `V_n`, `n + 1 < ℓ`, is at least `1`
  have hweyl : ∀ n : ℕ, n + 1 < ℓ →
      1 ≤ Real.sin ((n + 1 : ℕ) * Real.pi / ℓ) / Real.sin (Real.pi / ℓ) := fun n hn => by
    rw [one_le_div hsin0, mul_div_assoc]
    have hle : ((n + 1 : ℕ) : ℝ) * (Real.pi / ℓ) ≤ Real.pi - Real.pi / ℓ := by
      have h1 : ((n + 1 : ℕ) : ℝ) + 1 ≤ ℓ := by exact_mod_cast hn
      have h3 := mul_le_mul_of_nonneg_right h1 hθ0.le
      rw [mul_div_cancel₀ _ hℓR.ne'] at h3
      linarith
    have hge : Real.pi / ℓ ≤ ((n + 1 : ℕ) : ℝ) * (Real.pi / ℓ) :=
      le_mul_of_one_le_left hθ0.le (by exact_mod_cast Nat.succ_pos n)
    by_cases hcase : ((n + 1 : ℕ) : ℝ) * (Real.pi / ℓ) ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hcase hge
    · rw [← Real.sin_pi_sub (((n + 1 : ℕ) : ℝ) * (Real.pi / ℓ))]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have := isFusion hℓ hω
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple ℂ X
  have hn : n ≠ 0 := by
    rintro rfl
    refine hX ((IsZero.iff_id_eq_zero _).2 ?_)
    have h0 : 𝟙 b.pt = 0 := by
      rw [← IsBilimit.total hb, Finset.univ_eq_empty, Finset.sum_empty]
    rw [← cancel_mono e.hom, Category.id_comp, zero_comp, ← Category.comp_id e.hom, h0,
      comp_zero]
  have hdim : ∀ i, ∃ d : ℝ, 1 ≤ d ∧
      ribbonDim (twist s) (S i) = (d : ℂ) • 𝟙 (𝟙_ (VerlindeCat s)) := fun i => by
    obtain ⟨m, h, hm, ⟨e'⟩⟩ := exists_weyl_iso_of_simple hℓ hω (S i) (hS i)
    exact ⟨_, hweyl m hm, (ribbonDim_eq_of_iso (twist s) e').trans
      (ribbonDim_twist_weyl_of_eq_exp hℓ hs (by omega) h)⟩
  choose d hd1 hd using hdim
  refine ⟨∑ i, d i, ?_, ?_⟩
  · obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    calc (1 : ℝ) ≤ d i := hd1 i
      _ ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => zero_le_one.trans (hd1 j))
        (Finset.mem_univ i)
  · rw [ribbonDim_eq_of_iso (twist s) e, ribbonDim_eq_sum_of_decomposition (twist s) Finset.univ
      S b.π b.ι (IsBilimit.total hb) fun j _ => bicone_ι_π_self b j, Complex.ofReal_sum,
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => hd i

/-- At the root `q = e^{3πi/5}`, with the square root `s = e^{3πi/10}`, where `q ^ 2` has
order `5`, the dimension of `V_1`, taken with the twist and any choice of duals, is a negative
real number. -/
theorem exists_ribbonDim_twist_weyl_one_neg
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (3 / 20)))
    [RightRigidCategory (VerlindeCat s)]
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 1 → QuantumGroup.qInt (s ^ 2) (j : ℤ) ≠ 0) :
    ∃ d : ℝ, d < 0 ∧ ribbonDim (twist s) (weyl s 1 h) = (d : ℂ) • 𝟙 (𝟙_ (VerlindeCat s)) := by
  have h4 : (s : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I * ((3 : ℕ) / (5 : ℕ))) := by
    rw [hs, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hω : IsPrimitiveRoot ((s : ℂ) ^ 4) 5 := by
    rw [h4]
    exact Complex.isPrimitiveRoot_exp_of_coprime 3 5 (by norm_num) (by norm_num)
  have h2 : ((s ^ 2 : ℂˣ) : ℂ) = Complex.exp ((3 * Real.pi / 5 : ℝ) * Complex.I) := by
    rw [Units.val_pow_eq_pow_val, hs, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsin0 : 0 < Real.sin (3 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin1 : Real.sin (((1 : ℕ) + 1 : ℤ) * (3 * Real.pi / 5)) < 0 := by
    have e : (((1 : ℕ) + 1 : ℤ) : ℝ) * (3 * Real.pi / 5) = Real.pi / 5 + Real.pi := by
      push_cast
      ring
    rw [e, Real.sin_add_pi, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  refine ⟨_, div_neg_of_neg_of_pos hsin1 hsin0, ?_⟩
  rw [ribbonDim_twist_weyl (show 2 ≤ 5 by norm_num) hω (by norm_num) h,
    QuantumGroup.qInt_eq_sin_div_sin (s ^ 2) (3 * Real.pi / 5) h2 hsin0.ne']

end QuantumSl2.VerlindeCat
