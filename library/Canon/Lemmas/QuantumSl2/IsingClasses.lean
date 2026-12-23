import Canon.Lemmas.QuantumSl2.GaussSum
import Canon.Lemmas.QuantumSl2.SMatrix
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.ModularData.ProjectiveRep
import Canon.Lemmas.TensorCat.SMatrixSymmetry
import Canon.Lemmas.TensorCat.Premodular

/-!
# The modular data of quantum `sl₂` at a sixteenth root of unity

The quotient category `QuantumSl2.FundamentalQuotient s` of quantum `sl₂`, for `q = s ^ 2` with
`q ^ 2` a primitive fourth root of unity, is a modular category with three classes of simple
objects `W_0 = 𝟙`, `W_1`, the fundamental object, and `W_2`: it has the fusion rules of the
Ising category, `W_1 ⊗ W_1 ≅ W_0 ⊕ W_2`.  The parameter `s` is then a primitive sixteenth root
of unity.  This file reads its modular data on the chosen representatives of the classes.

* `QuantumSl2.FundamentalQuotient.twistScalar_twist_weylSeq_of_four`: the twists are `1`,
  `s ^ 3` and `s ^ 8 = -1`.
* `QuantumSl2.FundamentalQuotient.nonempty_rightDual_weylSeq_iso_of_four`: the three simple
  objects are self-dual.
* `QuantumSl2.FundamentalQuotient.exists_simpleClass_equiv_of_four`: the labelling of the
  classes by `Fin 3`, the twists, and the traces of the double braidings: the matrix with rows
  `(1, d, 1)`, `(d, 0, -d)`, `(1, -d, 1)`, where `d = s ^ 2 + s ^ (-2)` and `d ^ 2 = 2`.
* `QuantumSl2.FundamentalQuotient.sq_add_inv_sq_of_eq_exp_sixteenth`: over the complex numbers,
  for `s = exp(2πi/16)`, the dimension `d` is the positive square root of `2`.

No declaration of this file is a notion of a source.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory TensorCat QuantumGroup

universe u

namespace FundamentalQuotient

variable {k : Type u} [Field k] {s : kˣ}

section Four

variable (hs : IsPrimitiveRoot ((s : k) ^ 4) 4)

/-- The quantum integer `[2]_q` for `q = s ^ 2` is `s ^ 2 + s ^ (-2)`. -/
theorem qInt_sq_two : qInt (s ^ 2) 2 = (s : k) ^ 2 + ((s : k) ^ 2)⁻¹ := by
  rw [qInt_two]
  simp

include hs

/-- When `q ^ 2 = s ^ 4` is a primitive fourth root of unity, the square of
`[2]_q = s ^ 2 + s ^ (-2)` is `2`. -/
theorem sq_add_inv_sq_of_four : ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) ^ 2 = 2 := by
  rw [← qInt_sq_two, qInt_two_sq_of_four hs]

/-- When `q ^ 2 = s ^ 4` is a primitive fourth root of unity, `[4]_q = 0`. -/
theorem qInt_four_of_four : qInt (s ^ 2) 4 = 0 :=
  (qInt_sq_eq_zero_iff_dvd (by decide) hs 4).2 dvd_rfl

/-- When `q ^ 2 = s ^ 4` is a primitive fourth root of unity, `[6]_q = -[2]_q`. -/
theorem qInt_six_of_four : qInt (s ^ 2) 6 = -qInt (s ^ 2) 2 := by
  have h4 := qInt_two_mul (s ^ 2) 4
  have h5 := qInt_two_mul (s ^ 2) 5
  rw [show (4 : ℤ) + 1 = 5 by norm_num, show (4 : ℤ) - 1 = 3 by norm_num, qInt_four_of_four hs,
    qInt_three_of_four hs, mul_zero] at h4
  rw [show (5 : ℤ) + 1 = 6 by norm_num, show (5 : ℤ) - 1 = 4 by norm_num,
    qInt_four_of_four hs, add_zero] at h5
  linear_combination -h5 - qInt (s ^ 2) 2 * h4

/-- In the quotient category of quantum `sl₂` at a primitive fourth root of unity `q ^ 2`, the
twist of the simple object `W_n`, `n < 3`, is `s ^ (n (n + 2))`: the twists are `1`, `s ^ 3`
and `s ^ 8 = -1`. -/
theorem twistScalar_twist_weylSeq_of_four {n : ℕ} (hn : n < 3) :
    twistScalar k (twist s) (weylSeq (by decide) hs n) =
      (s : k) ^ (n * (n + 2)) := by
  have h := isFundamentalSummand_weylModule_of_lt (by decide) hs
    (show n < 4 by omega)
  rw [weylSeq_eq _ hs (by omega) h]
  exact twistScalar_twist_weyl (by decide) hs (by omega) h

/-- The twists `1`, `s ^ 3`, `s ^ 8` of the three simple objects are pairwise different. -/
theorem eq_of_pow_eq_of_four {m n : ℕ} (hm : m < 3) (hn : n < 3)
    (h : (s : k) ^ (m * (m + 2)) = (s : k) ^ (n * (n + 2))) : m = n := by
  have h1 : m * (m + 2) = n * (n + 2) :=
    (isPrimitiveRoot_sixteen hs).pow_inj (by interval_cases m <;> norm_num)
      (by interval_cases n <;> norm_num) h
  interval_cases m <;> interval_cases n <;> omega

/-- In the quotient category of quantum `sl₂` at a primitive fourth root of unity `q ^ 2`, the
three simple objects `W_n`, `n < 3`, are self-dual: the dual of `W_n` is a simple object with
the twist of `W_n`. -/
theorem nonempty_rightDual_weylSeq_iso_of_four {n : ℕ} (hn : n < 3) :
    Nonempty (((weylSeq (by decide) hs n)ᘁ : FundamentalQuotient s) ≅
      weylSeq (by decide) hs n) := by
  have h2 : 2 ≤ 4 := by decide
  have hF := isFusion h2 hs
  have hR := isRibbon_twist h2 hs
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := FundamentalQuotient s)
  have := IsMultitensor.monoidalLinear (k := k) (C := FundamentalQuotient s)
  have hW := simple_weylSeq h2 hs n (by omega)
  have hW' : Simple ((weylSeq h2 hs n)ᘁ : FundamentalQuotient s) :=
    IsMultitensor.simple_of_exactPairing k (weylSeq h2 hs n) _
  obtain ⟨m, hm, ⟨e⟩⟩ := exists_weylSeq_iso_of_simple h2 hs _ hW'
  have h1 := hR.twistScalar_rightDual k
    (bijective_algebraMap_end_of_simple h2 hs (weylSeq h2 hs n))
  rw [twistScalar_eq_of_iso k _ e, twistScalar_twist_weylSeq_of_four hs (by omega),
    twistScalar_twist_weylSeq_of_four hs hn] at h1
  obtain rfl := eq_of_pow_eq_of_four hs (by omega) hn h1
  exact ⟨e⟩

/-- In the quotient category of quantum `sl₂` at a primitive fourth root of unity `q ^ 2`, the
trace of the double braiding of the simple object `W_n`, `n < 3`, with the unit object `W_0` is
the dimension `[n + 1]_q` of `W_n`. -/
theorem endScalar_sPairing_weylSeq_zero_of_four {n : ℕ} (hn : n < 3) :
    endScalar k (sPairing (twist s) (weylSeq (by decide) hs n) (weylSeq (by decide) hs 0)) =
      qInt (s ^ 2) ((n : ℤ) + 1) := by
  have h2 : 2 ≤ 4 := by decide
  have h := isFundamentalSummand_weylModule_of_lt h2 hs (show n < 4 by omega)
  obtain ⟨e0⟩ := nonempty_weylSeq_zero_iso h2 hs
  rw [sPairing_congr (twist s) (Iso.refl _) e0, sPairing_unit_right, weylSeq_eq h2 hs (by omega) h]
  exact ribbonScalarDim_twist_weyl h2 hs h

/-- In the quotient category of quantum `sl₂` at a primitive fourth root of unity `q ^ 2`, the
trace of the double braiding of the simple object `W_{n+1}`, `n < 2`, with the fundamental
object `W_1` is `[2 (n + 2)]_q`. -/
theorem endScalar_sPairing_weylSeq_one_of_four {n : ℕ} (hn : n < 2) :
    endScalar k (sPairing (twist s) (weylSeq (by decide) hs (n + 1)) (weylSeq (by decide) hs 1)) =
      qInt (s ^ 2) (2 * (n : ℤ) + 4) := by
  have h2 : 2 ≤ 4 := by decide
  have h₀ := isFundamentalSummand_weylModule_of_lt h2 hs (show n < 4 by omega)
  have h₁ := isFundamentalSummand_weylModule_of_lt h2 hs (show n + 1 < 4 by omega)
  have h₂ := isFundamentalSummand_weylModule_of_lt h2 hs (show n + 2 < 4 by omega)
  have h1 := isFundamentalSummand_weylModule_of_lt h2 hs (show 1 < 4 by omega)
  have hq : qInt (s ^ 2) ((n : ℤ) + 2) ≠ 0 := by
    intro h0
    have h3 : ((n : ℤ) + 2) = ((n + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h3, qInt_sq_eq_zero_iff_dvd h2 hs] at h0
    have := Nat.le_of_dvd (by omega) h0
    omega
  obtain ⟨e1⟩ := nonempty_weyl_one_iso h1
  rw [weylSeq_eq h2 hs (by omega) h₁, weylSeq_eq h2 hs (by omega) h1,
    sPairing_congr (twist s) (Iso.refl _) e1, sPairing_twist_weyl_fundamental n h₀ h₁ h₂ hq]
  exact endScalar_smul_id k
    (id_ne_zero_of_injective_algebraMap (k := k) (bijective_algebraMap_end_unit h2 hs).1) _

/-- **The modular data of quantum `sl₂` at a sixteenth root of unity.** When `q ^ 2 = s ^ 4` is
a primitive fourth root of unity, over an algebraically closed field, the quotient category
has three classes of simple objects: the class of the unit object, the class of the fundamental
object and a third class.  In this order their twists are `1`, `s ^ 3`, `-1`, and the traces of
the double braidings of the dual of the representative of one class with the representative of
another are the entries of the matrix with rows `(1, d, 1)`, `(d, 0, -d)`, `(1, -d, 1)`, where
`d = s ^ 2 + s ^ (-2)` is the dimension of the fundamental object. -/
theorem exists_simpleClass_equiv_of_four [IsAlgClosed k] :
    ∃ e : Fin 3 ≃ SimpleClass (FundamentalQuotient s),
      Nonempty ((e 0).out ≅ 𝟙_ (FundamentalQuotient s)) ∧
      Nonempty ((e 1).out ≅ fundamental s) ∧
      (∀ i, twistScalar k (twist s) (e i).out = ![1, (s : k) ^ 3, -1] i) ∧
      ∀ i j, endScalar k (sPairing (twist s) ((e i).out)ᘁ (e j).out) =
        !![1, (s : k) ^ 2 + ((s : k) ^ 2)⁻¹, 1;
          (s : k) ^ 2 + ((s : k) ^ 2)⁻¹, 0, -((s : k) ^ 2 + ((s : k) ^ 2)⁻¹);
          1, -((s : k) ^ 2 + ((s : k) ^ 2)⁻¹), 1] i j := by
  classical
  have h2 : 2 ≤ 4 := by decide
  have hF := isFusion h2 hs
  have hR := isRibbon_twist h2 hs
  have hM := isModular_twist_four hs
  have hW : ∀ i : Fin 3, Simple (weylSeq h2 hs i) := fun i =>
    simple_weylSeq h2 hs i (by omega)
  have hinj : Function.Injective fun i : Fin 3 => SimpleClass.mk (weylSeq h2 hs i) := by
    intro i j hij
    exact Fin.ext (eq_of_nonempty_weylSeq_iso h2 hs i j (by omega) (by omega)
      ((SimpleClass.mk_eq_mk_iff _ _).mp hij))
  have hsurj : Function.Surjective fun i : Fin 3 => SimpleClass.mk (weylSeq h2 hs i) := by
    intro a
    obtain ⟨n, hn, ⟨ι⟩⟩ := exists_weylSeq_iso_of_simple h2 hs a.out inferInstance
    refine ⟨⟨n, by omega⟩, ?_⟩
    rw [← SimpleClass.mk_out a]
    exact (SimpleClass.mk_eq_mk_iff _ _).mpr ⟨ι.symm⟩
  obtain ⟨e, he⟩ : ∃ e : Fin 3 ≃ SimpleClass (FundamentalQuotient s),
      ∀ i, e i = SimpleClass.mk (weylSeq h2 hs i) :=
    ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun _ => rfl⟩
  have hout : ∀ i : Fin 3, Nonempty ((e i).out ≅ weylSeq h2 hs i) := fun i => by
    rw [he]
    exact SimpleClass.nonempty_out_mk_iso _
  have hdual : ∀ i : Fin 3,
      Nonempty ((((e i).out)ᘁ : FundamentalQuotient s) ≅ weylSeq h2 hs i) := fun i => by
    obtain ⟨ι⟩ := hout i
    obtain ⟨δ⟩ := nonempty_rightDual_weylSeq_iso_of_four hs (show (i : ℕ) < 3 from i.2)
    let p : ExactPairing (e i).out ((weylSeq h2 hs i)ᘁ : FundamentalQuotient s) :=
      exactPairingCongrLeft ι
    exact ⟨rightDualIso inferInstance p ≪≫ δ⟩
  have hσ : ∀ i j : Fin 3, endScalar k (sPairing (twist s) ((e i).out)ᘁ (e j).out) =
      endScalar k (sPairing (twist s) (weylSeq h2 hs i) (weylSeq h2 hs j)) := fun i j => by
    obtain ⟨ι⟩ := hdual i
    obtain ⟨ι'⟩ := hout j
    rw [sPairing_congr (twist s) ι ι']
  have hsym : ∀ m n : ℕ, endScalar k (sPairing (twist s) (weylSeq h2 hs m) (weylSeq h2 hs n)) =
      endScalar k (sPairing (twist s) (weylSeq h2 hs n) (weylSeq h2 hs m)) := fun m n => by
    rw [sPairing_symm]
  have h00 : endScalar k (sPairing (twist s) (weylSeq h2 hs 0) (weylSeq h2 hs 0)) = 1 := by
    rw [endScalar_sPairing_weylSeq_zero_of_four hs (show 0 < 3 by omega), Nat.cast_zero,
      zero_add, qInt_one]
  have h10 : endScalar k (sPairing (twist s) (weylSeq h2 hs 1) (weylSeq h2 hs 0)) =
      qInt (s ^ 2) 2 := by
    rw [endScalar_sPairing_weylSeq_zero_of_four hs (show 1 < 3 by omega)]
    norm_num
  have h20 : endScalar k (sPairing (twist s) (weylSeq h2 hs 2) (weylSeq h2 hs 0)) = 1 := by
    rw [endScalar_sPairing_weylSeq_zero_of_four hs (show 2 < 3 by omega), ← qInt_three_of_four hs]
    norm_num
  have h11 : endScalar k (sPairing (twist s) (weylSeq h2 hs 1) (weylSeq h2 hs 1)) = 0 := by
    rw [endScalar_sPairing_weylSeq_one_of_four hs (show 0 < 2 by omega), ← qInt_four_of_four hs]
    norm_num
  have h21 : endScalar k (sPairing (twist s) (weylSeq h2 hs 2) (weylSeq h2 hs 1)) =
      -qInt (s ^ 2) 2 := by
    rw [endScalar_sPairing_weylSeq_one_of_four hs (show 1 < 2 by omega), ← qInt_six_of_four hs]
    norm_num
  have h22 : endScalar k (sPairing (twist s) (weylSeq h2 hs 2) (weylSeq h2 hs 2)) = 1 := by
    let : Fintype (SimpleClass (FundamentalQuotient s)) := Fintype.ofEquiv (Fin 3) e
    have hS : ∀ i j : Fin 3, sMatrix k (twist s) (e i) (e j) =
        endScalar k (sPairing (twist s) (weylSeq h2 hs i) (weylSeq h2 hs j)) := fun i j => by
      obtain ⟨ι⟩ := hout i
      obtain ⟨ι'⟩ := hout j
      rw [sMatrix, sPairing_congr (twist s) ι ι']
    have hself : SimpleClass.dual k (e 2) = e 2 := by
      obtain ⟨ι⟩ := hout 2
      obtain ⟨δ⟩ := hdual 2
      exact SimpleClass.dual_eq_of_exactPairing_out k _ _ ⟨exactPairingCongrRight (ι ≪≫ δ.symm)⟩
    have hSS := ModularData.S_mul_S_eq_smul_dualMatrix
      (N := fun x y z : SimpleClass (FundamentalQuotient s) => fusionCoeff k x.out y.out z.out)
      (dual := SimpleClass.dual k) (one := SimpleClass.unit k (FundamentalQuotient s))
      (S := sMatrix k (twist s)) (d := fun x => ribbonScalarDim k (twist s) x.out)
      (hM.isUnit_det_sMatrix k) (SimpleClass.dual_involutive k)
      (SimpleClass.fusionCoeff_dual_unit k) (SimpleClass.fusionCoeff_dual_frobenius k)
      (fun x y z => fusionCoeff_comm k x.out y.out z.out)
      (sMatrix_mul_sMatrix k (twist s) hR.1) (sMatrix_symm k (twist s))
      (sMatrix_unit_right k (twist s)) (hR.sMatrix_dual_dual k)
      (fun x => ribbonScalarDim_ne_zero k (twist s) x.out) (hR.ribbonScalarDim_dual_out k)
      (ribbonScalarDim_unit_out k (twist s) hR.1)
    have h := congrFun (congrFun hSS (e 0)) (e 2)
    rw [Matrix.mul_apply, Matrix.smul_apply, ModularData.dualMatrix_apply, hself,
      if_neg (fun h' => absurd (e.injective h') (by decide)), smul_zero, ← e.sum_comp,
      Fin.sum_univ_three] at h
    simp only [hS, Fin.val_zero, Fin.val_one, Fin.val_two] at h
    rw [hsym 0 1, hsym 0 2, hsym 1 2, h00, h10, h20, h21] at h
    linear_combination h + qInt_two_sq_of_four hs
  refine ⟨e, ?_, ?_, fun i => ?_, fun i j => ?_⟩
  · obtain ⟨ι⟩ := hout 0
    obtain ⟨e0⟩ := nonempty_weylSeq_zero_iso h2 hs
    exact ⟨ι ≪≫ e0⟩
  · obtain ⟨ι⟩ := hout 1
    have h1 := isFundamentalSummand_weylModule_of_lt h2 hs (show 1 < 4 by omega)
    obtain ⟨e1⟩ := nonempty_weyl_one_iso h1
    exact ⟨ι ≪≫ eqToIso (weylSeq_eq h2 hs (by omega) h1) ≪≫ e1⟩
  · obtain ⟨ι⟩ := hout i
    rw [twistScalar_eq_of_iso k _ ι, twistScalar_twist_weylSeq_of_four hs i.2]
    fin_cases i
    · simp
    · simp
    · simpa using pow_eight_eq_neg_one hs
  · rw [hσ, ← qInt_sq_two]
    fin_cases i <;> fin_cases j
    · exact h00
    · exact (hsym 0 1).trans h10
    · exact (hsym 0 2).trans h20
    · exact h10
    · exact h11
    · exact (hsym 1 2).trans h21
    · exact h20
    · exact h21
    · exact h22

end Four

section Complex

open Complex

variable {s : ℂˣ}

/-- For `s = exp(2πi/16)`, `s ^ 4` is a primitive fourth root of unity. -/
theorem isPrimitiveRoot_pow_four_of_eq_exp_sixteenth
    (hs : (s : ℂ) = exp (2 * Real.pi * I / 16)) : IsPrimitiveRoot ((s : ℂ) ^ 4) 4 :=
  isPrimitiveRoot_pow_four_of_eq_exp (a := 1) odd_one (by rw [hs, Nat.cast_one, mul_one])

/-- For `s = exp(2πi/16)`, the dimension `s ^ 2 + s ^ (-2) = 2 cos(π/4)` of the fundamental
object is the positive square root of `2`. -/
theorem sq_add_inv_sq_of_eq_exp_sixteenth (hs : (s : ℂ) = exp (2 * Real.pi * I / 16)) :
    (s : ℂ) ^ 2 + ((s : ℂ) ^ 2)⁻¹ = (Real.sqrt 2 : ℝ) := by
  have h1 : ((Real.sqrt 2 : ℝ) : ℂ) = 2 * Complex.cos ((Real.pi / 4 : ℝ) : ℂ) := by
    rw [← ofReal_cos, Real.cos_pi_div_four]
    push_cast
    ring
  rw [h1, two_cos, hs, ← exp_nat_mul, ← exp_neg]
  congr 2
  · push_cast
    ring
  · push_cast
    ring

end Complex

end FundamentalQuotient

end QuantumSl2
