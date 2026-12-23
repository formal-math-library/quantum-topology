/-
The two-dimensional evaluation module of quantum affine sl(2).
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The evaluation module of quantum affine `sl(2)`

For a Cartan datum on one index the two-dimensional matrices `x^+_r = a^r E`, `x^-_r = a^r F`,
`k = diag (v, v⁻¹)`, `h_r = ([r]_v / r) a^r diag (v^(-r), -v^r)`, `c^{1/2} = 1`, with
`v = q ^ d`, satisfy Drinfeld's relations for every `a ≠ 0` and every `v` with `v² ≠ 1`.
-/

namespace QuantumGroup

namespace QuantumAffine

open Matrix

variable {C : CartanDatum (Fin 1)} {q : ℂˣ} (a : ℂˣ)

variable (C q) in
/-- The values of the evaluation module on the generators. -/
noncomputable def evalGen : Gen (Fin 1) → Matrix (Fin 2) (Fin 2) ℂ
  | .inl (s, _, r) =>
      ((a ^ r : ℂˣ) : ℂ) • (if s = 1 then !![0, 1; 0, 0] else !![0, 0; 1, 0])
  | .inr (.inl (_, r)) =>
      (((r : ℤ) : ℂ)⁻¹ * qInt (qPow C q 0) r * ((a ^ (r : ℤ) : ℂˣ) : ℂ)) •
        Matrix.diagonal ![((qPow C q 0 ^ (-(r : ℤ)) : ℂˣ) : ℂ),
          -((qPow C q 0 ^ (r : ℤ) : ℂˣ) : ℂ)]
  | .inr (.inr (.inl (s, _))) =>
      Matrix.diagonal ![((qPow C q 0 ^ (s : ℤ) : ℂˣ) : ℂ),
        ((qPow C q 0 ^ (-(s : ℤ)) : ℂˣ) : ℂ)]
  | .inr (.inr (.inr _)) => 1

/-- The powers of the central generator act as `1`. -/
theorem eval_freeCPow (n : ℤ) : FreeAlgebra.lift ℂ (evalGen C q a) (freeCPow n) = 1 := by
  unfold freeCPow freeC
  split <;> simp [evalGen]

variable (hv : (qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ) ≠ 0)

/-- The Cartan–Drinfeld elements act by the expansions of `v^{±1} (1 - v^{∓2} a u)/(1 - a u)`. -/
theorem eval_freePhi (s : ℤˣ) (n : ℤ) :
    FreeAlgebra.lift ℂ (evalGen C q a) (freePhi C q s 0 n) =
      if (s : ℤ) * n < 0 then 0
      else if n = 0 then evalGen C q a (.inr (.inr (.inl (s, 0))))
      else (((s : ℤ) : ℂ) * ((qPow C q 0 : ℂ) - ((qPow C q 0)⁻¹ : ℂˣ)) * ((a ^ n : ℂˣ) : ℂ)) •
        Matrix.diagonal ![1, -1] := by
  set v := qPow C q 0 with hvdef
  rcases lt_or_ge ((s : ℤ) * n) 0 with h | h
  · rw [if_pos h, freePhi, if_neg (not_le.2 h), map_zero]
  rw [if_neg (not_lt.2 h), freePhi, if_pos h, map_mul, map_expCoeff, ← hvdef]
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le h
  rw [hN, Int.toNat_natCast]
  have hn : n = (s : ℤ) * N := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp at hN ⊢ <;> omega
  -- the diagonal entries of the series
  set f : ℕ → Fin 2 → ℂ := fun m => if m = 0 then 0 else
    (((s : ℤ) : ℂ) * ((v : ℂ) - (v⁻¹ : ℂˣ)) *
      ((((s : ℤ) * m : ℤ) : ℂ)⁻¹ * qInt v ((s : ℤ) * m) * ((a ^ ((s : ℤ) * m) : ℂˣ) : ℂ))) •
      ![((v ^ (-((s : ℤ) * m)) : ℂˣ) : ℂ), -((v ^ ((s : ℤ) * m) : ℂˣ) : ℂ)] with hf
  have key : (fun m : ℕ => FreeAlgebra.lift ℂ (evalGen C q a) (if hm : m = 0 then 0 else
      (((s : ℤ) : ℂ) * ((v : ℂ) - (v⁻¹ : ℂˣ))) •
        freeH 0 ⟨(s : ℤ) * m, mul_ne_zero s.ne_zero (Nat.cast_ne_zero.2 hm)⟩)) =
      fun m => Matrix.diagonalAlgHom ℂ (f m) := by
    funext m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [hf]
    · rw [dif_neg hm]
      simp only [freeH, map_smul, FreeAlgebra.lift_ι_apply, evalGen, hf, if_neg hm, smul_smul,
        Matrix.diagonalAlgHom_apply, ← Matrix.diagonal_smul, ← hvdef]
  rw [key, ← map_expCoeff]
  have entry : ∀ j : Fin 2, expCoeff f N j = expCoeff (fun m => f m j) N := fun j =>
    map_expCoeff (Pi.evalAlgHom ℂ (fun _ : Fin 2 => ℂ) j) f N
  have hden : ∀ m : ℕ, m ≠ 0 → ∀ j, (m : ℂ) * f m j =
      ((a ^ (s : ℤ) : ℂˣ) : ℂ) ^ m *
        (1 - ((v ^ (-2 * (s : ℤ) * (1 - 2 * (j : ℤ))) : ℂˣ) : ℂ) ^ m) := by
    intro m hm j
    have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
    have hmul := sub_inv_mul_qInt v ((s : ℤ) * m)
    simp only [hf, if_neg hm, Pi.smul_apply, smul_eq_mul]
    have hs : ((s : ℤ) : ℂ) * (((s : ℤ) * m : ℤ) : ℂ)⁻¹ = (m : ℂ)⁻¹ := by
      rcases Int.units_eq_one_or s with rfl | rfl <;> push_cast <;> simp [inv_neg]
    have ha : ((a ^ ((s : ℤ) * m) : ℂˣ) : ℂ) = ((a ^ (s : ℤ) : ℂˣ) : ℂ) ^ m := by
      rw [zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    have hpow : ∀ e : ℤ, ((v ^ (e * m) : ℂˣ) : ℂ) = ((v ^ e : ℂˣ) : ℂ) ^ m := fun e => by
      rw [zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    calc (m : ℂ) * (((s : ℤ) : ℂ) * ((v : ℂ) - (v⁻¹ : ℂˣ)) *
          ((((s : ℤ) * m : ℤ) : ℂ)⁻¹ * qInt v ((s : ℤ) * m) * ((a ^ ((s : ℤ) * m) : ℂˣ) : ℂ)) *
          ![((v ^ (-((s : ℤ) * m)) : ℂˣ) : ℂ), -((v ^ ((s : ℤ) * m) : ℂˣ) : ℂ)] j)
        = ((m : ℂ) * (m : ℂ)⁻¹) * (((v : ℂ) - (v⁻¹ : ℂˣ)) * qInt v ((s : ℤ) * m)) *
          ((a ^ (s : ℤ) : ℂˣ) : ℂ) ^ m *
          ![((v ^ (-((s : ℤ) * m)) : ℂˣ) : ℂ), -((v ^ ((s : ℤ) * m) : ℂˣ) : ℂ)] j := by
            rw [← ha]; linear_combination (((v : ℂ) - (v⁻¹ : ℂˣ)) * qInt v ((s : ℤ) * m) *
              ((a ^ ((s : ℤ) * m) : ℂˣ) : ℂ) * (m : ℂ) *
              ![((v ^ (-((s : ℤ) * m)) : ℂˣ) : ℂ), -((v ^ ((s : ℤ) * m) : ℂˣ) : ℂ)] j) * hs
      _ = _ := by
            rw [mul_inv_cancel₀ hm', one_mul, hmul]
            fin_cases j
            all_goals simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
              Matrix.cons_val_one, Nat.cast_zero, Nat.cast_one,
              mul_zero, sub_zero, mul_one, show (1 : ℤ) - 2 = -1 from rfl]
            all_goals rw [← hpow]
            · have e1 : ((v ^ ((s : ℤ) * m) : ℂˣ) : ℂ) * ((v ^ (-((s : ℤ) * m)) : ℂˣ) : ℂ) = 1 :=
                val_zpow_mul_neg v _
              have e2 : ((v ^ (-((s : ℤ) * m)) : ℂˣ) : ℂ) * ((v ^ (-((s : ℤ) * m)) : ℂˣ) : ℂ) =
                  ((v ^ (-2 * (s : ℤ) * m) : ℂˣ) : ℂ) :=
                val_zpow_mul_val_zpow v (by ring)
              linear_combination ((a ^ (s : ℤ) : ℂˣ) : ℂ) ^ m * e1 -
                ((a ^ (s : ℤ) : ℂˣ) : ℂ) ^ m * e2
            · have e1 : ((v ^ ((s : ℤ) * m) : ℂˣ) : ℂ) * ((v ^ (-((s : ℤ) * m)) : ℂˣ) : ℂ) = 1 :=
                val_zpow_mul_neg v _
              have e2 : ((v ^ ((s : ℤ) * m) : ℂˣ) : ℂ) * ((v ^ ((s : ℤ) * m) : ℂˣ) : ℂ) =
                  ((v ^ (-2 * (s : ℤ) * -1 * m) : ℂˣ) : ℂ) :=
                val_zpow_mul_val_zpow v (by ring)
              linear_combination ((a ^ (s : ℤ) : ℂˣ) : ℂ) ^ m * e1 -
                ((a ^ (s : ℤ) : ℂˣ) : ℂ) ^ m * e2
  have value : expCoeff f N = if N = 0 then 1 else fun j : Fin 2 =>
      (1 - ((v ^ (-2 * (s : ℤ) * (1 - 2 * (j : ℤ))) : ℂˣ) : ℂ)) * ((a ^ (s : ℤ) : ℂˣ) : ℂ) ^ N := by
    funext j
    rw [entry, expCoeff_ratio _ _ _ (fun m hm => hden m hm j) N]
    split <;> rfl
  rw [value, Matrix.diagonalAlgHom_apply]
  simp only [freeK, FreeAlgebra.lift_ι_apply, evalGen, ← hvdef, Matrix.diagonal_mul_diagonal]
  rcases eq_or_ne N 0 with hN0 | hN0
  · have : n = 0 := by simp [hn, hN0]
    subst hN0
    simp [this]
  · have : n ≠ 0 := by rw [hn]; exact mul_ne_zero s.ne_zero (by exact_mod_cast hN0)
    rw [if_neg this, if_neg hN0, ← Matrix.diagonal_smul]
    congr 1
    funext j
    have ha : ((a ^ n : ℂˣ) : ℂ) = ((a ^ (s : ℤ) : ℂˣ) : ℂ) ^ N := by
      rw [hn, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]
    rcases Int.units_eq_one_or s with rfl | rfl
    all_goals fin_cases j
    all_goals simp [ha, zpow_neg]
    all_goals field_simp
    all_goals ring

include hv in
/-- The evaluation values respect Drinfeld's relations. -/
theorem evalGen_rel (u w : FreeAlgebra ℂ (Gen (Fin 1))) (h : Rel C q u w) :
    FreeAlgebra.lift ℂ (evalGen C q a) u = FreeAlgebra.lift ℂ (evalGen C q a) w := by
  set v := qPow C q 0 with hvdef
  have hc : C.cartan 0 0 = 2 := C.cartan_diag 0
  rcases h with ⟨s, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩
  · simp [freeC, evalGen]
  · simp [freeC, evalGen]
  · simp only [Fin.eq_zero i, freeK, map_mul, map_one, FreeAlgebra.lift_ι_apply, evalGen,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    fin_cases j <;> simp [zpow_neg, hvdef.symm, zpow_ne_zero, mul_inv_cancel₀, inv_mul_cancel₀]
  · simp [Fin.eq_zero i, Fin.eq_zero j]
  · simp only [Fin.eq_zero i, Fin.eq_zero j, freeK, freeH, map_mul, FreeAlgebra.lift_ι_apply,
      evalGen, mul_smul_comm, smul_mul_assoc, Matrix.diagonal_mul_diagonal]
    congr 2
    funext p
    exact mul_comm _ _
  · simp only [Fin.eq_zero i, Fin.eq_zero j, hc, freeK, freeX, map_mul, map_smul,
      FreeAlgebra.lift_ι_apply, evalGen, ← hvdef]
    rcases Int.units_eq_one_or s with rfl | rfl <;> ext p p' <;> fin_cases p <;> fin_cases p' <;>
      simp [Matrix.vecMul_diagonal] <;> field_simp
  · rcases eq_or_ne ((r : ℤ) + t) 0 with h0 | h0
    · simp only [Fin.eq_zero i, Fin.eq_zero j, freeH, map_sub, map_mul, FreeAlgebra.lift_ι_apply,
        evalGen, h0, if_true, map_smul, eval_freeCPow, sub_self, smul_zero]
      simp [Matrix.diagonal_mul_diagonal, smul_smul, mul_comm]
    · simp only [Fin.eq_zero i, Fin.eq_zero j, freeH, map_sub, map_mul, FreeAlgebra.lift_ι_apply,
        evalGen, h0, if_false, map_zero]
      simp [Matrix.diagonal_mul_diagonal, smul_smul, mul_comm]
  · have hq2 : qInt v ((r : ℤ) * 2) =
        qInt v r * (((v ^ (r : ℤ) : ℂˣ) : ℂ) + ((v ^ (-(r : ℤ)) : ℂˣ) : ℂ)) := by
      apply mul_left_cancel₀ hv
      rw [← mul_assoc, sub_inv_mul_qInt, sub_inv_mul_qInt, mul_two, zpow_add, neg_add, zpow_add]
      simp only [Units.val_mul]
      ring
    simp only [Fin.eq_zero i, Fin.eq_zero j, hc, freeH, freeX, map_sub, map_mul, map_smul,
      eval_freeCPow, one_mul, FreeAlgebra.lift_ι_apply, evalGen, ← hvdef, hq2]
    rcases Int.units_eq_one_or s with rfl | rfl <;> ext p p' <;> fin_cases p <;> fin_cases p' <;>
      simp [zpow_add, Matrix.vecMul_diagonal]
    all_goals ring
  · rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp [freeX, evalGen]
  · rw [map_smul, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, eval_freeCPow,
      eval_freeCPow, one_mul, one_mul, Fin.eq_zero i, eval_freePhi a, eval_freePhi a,
      ← hvdef]
    simp only [freeX, FreeAlgebra.lift_ι_apply, evalGen, Units.val_one, one_mul, Units.val_neg,
      neg_mul, Int.neg_neg_iff_pos, Int.cast_neg, Int.cast_one, if_true]
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    rw [if_neg hne]
    have hv2 : (v : ℂ) ^ 2 - 1 ≠ 0 := fun e => hv (by
      simp only [Units.val_inv_eq_inv_val]
      field_simp
      rw [e, mul_zero])
    rcases lt_trichotomy (r + l) 0 with h0 | h0 | h0
    · rw [if_pos h0, if_neg (by omega : ¬ 0 < r + l), if_neg h0.ne]
      ext p p'
      fin_cases p <;> fin_cases p' <;> simp [zpow_add] <;> field_simp
    · rw [if_neg (by omega : ¬ r + l < 0), if_pos h0, if_neg (by omega : ¬ 0 < r + l), if_pos h0]
      have : (a : ℂ) ^ r * (a : ℂ) ^ l = 1 := by
        rw [← zpow_add₀ a.ne_zero, h0, zpow_zero]
      ext p p'
      fin_cases p <;> fin_cases p' <;> simp [← hvdef]
      all_goals field_simp
      · exact this
      · linear_combination (1 - (v : ℂ) ^ 2) * this
    · rw [if_neg (by omega : ¬ r + l < 0), if_neg h0.ne', if_pos h0]
      ext p p'
      fin_cases p <;> fin_cases p' <;> simp [zpow_add] <;> field_simp
  · exact absurd (Subsingleton.elim i j) hij
  · exact absurd (Subsingleton.elim i j) hij

variable (C q) in
/-- The evaluation module of quantum affine `sl(2)`, as an algebra map into two by two matrices. -/
noncomputable def evalRep : QuantumAffine C q →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  lift (evalGen C q a) (evalGen_rel a hv)

end QuantumAffine

end QuantumGroup
