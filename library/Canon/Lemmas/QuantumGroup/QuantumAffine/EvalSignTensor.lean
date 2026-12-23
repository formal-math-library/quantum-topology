/-
A module of quantum affine sl(2) at q = i on the product of two evaluation modules.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalSlTwo
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial
import Canon.QuantumGroup.QuantumAffineModule
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# A tensor product of evaluation modules at `q = i`

The currents on the product of the evaluation modules at `a` and `-a` are
`x^+_r = (-a)^r Δ(e)`, `x^-_r = a^r Δ(f)`, and the `h_r` vanish.

* `EvalSign.tensorEnd`: the representation.
* `EvalSign.tensor_isTypeOne`: it is of type 1.
-/

open Matrix

namespace QuantumGroup.QuantumAffine.EvalSign

/-- The unit `i` of `ℂ`. -/
noncomputable def unitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- The action of the generators on the tensor product, on the products of the basis vectors. -/
noncomputable def tensorGen (a : ℂˣ) : Gen (Fin 1) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | .inl (s, _, r) =>
      if s = 1 then (((-a) ^ r : ℂˣ) : ℂ) •
        (kroneckerMap (· * ·) !![0, 1; 0, 0] (diagonal ![Complex.I, -Complex.I]) +
          kroneckerMap (· * ·) 1 !![0, 1; 0, 0])
      else ((a ^ r : ℂˣ) : ℂ) •
        (kroneckerMap (· * ·) !![0, 0; 1, 0] 1 +
          kroneckerMap (· * ·) (diagonal ![-Complex.I, Complex.I]) !![0, 0; 1, 0])
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) =>
      kroneckerMap (· * ·) (diagonal ![Complex.I, -Complex.I]) (diagonal ![Complex.I, -Complex.I])
  | .inr (.inr (.inr _)) => 1

/-- The value of `unitI`. -/
theorem coe_unitI : (unitI : ℂ) = Complex.I := rfl

/-- `i - i⁻¹` is not zero. -/
theorem unitI_sub_inv :
    (qPow (CartanDatum.typeA 1) unitI 0 : ℂ) -
      ((qPow (CartanDatum.typeA 1) unitI 0)⁻¹ : ℂˣ) ≠ 0 := by
  simp [qPow, unitI, CartanDatum.typeA, CartanDatum.ofSymm, Complex.inv_I]

/-- The Cartan modes of positive degree vanish. -/
theorem tensor_freePhi (a : ℂˣ) (s : ℤˣ) (n : ℤ) :
    FreeAlgebra.lift ℂ (tensorGen a) (freePhi (CartanDatum.typeA 1) unitI s 0 n) =
      if n = 0 then tensorGen a (.inr (.inr (.inl (s, 0)))) else 0 := by
  rw [freePhi]
  split
  · next h =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [expCoeff_zero, freeK]
    · rw [if_neg hn, map_mul, map_expCoeff]
      have hN : ((s : ℤ) * n).toNat ≠ 0 := by
        rcases Int.units_eq_one_or s with rfl | rfl <;> simp at h ⊢ <;> omega
      have hz : ∀ b : ℕ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, (∀ m, b m = 0) →
          expCoeff b ((s : ℤ) * n).toNat = 0 := by
        intro b hb
        refine Finset.sum_eq_zero fun l _ => ?_
        have : (PowerSeries.mk fun m => if m = 0 then 0 else b m) = 0 := by ext m; simp [hb]
        rw [this]
        rcases l with _ | l <;> simp [hN]
      rw [hz _ fun m => by split <;> simp [freeH, tensorGen], mul_zero]
  · next h =>
    rw [map_zero, if_neg]
    rintro rfl
    simp at h

/-- The tensor product of the two evaluation modules is a module. -/
noncomputable def tensorHom (a : ℂˣ) :
    QuantumAffine (CartanDatum.typeA 1) unitI →ₐ[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  lift (tensorGen a) (by
    have hd : qPow (CartanDatum.typeA 1) unitI 0 = unitI := by
      simp [qPow, CartanDatum.typeA, CartanDatum.ofSymm]
    have hc : ∀ n : ℤ, FreeAlgebra.lift ℂ (tensorGen a) (freeCPow n) = 1 := by
      intro n
      unfold freeCPow freeC
      split <;> simp [tensorGen]
    have hi : ∀ n : ℤ, qInt unitI (n * 2) = 0 := by
      intro n
      apply mul_left_cancel₀ unitI_sub_inv
      rw [hd, sub_inv_mul_qInt, mul_zero, sub_eq_zero, mul_comm, zpow_mul, zpow_neg, zpow_mul]
      have h2 : unitI ^ (2 : ℤ) = -1 := Units.ext (by simp [unitI])
      rw [h2, ← inv_zpow]
      simp
    rintro u w (⟨s, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
      ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
      ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
      ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩)
    · simp [freeC, tensorGen]
    · simp [freeC, tensorGen]
    · simp only [freeK, map_mul, map_one, FreeAlgebra.lift_ι_apply, tensorGen]
      rw [← mul_kronecker_mul]
      ext ⟨p, p'⟩ ⟨t, t'⟩
      fin_cases p <;> fin_cases p' <;> fin_cases t <;> fin_cases t' <;> simp
    · simp [freeK, tensorGen]
    · simp [freeK, freeH, tensorGen]
    · obtain rfl := Fin.eq_zero i
      obtain rfl := Fin.eq_zero j
      simp only [freeK, freeX, map_mul, map_smul, FreeAlgebra.lift_ι_apply, tensorGen,
        CartanDatum.cartan_diag, hd]
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        simp only [if_true, if_neg (show (-1 : ℤˣ) ≠ 1 by decide), mul_smul_comm, smul_mul_assoc,
          mul_add, add_mul, ← mul_kronecker_mul] <;>
        ext ⟨p, p'⟩ ⟨t, t'⟩ <;>
        fin_cases p <;> fin_cases p' <;> fin_cases t <;> fin_cases t' <;>
        simp [unitI, zpow_ofNat, zpow_neg, Matrix.vecMul_diagonal, mul_comm]
    · split <;> simp [freeH, tensorGen, hc]
    · obtain rfl := Fin.eq_zero i
      obtain rfl := Fin.eq_zero j
      rw [hd, CartanDatum.cartan_diag, hi, mul_zero, zero_smul]
      simp [freeH, freeX, tensorGen]
    · have hsq : ∀ e e' : ℤ, tensorGen a (.inl (s, 0, e)) * tensorGen a (.inl (s, 0, e')) = 0 := by
        intro e e'
        simp only [tensorGen]
        rcases Int.units_eq_one_or s with rfl | rfl <;>
          simp only [if_true, if_neg (show (-1 : ℤˣ) ≠ 1 by decide), mul_smul_comm, smul_mul_assoc,
            mul_add, add_mul, ← mul_kronecker_mul] <;>
          ext ⟨p, p'⟩ ⟨t, t'⟩ <;>
          fin_cases p <;> fin_cases p' <;> fin_cases t <;> fin_cases t' <;> simp [Matrix.vecMul_diagonal]
      obtain rfl := Fin.eq_zero i
      obtain rfl := Fin.eq_zero j
      simp [freeX, hsq]
    · obtain rfl := Fin.eq_zero i
      rw [map_smul, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, hc, hc, one_mul, one_mul,
        tensor_freePhi, tensor_freePhi]
      have hK : ∀ s : ℤˣ, tensorGen a (.inr (.inr (.inl (s, 0)))) =
          tensorGen a (.inr (.inr (.inl (1, 0)))) := fun s => rfl
      rw [hK (-1), sub_self, smul_zero]
      simp only [freeX, FreeAlgebra.lift_ι_apply, tensorGen, if_true,
        if_neg (show (-1 : ℤˣ) ≠ 1 by decide), mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
        ← mul_kronecker_mul]
      ext ⟨p, p'⟩ ⟨t, t'⟩
      fin_cases p <;> fin_cases p' <;> fin_cases t <;> fin_cases t' <;> simp [Matrix.vecMul_diagonal] <;> ring
    · exact absurd (Subsingleton.elim i j) hij
    · exact absurd (Subsingleton.elim i j) hij)

/-- The representation on functions on the products of basis vectors. -/
noncomputable def tensorEnd (a : ℂˣ) :
    QuantumAffine (CartanDatum.typeA 1) unitI →ₐ[ℂ] Module.End ℂ (Fin 2 × Fin 2 → ℂ) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 2 × Fin 2)).toAlgHom.comp (tensorHom a)

/-- An element acts on the tensor product by its matrix. -/
theorem tensorEnd_apply (a : ℂˣ) (z : QuantumAffine (CartanDatum.typeA 1) unitI)
    (w : Fin 2 × Fin 2 → ℂ) : tensorEnd a z w = (tensorHom a z).mulVec w :=
  rfl
/-- The module of the tensor product is of type 1. -/
theorem tensor_isTypeOne (a : ℂˣ) :
    IsTypeOne (CartanDatum.typeA 1) unitI (RepModule (tensorEnd a)) := by
    have hd : qPow (CartanDatum.typeA 1) unitI 0 = unitI := by
      simp [qPow, CartanDatum.typeA, CartanDatum.ofSymm]
    refine ⟨fun v => ?_, eq_top_iff.2 fun v _ => ?_⟩
    · obtain ⟨u, rfl⟩ := (RepModule.of (tensorEnd a)).surjective v
      rw [RepModule.smul_of]
      simp [tensorEnd_apply, tensorHom, cHalf, freeC, tensorGen]
    · obtain ⟨u, rfl⟩ := (RepModule.of (tensorEnd a)).surjective v
      have hu : u = (fun p => if p.1 = p.2 then u p else 0) +
          fun p => if p.1 = p.2 then 0 else u p := by
        funext p; simp only [Pi.add_apply]; split <;> simp
      rw [hu, map_add]
      refine add_mem (Submodule.mem_iSup_of_mem (fun _ => 2) ?_)
        (Submodule.mem_iSup_of_mem (fun _ => 0) ?_) <;>
      · intro i
        rw [Fin.eq_zero i, RepModule.smul_of, ← map_smul, hd]
        congr 1
        rw [tensorEnd_apply]
        funext ⟨p, p'⟩
        fin_cases p <;> fin_cases p' <;>
          simp [tensorHom, k, freeK, tensorGen, Matrix.mulVec, dotProduct,
            Fintype.sum_prod_type, coe_unitI]

/-- `x^-_1` is `a` times `x^-_0` on the tensor product. -/
theorem x_minus_one_smul (a : ℂˣ) (t : RepModule (tensorEnd a)) :
    x (CartanDatum.typeA 1) unitI (-1) 0 1 • t =
      (a : ℂ) • x (CartanDatum.typeA 1) unitI (-1) 0 0 • t := by
  obtain ⟨u, rfl⟩ := (RepModule.of (tensorEnd a)).surjective t
  rw [RepModule.smul_of, RepModule.smul_of, ← map_smul]
  congr 1
  simp only [← Matrix.smul_mulVec, tensorEnd_apply]
  congr 1
  simp [tensorHom, x, freeX, tensorGen, smul_add]

end QuantumGroup.QuantumAffine.EvalSign
