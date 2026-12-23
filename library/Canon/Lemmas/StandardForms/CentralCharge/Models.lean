import Canon.Lemmas.NumberTheory.AlgebraicAutomorphism
import Canon.Lemmas.QuantumSl2.IsingModularData
import Canon.Lemmas.TensorCat.ClassFusion
import Canon.Lemmas.TensorCat.VecG.Modular
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Modular categories with a Galois action on their S-matrix

* The complex vector spaces graded by `ℤ/5` with the cyclic cocycle of `ζ²`, `ζ = exp (2πi/5)`:
  a modular category with S-matrix `(ζ^(xy))`, and an automorphism of the algebraic numbers with
  `ζ ↦ ζ²`.
* The quotient category of quantum `sl₂` with the fusion rules of the Ising category: its
  S-matrix in a labelling with the unit at `0`, and an automorphism with `√2 ↦ -√2`.
-/

namespace StandardForms.CentralCharge

open CategoryTheory MonoidalCategory TensorCat Polynomial
open TensorCat.VecG groupCohomology.mulAbelianCocycles₃

/-- The primitive fifth root of unity `exp (2 π i / 5)`, as a unit. -/
noncomputable def fifthRoot : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ))) (Complex.exp_ne_zero _)

/-- `ζ` has order five. -/
theorem isPrimitiveRoot_fifthRoot : IsPrimitiveRoot fifthRoot 5 := by
  rw [← IsPrimitiveRoot.coe_units_iff]
  exact Complex.isPrimitiveRoot_exp 5 (by norm_num)

/-- The cyclic abelian 3-cocycle of `ζ²` on `ℤ/5`, with braiding scalars `ζ^(2xy)`. -/
noncomputable def cyclicFive :
    groupCohomology.mulAbelianCocycles₃ (Multiplicative (ZMod 5)) ℂˣ :=
  cyclic (fifthRoot ^ 2)
    (by rw [← pow_mul]; exact isPrimitiveRoot_fifthRoot.pow_eq_one_iff_dvd _ |>.2 ⟨4, rfl⟩)
    (by rw [← pow_mul]; exact isPrimitiveRoot_fifthRoot.pow_eq_one_iff_dvd _ |>.2 ⟨10, rfl⟩)

/-- The complex vector spaces graded by `ℤ/5` with the braiding `ζ^(2xy)` are modular. -/
theorem isModular_cyclicFive : IsModular ℂ (VecG.twist cyclicFive) := by
  refine (VecG.isModular_twist_cyclic_iff _ _ _).2 ?_
  rw [← pow_mul, Nat.Coprime.orderOf_pow (by rw [← isPrimitiveRoot_fifthRoot.eq_orderOf]; decide),
    ← isPrimitiveRoot_fifthRoot.eq_orderOf]

/-- The class of the degree `x`. -/
noncomputable def classFive (x : ZMod 5) :
    SimpleClass (VecG ℂ (toCocycle cyclicFive)) :=
  simpleClassEquiv ℂ (toCocycle cyclicFive) (Multiplicative.ofAdd x)

/-- The S-matrix of the example is `(ζ^(xy))`. -/
theorem dualSMatrix_cyclicFive (x y : ZMod 5) :
    dualSMatrix ℂ (VecG.twist cyclicFive) (classFive x) (classFive y) =
      (fifthRoot : ℂ) ^ (x * y).val := by
  rw [dualSMatrix_apply, classFive, classFive, VecG.endScalar_sPairing_twist_rightDual_out,
    ← Units.val_mul, ← Units.val_pow_eq_pow_val]
  congr 1
  change (fifthRoot ^ 2) ^ (((-x).val) * y.val) * (fifthRoot ^ 2) ^ (y.val * (-x).val) = _
  rw [← pow_mul, ← pow_mul, ← pow_add, pow_eq_pow_iff_modEq, ← isPrimitiveRoot_fifthRoot.eq_orderOf]
  revert x y
  decide

/-- Some automorphism of the algebraic numbers sends `ζ` to `ζ²`. -/
theorem exists_algEquiv_fifthRoot :
    ∃ (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) (hζ : (fifthRoot : ℂ) ∈ algebraicClosure ℚ ℂ),
      ((σ ⟨_, hζ⟩ : algebraicClosure ℚ ℂ) : ℂ) = (fifthRoot : ℂ) ^ 2 := by
  have hζ := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  obtain ⟨σ, hm, hσζ⟩ := algebraicNumbers_exists_algEquiv_eq
    (z := (fifthRoot : ℂ)) (w := (fifthRoot : ℂ) ^ 2)
    ((hζ.isIntegral (by norm_num)).tower_top (A := ℚ)).isAlgebraic (by
      rw [show (fifthRoot : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ)) from rfl,
        ← cyclotomic_eq_minpoly_rat hζ (by norm_num), aeval_def, eval₂_eq_eval_map, map_cyclotomic,
        ← IsRoot.def, isRoot_cyclotomic_iff]
      exact hζ.pow_of_coprime 2 (by norm_num))
  exact ⟨σ, hm, hσζ⟩

open QuantumSl2 in
/-- The S-matrix of the Ising quotient of quantum `sl₂`, with the unit at the label `0`, and an
automorphism of the algebraic numbers that changes the sign of `d = ±√2`. -/
theorem exists_quantumSl2_algEquiv_neg {s : ℂˣ} (hs : IsPrimitiveRoot ((s : ℂ) ^ 4) 4) :
    letI : IsFusion ℂ (FundamentalQuotient s) :=
      (FundamentalQuotient.isModular_twist_four hs).1.1
    ∃ (d : ℂ) (e : Fin 3 ≃ SimpleClass (FundamentalQuotient s))
      (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) (hm : d ∈ algebraicClosure ℚ ℂ),
      d ^ 2 = 2 ∧ SimpleClass.unit ℂ (FundamentalQuotient s) = e 0 ∧
      ((σ ⟨d, hm⟩ : algebraicClosure ℚ ℂ) : ℂ) = -d ∧
      ∀ i j, dualSMatrix ℂ (FundamentalQuotient.twist s) (e i) (e j) =
        (!![1, d, 1; d, 0, -d; 1, -d, 1] : Matrix (Fin 3) (Fin 3) ℂ) i j := by
  classical
  let _ : IsFusion ℂ (FundamentalQuotient s) := (FundamentalQuotient.isModular_twist_four hs).1.1
  obtain ⟨d, hd, e, h0, -, -, hS⟩ := FundamentalQuotient.exists_twistMatrix_dualSMatrix_of_four hs
  have hu : SimpleClass.unit ℂ (FundamentalQuotient s) = e 0 := by
    have := IsFusion.simple_unit ℂ (FundamentalQuotient s)
    obtain ⟨f⟩ := h0
    rw [← (e 0).out_eq]
    exact Quotient.sound ⟨f.symm⟩
  have hmin : minpoly ℚ d = X ^ 2 - C 2 := by
    refine (minpoly.eq_of_irreducible_of_monic
      (X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_)
      (by simp [hd]) (monic_X_pow_sub_C _ two_ne_zero)).symm
    refine irrational_sqrt_two ⟨|b|, ?_⟩
    push_cast
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    exact_mod_cast hb
  have halg : IsAlgebraic ℚ d :=
    ⟨X ^ 2 - C 2, (monic_X_pow_sub_C (2 : ℚ) two_ne_zero).ne_zero, by simp [hd]⟩
  obtain ⟨σ, hm, hσd⟩ := algebraicNumbers_exists_algEquiv_eq (z := d) (w := -d) halg
    (by rw [hmin]; simp [hd])
  have hval : ∀ i j, dualSMatrix ℂ (FundamentalQuotient.twist s) (e i) (e j) =
      (!![1, d, 1; d, 0, -d; 1, -d, 1] : Matrix (Fin 3) (Fin 3) ℂ) i j := fun i j => by
    rw [hS, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact ⟨d, e, σ, hm, hd, hu, hσd, hval⟩

end StandardForms.CentralCharge
