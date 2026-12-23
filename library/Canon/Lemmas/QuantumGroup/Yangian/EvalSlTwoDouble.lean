/-
A two-dimensional module of the Yangian of sl(2) with symmetrizer 2, and a rescaled basis.
-/
import Canon.Lemmas.Analysis.RationalSeriesGeometric
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.QuantumGroup.Yangian.EvalSlTwo

/-!
# Variants of the evaluation module of the Yangian of `𝔰𝔩₂`

* `YangianEvalSlTwoDouble.rescale`: the evaluation module with its basis rescaled by `diag(1, 2)`.
* `YangianEvalSlTwoDouble.doubleHom`: the evaluation module at `0` for the symmetrizer `2`, at
  `ħ = -1/2`, with the values of its fields on the basis vectors.
-/

noncomputable section

namespace YangianEvalSlTwoDouble

open QuantumGroup QuantumGroup.Yangian YangianEvalSlTwo

/-- The identification of the evaluation module with itself by `diag(1, 2)`. -/
def rescale (h a : ℂ) : Eval h a ≃ₗ[ℂ] Eval h a :=
  LinearEquiv.ofLinearMap (evalDiag h a ![1, 2]) (evalDiag h a ![1, 2⁻¹])
    (by rw [← Module.End.mul_eq_comp, ← map_mul, ← Module.End.one_eq_id, ← map_one (evalDiag h a)]
        congr 1; ext j; fin_cases j <;> simp)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, ← Module.End.one_eq_id, ← map_one (evalDiag h a)]
        congr 1; ext j; fin_cases j <;> simp)

variable {h : ℂ}

/-- The generators at `0` of the two-dimensional evaluation module for the symmetrizer `d = 2`:
`x^+_0 = 2E`, `x^-_0 = F` and `ξ_0 = 2H`. -/
def doubleVal : Gen Unit → Matrix (Fin 2) (Fin 2) ℂ
  | .x true _ r => (0 : ℂ) ^ r • !![0, 2; 0, 0]
  | .x false _ r => (0 : ℂ) ^ r • !![0, 0; 1, 0]
  | .xi _ r => (0 : ℂ) ^ r • !![2, 0; 0, -2]

/-- These matrices satisfy the relations of the Yangian for the symmetrizer `2`. -/
theorem doubleVal_rel ⦃p q : FreeAlgebra ℂ (Gen Unit)⦄
    (hpq : Rel (CartanDatum.rankOne 2 two_pos) h p q) :
    FreeAlgebra.lift ℂ doubleVal p = FreeAlgebra.lift ℂ doubleVal q := by
  have hp : ∀ i j : Unit, (CartanDatum.rankOne 2 two_pos).pairing i j = 4 := by decide
  cases hpq with
  | serre e i j hij => exact absurd (Subsingleton.elim i j) hij
  | xPlus_xMinus_of_ne i j hij => exact absurd (Subsingleton.elim i j) hij
  | xi_xi i j r s =>
    ext m n; fin_cases m <;> fin_cases n <;>
      simp [free, Ring.lie_def, doubleVal] <;> ring
  | xPlus_xMinus i r s =>
    ext m n; fin_cases m <;> fin_cases n <;>
      simp [free, Ring.lie_def, doubleVal] <;> ring
  | xi_zero_x e i j s =>
    cases e <;>
    · ext m n; fin_cases m <;> fin_cases n <;>
        simp [free, Ring.lie_def, doubleVal, hp, sgn] <;> ring
  | xi_x e i j r s =>
    cases e <;>
    · ext m n; fin_cases m <;> fin_cases n <;>
        simp [free, Ring.lie_def, doubleVal, hp, sgn] <;> ring
  | x_x e i j r s =>
    cases e <;>
    · ext m n; fin_cases m <;> fin_cases n <;>
        simp [free, Ring.lie_def, doubleVal, hp, sgn]

/-- The action at `ħ = -1/2` given by these matrices. -/
def doubleHom : Yangian (CartanDatum.rankOne 2 two_pos) (-1 / 2) →ₐ[ℂ]
    Module.End ℂ (Fin 2 → ℂ) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 2)).toAlgHom.comp
    (RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ doubleVal, doubleVal_rel⟩)

/-- The field `ξ(u)` on the first basis vector. -/
theorem xiField_double {u : ℂ} (hu : u ≠ 0) :
    xiField (CartanDatum.rankOne 2 two_pos) (-1 / 2) (RepModule doubleHom) () u
        (RepModule.of doubleHom ![1, 0]) = (1 - u⁻¹) • RepModule.of doubleHom ![1, 0] := by
  set T : RepModule doubleHom := RepModule.of doubleHom ![1, 0] with hT
  have hxi : ∀ r, xiOp (CartanDatum.rankOne 2 two_pos) (-1 / 2) (RepModule doubleHom) () r =
      (0 : ℂ) ^ r • xiOp (CartanDatum.rankOne 2 two_pos) (-1 / 2) (RepModule doubleHom) () 0 := by
    intro r
    refine LinearMap.ext fun v => ?_
    change Matrix.toLinAlgEquiv' (RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ doubleVal,
      doubleVal_rel⟩ (xi (CartanDatum.rankOne 2 two_pos) (-1 / 2) () r)) (v : Fin 2 → ℂ) =
      (0 : ℂ) ^ r • Matrix.toLinAlgEquiv' (RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ doubleVal,
        doubleVal_rel⟩ (xi (CartanDatum.rankOne 2 two_pos) (-1 / 2) () 0)) (v : Fin 2 → ℂ)
    simp only [xi, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, doubleVal,
      pow_zero, one_smul, map_smul]
    rfl
  have hxi0 : xiOp (CartanDatum.rankOne 2 two_pos) (-1 / 2) (RepModule doubleHom) () 0 T =
      (2 : ℂ) • T := by
    change Matrix.toLinAlgEquiv' (RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ doubleVal,
      doubleVal_rel⟩ (xi (CartanDatum.rankOne 2 two_pos) (-1 / 2) () 0)) ![1, 0] =
      (2 : ℂ) • (![1, 0] : Fin 2 → ℂ)
    rw [xi, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
    ext j; fin_cases j <;> simp [doubleVal, Matrix.toLinAlgEquiv'_apply]
  rw [xiField, show xiOp (CartanDatum.rankOne 2 two_pos) (-1 / 2) (RepModule doubleHom) () = _
      from funext hxi, RationalSeries.value_pow_smul 0 _ hu, LinearMap.add_apply,
    Module.End.one_apply, LinearMap.smul_apply, LinearMap.smul_apply, hxi0, smul_smul, smul_smul,
    sub_zero, sub_smul, one_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- The value at `1` of the series of `x^+`, times `ħ`, sends the second basis vector to minus
the first. -/
theorem xOp_double :
    ((-1 / 2 : ℂ) • RationalSeries.value
      (xOp (CartanDatum.rankOne 2 two_pos) (-1 / 2) (RepModule doubleHom) true ()) 1)
        (RepModule.of doubleHom ![0, 1]) = -RepModule.of doubleHom ![1, 0] := by
  set T : RepModule doubleHom := RepModule.of doubleHom ![1, 0] with hT
  set B : RepModule doubleHom := RepModule.of doubleHom ![0, 1] with hB
  have hx : ∀ r, xOp (CartanDatum.rankOne 2 two_pos) (-1 / 2) (RepModule doubleHom) true () r B =
      (0 : ℂ) ^ r • (2 : ℂ) • T := by
    intro r
    change Matrix.toLinAlgEquiv' (RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ doubleVal,
      doubleVal_rel⟩ (x (CartanDatum.rankOne 2 two_pos) (-1 / 2) true () r)) ![0, 1] =
      (0 : ℂ) ^ r • (2 : ℂ) • (![1, 0] : Fin 2 → ℂ)
    rw [x, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
    ext j; fin_cases j <;> simp [doubleVal, Matrix.toLinAlgEquiv'_apply]
  have hop : xOp (CartanDatum.rankOne 2 two_pos) (-1 / 2) (RepModule doubleHom) true () =
      fun r => (0 : ℂ) ^ r •
        xOp (CartanDatum.rankOne 2 two_pos) (-1 / 2) (RepModule doubleHom) true () 0 := by
    funext r
    refine LinearMap.ext fun v => ?_
    change Matrix.toLinAlgEquiv' (RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ doubleVal,
      doubleVal_rel⟩ (x (CartanDatum.rankOne 2 two_pos) (-1 / 2) true () r)) (v : Fin 2 → ℂ) =
      (0 : ℂ) ^ r • Matrix.toLinAlgEquiv' (RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ doubleVal,
        doubleVal_rel⟩ (x (CartanDatum.rankOne 2 two_pos) (-1 / 2) true () 0)) (v : Fin 2 → ℂ)
    simp only [x, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply, doubleVal,
      pow_zero, one_smul, map_smul]
    rfl
  rw [hop, RationalSeries.value_pow_smul 0 _ one_ne_zero, LinearMap.smul_apply,
    LinearMap.smul_apply, hx 0, pow_zero, one_smul, smul_smul, smul_smul]
  norm_num

end YangianEvalSlTwoDouble

end
