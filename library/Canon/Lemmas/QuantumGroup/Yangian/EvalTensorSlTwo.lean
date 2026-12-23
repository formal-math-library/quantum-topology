/-
The tensor product of two evaluation modules of the Yangian of sl(2).
-/
import Canon.Lemmas.Analysis.RationalSeriesGeometric
import Canon.Lemmas.Analysis.SimplePoleResidue
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.QuantumGroup.Yangian.EvalSlTwo
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# A tensor product of two evaluation modules of the Yangian of `𝔰𝔩₂`

The tensor product of the evaluation modules at `3` and `1`, the first one moved by `-1`, so that
its currents have their pole at `2`.  With `H = diag(1, -1)` and `E`, `F` the matrix units, `ξ_r` is
`2^r H ⊗ 1 + 1 ⊗ H + ħ (2^r - 1) H ⊗ H`, `x^+_r` is `2^r E ⊗ 1 + (1 - ħ H) ⊗ E` and `x^-_r` is
`1 ⊗ F + 2^r F ⊗ (1 + ħ H)`: the second terms are the values at `1` and at `2` of the two series
`ξ(u)`.

The file also has the fields of an evaluation module, with which the actions are compared.
-/

noncomputable section

open TensorProduct
open scoped Kronecker

namespace YangianEvalTensor

open QuantumGroup QuantumGroup.Yangian YangianEvalSlTwo

variable {h : ℂ}

variable (h) in
/-- The matrix of `x^+_r`, in `t = 2^r`. -/
def raising (t : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  t • (!![0, 1; 0, 0] ⊗ₖ 1) + !![1 - h, 0; 0, 1 + h] ⊗ₖ !![0, 1; 0, 0]

variable (h) in
/-- The matrix of `x^-_r`, in `t = 2^r`. -/
def lowering (t : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  1 ⊗ₖ !![0, 0; 1, 0] + t • (!![0, 0; 1, 0] ⊗ₖ !![1 + h, 0; 0, 1 - h])

variable (h) in
/-- The matrix of `ξ_r`, in `t = 2^r`. -/
def cartan (t : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  t • (!![1, 0; 0, -1] ⊗ₖ 1) + 1 ⊗ₖ !![1, 0; 0, -1] +
    (h * (t - 1)) • (!![1, 0; 0, -1] ⊗ₖ !![1, 0; 0, -1])

/-- The Cartan matrices commute. -/
theorem cartan_comm (t u : ℂ) : ⁅cartan h t, cartan h u⁆ = 0 := by
  simp only [Ring.lie_def, cartan, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  module

/-- The commutator of raising and lowering. -/
theorem raising_lowering (t u : ℂ) : ⁅raising h t, lowering h u⁆ = cartan h (t * u) := by
  simp only [Ring.lie_def, raising, lowering, cartan, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.mul_fin_two]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp <;> ring

/-- The weight and exchange relations of a raising current. -/
theorem cartan_raising (t u : ℂ) :
    ⁅cartan h 1, raising h u⁆ = (2 : ℂ) • raising h u ∧
      ⁅cartan h (2 * t), raising h u⁆ - ⁅cartan h t, raising h (2 * u)⁆ =
        h • (cartan h t * raising h u + raising h u * cartan h t) := by
  constructor <;>
  · simp only [Ring.lie_def, raising, cartan, mul_add, add_mul, smul_mul_assoc,
      mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.mul_fin_two]
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp <;> ring

/-- The weight and exchange relations of a lowering current. -/
theorem cartan_lowering (t u : ℂ) :
    ⁅cartan h 1, lowering h u⁆ = (-2 : ℂ) • lowering h u ∧
      ⁅cartan h (2 * t), lowering h u⁆ - ⁅cartan h t, lowering h (2 * u)⁆ =
        (-h) • (cartan h t * lowering h u + lowering h u * cartan h t) := by
  constructor <;>
  · simp only [Ring.lie_def, lowering, cartan, mul_add, add_mul, smul_mul_assoc,
      mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.mul_fin_two]
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp <;> ring

/-- The exchange relation between two raising or two lowering currents. -/
theorem exchange (t u : ℂ) :
    ⁅raising h (2 * t), raising h u⁆ - ⁅raising h t, raising h (2 * u)⁆ =
        h • (raising h t * raising h u + raising h u * raising h t) ∧
      ⁅lowering h (2 * t), lowering h u⁆ - ⁅lowering h t, lowering h (2 * u)⁆ =
        (-h) • (lowering h t * lowering h u + lowering h u * lowering h t) := by
  constructor <;>
  · simp only [Ring.lie_def, raising, lowering, mul_add, add_mul, smul_mul_assoc,
      mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.mul_fin_two]
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp
    all_goals ring

variable (h) in
/-- The values on the generators. -/
def val : Gen (Fin 1) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | .x true _ r => raising h (2 ^ r)
  | .x false _ r => lowering h (2 ^ r)
  | .xi _ r => cartan h (2 ^ r)

/-- These values respect the relations of the Yangian of `𝔰𝔩₂` at every `ħ`. -/
theorem val_rel ⦃p q : FreeAlgebra ℂ (Gen (Fin 1))⦄ (hpq : Rel CartanDatum.slTwo h p q) :
    FreeAlgebra.lift ℂ (val h) p = FreeAlgebra.lift ℂ (val h) q := by
  have hp : ∀ i j : Fin 1, CartanDatum.slTwo.pairing i j = 2 := by decide
  cases hpq with
  | serre e i j hij => exact absurd (Subsingleton.elim i j) hij
  | xPlus_xMinus_of_ne i j hij => exact absurd (Subsingleton.elim i j) hij
  | xi_xi i j r s => simpa [free, Ring.lie_def, val] using cartan_comm (2 ^ r) (2 ^ s)
  | xPlus_xMinus i r s =>
    simpa [free, Ring.lie_def, val, pow_add] using raising_lowering (2 ^ r) (2 ^ s)
  | xi_zero_x e i j s =>
    cases e
    · simpa [free, Ring.lie_def, val, hp, sgn] using (cartan_lowering 1 (2 ^ s)).1
    · simpa [free, Ring.lie_def, val, hp, sgn] using (cartan_raising 1 (2 ^ s)).1
  | xi_x e i j r s =>
    cases e
    · simpa [free, Ring.lie_def, val, hp, sgn, pow_succ', smul_add,
        show -(h * 2) / 2 = -h by ring] using
        (cartan_lowering (2 ^ r) (2 ^ s)).2
    · simpa [free, Ring.lie_def, val, hp, sgn, pow_succ', smul_add] using
        (cartan_raising (2 ^ r) (2 ^ s)).2
  | x_x e i j r s =>
    cases e
    · simpa [free, Ring.lie_def, val, hp, sgn, pow_succ', smul_add,
        show -(h * 2) / 2 = -h by ring] using
        (exchange (2 ^ r) (2 ^ s)).2
    · simpa [free, Ring.lie_def, val, hp, sgn, pow_succ', smul_add] using
        (exchange (2 ^ r) (2 ^ s)).1

/-- Matrices as endomorphisms of the product of the two spaces. -/
def pairEnd : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ≃ₐ[ℂ]
    Module.End ℂ (Eval h 3 ⊗[ℂ] Eval h 1) :=
  Matrix.toLinAlgEquiv ((evalBasis h 3).tensorProduct (evalBasis h 1))

/-- A Kronecker product acts factor by factor. -/
theorem pairEnd_kronecker (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    pairEnd (A ⊗ₖ B) = TensorProduct.map (evalEnd h 3 A) (evalEnd h 1 B) := by
  change Matrix.toLin _ _ (A ⊗ₖ B) = _
  rw [Matrix.toLin_kronecker]
  exact congrArg₂ TensorProduct.map (LinearMap.congr_fun (congrArg LinearEquiv.toLinearMap
      Matrix.toLin_eq_toLin') A)
    (LinearMap.congr_fun (congrArg LinearEquiv.toLinearMap Matrix.toLin_eq_toLin') B)

variable (h) in
/-- The action on the product of the two spaces. -/
def rep : Yangian CartanDatum.slTwo h →ₐ[ℂ] Module.End ℂ (Eval h 3 ⊗[ℂ] Eval h 1) :=
  pairEnd.toAlgHom.comp (RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (val h), val_rel⟩)

variable (h) in
/-- The tensor product as a module over the Yangian. -/
abbrev Tensor : Type :=
  RepModule (rep h)

/-- The identification of `V ⊗ W` with the tensor product. -/
def ident : Eval h 3 ⊗[ℂ] Eval h 1 ≃ₗ[ℂ] Tensor h :=
  RepModule.of (rep h)

/-- The currents `x^+_r`. -/
theorem ident_symm_xPlus (r : ℕ) (v : Eval h 3) (w : Eval h 1) :
    ident.symm (x CartanDatum.slTwo h true 0 r • ident (v ⊗ₜ w)) =
      (2 : ℂ) ^ r • (evalEnd h 3 !![0, 1; 0, 0] v ⊗ₜ w) +
        evalEnd h 3 !![1 - h, 0; 0, 1 + h] v ⊗ₜ evalEnd h 1 !![0, 1; 0, 0] w := by
  change rep h (x CartanDatum.slTwo h true 0 r) (v ⊗ₜ w) = _
  simp only [rep, x, AlgHom.comp_apply, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply, val, raising]
  simp [pairEnd_kronecker]

/-- The currents `x^-_r`. -/
theorem ident_symm_xMinus (r : ℕ) (v : Eval h 3) (w : Eval h 1) :
    ident.symm (x CartanDatum.slTwo h false 0 r • ident (v ⊗ₜ w)) =
      v ⊗ₜ evalEnd h 1 !![0, 0; 1, 0] w +
        (2 : ℂ) ^ r • (evalEnd h 3 !![0, 0; 1, 0] v ⊗ₜ evalEnd h 1 !![1 + h, 0; 0, 1 - h] w) := by
  change rep h (x CartanDatum.slTwo h false 0 r) (v ⊗ₜ w) = _
  simp only [rep, x, AlgHom.comp_apply, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply, val, lowering]
  simp [pairEnd_kronecker]

/-- The Cartan currents `ξ_r`. -/
theorem ident_symm_xi (r : ℕ) (v : Eval h 3) (w : Eval h 1) :
    ident.symm (xi CartanDatum.slTwo h 0 r • ident (v ⊗ₜ w)) =
      (2 : ℂ) ^ r • (evalEnd h 3 !![1, 0; 0, -1] v ⊗ₜ w) + v ⊗ₜ evalEnd h 1 !![1, 0; 0, -1] w +
        (h * ((2 : ℂ) ^ r - 1)) •
          (evalEnd h 3 !![1, 0; 0, -1] v ⊗ₜ evalEnd h 1 !![1, 0; 0, -1] w) := by
  change rep h (xi CartanDatum.slTwo h 0 r) (v ⊗ₜ w) = _
  simp only [rep, xi, AlgHom.comp_apply, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply, val, cartan]
  simp [pairEnd_kronecker]

/-- The value of `x^±(u)` on an evaluation module. -/
theorem value_xOp {a : ℂ} (s : Bool) {u : ℂ} (hu : u ≠ a) :
    RationalSeries.value (xOp CartanDatum.slTwo h (Eval h a) s 0) u =
      (u - a)⁻¹ • unitOp h a s := by
  rw [show xOp CartanDatum.slTwo h (Eval h a) s 0 = _ from funext fun r => xOp_eval s r]
  exact RationalSeries.value_pow_smul a _ hu

/-- The pole of `x^±(u)` on an evaluation module. -/
theorem poles_xOp (h a : ℂ) (s : Bool) :
    RationalSeries.poles (xOp CartanDatum.slTwo h (Eval h a) s 0) = {a} := by
  rw [show xOp CartanDatum.slTwo h (Eval h a) s 0 = _ from funext fun r => xOp_eval s r]
  refine RationalSeries.poles_pow_smul a ?_
  cases s
  · exact evalEnd_ne_zero 1 0 (by simp)
  · exact evalEnd_ne_zero 0 1 (by simp)

/-- The value of `ξ(u)` on an evaluation module. -/
theorem xiField_eval {a u : ℂ} (hu : u ≠ a) :
    xiField CartanDatum.slTwo h (Eval h a) 0 u =
      1 + (h * (u - a)⁻¹) • evalEnd h a !![1, 0; 0, -1] := by
  rw [xiField, show xiOp CartanDatum.slTwo h (Eval h a) 0 = _ from funext fun r => xiOp_eval r,
    RationalSeries.value_pow_smul a _ hu, smul_smul]

end YangianEvalTensor

end
