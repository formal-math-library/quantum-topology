/-
Cartan subalgebras of the Lie algebra of the special linear groups.
-/
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearAdjoint
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearKilling
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SpecialLinearTwist
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Cartan subalgebras of `𝔰𝔩_n`

The diagonal matrices form a Cartan subalgebra of `𝔰𝔩_n`.  No inner automorphism of `SL₃` is `-1`
on a Cartan subalgebra `H`: it would fix the traceless part of the square of an element of `H`,
which lies in `H`, so this part vanishes; a traceless matrix of size three with scalar square has
square zero, and a nonzero such matrix is not semisimple.  For `SL₂` the inverse transpose is inner.

## Main results

* `StatementNotions.isCartanSubalgebra_diagonalLie`: the diagonal matrices.
* `StatementNotions.map_inverseTranspose`: the inverse transpose is `-1` on them.
* `StatementNotions.exists_inverseTranspose_two_eq`: the inverse transpose of `SL₂`.
* `StatementNotions.not_forall_adjoint_eq_neg`: inner automorphisms of `SL₃`.
-/

noncomputable section

open Matrix HopfAlgebra HopfAlgebra.SpecialLinearFunctions TensorProduct
open GarsideBaxter.MooreTachikawa

namespace StatementNotions

variable (n : ℕ)

/-- The tangent vectors of `SL_n` with diagonal matrix. -/
def diagonalLie : LieSubalgebra ℂ (PointDerivation ℂ (SpecialLinearFunctions ℂ n)) where
  carrier := {ξ | (tangentMatrix ξ).IsDiag}
  add_mem' {ξ η} hξ hη := (congrArg IsDiag (map_add _ ξ η)).mpr (hξ.add hη)
  zero_mem' := (congrArg IsDiag (map_zero _)).mpr isDiag_zero
  smul_mem' c ξ hξ := (congrArg IsDiag (map_smul _ c ξ)).mpr (hξ.smul c)
  lie_mem' {ξ η} hξ hη := by
    change (tangentMatrix ⁅ξ, η⁆).IsDiag
    rw [tangentMatrix_lie, ← IsDiag.diagonal_diag hξ, ← IsDiag.diagonal_diag hη,
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact (isDiag_diagonal _).sub (isDiag_diagonal _)

variable {n}

/-- Membership among the diagonal tangent vectors. -/
theorem mem_diagonalLie {ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ n)} :
    ξ ∈ diagonalLie n ↔ (tangentMatrix ξ).IsDiag :=
  Iff.rfl

variable (n)

/-- The diagonal tangent vectors of `SL_n` form a Cartan subalgebra. -/
theorem isCartanSubalgebra_diagonalLie : (diagonalLie n).IsCartanSubalgebra := by
  have hab : IsLieAbelian (diagonalLie n) := ⟨fun ξ η ↦ Subtype.ext (tangentMatrix_injective (by
    rw [LieSubalgebra.coe_bracket, tangentMatrix_lie, ← IsDiag.diagonal_diag ξ.2,
      ← IsDiag.diagonal_diag η.2, diagonal_mul_diagonal, diagonal_mul_diagonal, sub_eq_zero.2]
    · exact (map_zero _).symm
    · exact congrArg diagonal (funext fun i ↦ mul_comm _ _)))⟩
  refine ⟨inferInstance, le_antisymm (fun ξ hξ i j hij ↦ ?_) (LieSubalgebra.le_normalizer _)⟩
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal (Pi.single i 1 - Pi.single j 1)
  obtain ⟨η, hη⟩ := exists_tangent (k := ℂ) (M := D) (by simp [D, trace_diagonal])
  have h := (LieSubalgebra.mem_normalizer_iff _ ξ).1 hξ η (mem_diagonalLie.2
    (hη ▸ isDiag_diagonal _)) hij
  rw [tangentMatrix_lie, hη, Matrix.sub_apply, mul_diagonal, diagonal_mul] at h
  simp [hij, hij.symm] at h
  show tangentMatrix ξ i j = 0
  linear_combination (-1 / 2 : ℂ) * h

/-- The inverse transpose is `-1` on the diagonal tangent vectors. -/
theorem map_inverseTranspose {ξ : PointDerivation ℂ (SpecialLinearFunctions ℂ n)}
    (hξ : ξ ∈ diagonalLie n) :
    PointDerivation.map (GroupInvolution.inverseTransposeHom n) ξ = -ξ :=
  tangentMatrix_injective ((GroupInvolution.tangentMatrix_inverseTranspose ξ).trans (by
    rw [map_neg, ← IsDiag.diagonal_diag (mem_diagonalLie.1 hξ), diagonal_transpose]))

/-- The inverse transpose of `SL₂` is conjugation by a point. -/
theorem exists_inverseTranspose_two_eq : ∃ g : (ComplexAlgebraicGroup.specialLinear 2).Point,
    (GroupInvolution.inverseTranspose 2).hom = pointConjugationHom g := by
  have hJ : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by simp [det_fin_two]
  let g : SpecialLinearFunctions ℂ 2 →ₐ[ℂ] ℂ := lift !![0, 1; -1, 0] hJ
  have hg : ∀ i j, g (entry ℂ 2 i j) = !![0, 1; -1, 0] i j := fun i j ↦ lift_entry _ hJ i j
  have hinv : ∀ i j, pointInv g (entry ℂ 2 i j) = !![0, -1; 1, 0] i j := fun i j ↦ by
    refine (congrFun (congrFun (pointMatrix_pointInv (n := 2) g) i) j).trans ?_
    rw [pointMatrix_lift, adjugate_fin_two_of]
    simp
  have hc : ∀ i j, Coalgebra.comul (R := ℂ) (entry ℂ 2 i j) =
    ∑ l, entry ℂ 2 i l ⊗ₜ[ℂ] entry ℂ 2 l j := comulAlg_entry ℂ 2
  refine ⟨g, BialgHom.ext fun f ↦ DFunLike.congr_fun (algHom_ext
    (f := GroupInvolution.inverseTransposeAlg 2) (g := pointConjugation g) fun i j ↦ ?_) f⟩
  rw [GroupInvolution.inverseTransposeAlg_entry, pointConjugation, AlgHom.comp_apply]
  fin_cases i <;> fin_cases j <;>
    simp [adjugate_fin_two, generic, rightShift, leftShift, hc, hg, hinv, Fin.sum_univ_two]

/-- A traceless matrix of size three with scalar square has square zero. -/
theorem eq_zero_of_mul_self_eq_smul_one {X : Matrix (Fin 3) (Fin 3) ℂ} (hX : X.trace = 0) {c : ℂ}
    (h : X * X = c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) : c = 0 := by
  have h1 : c • X.adjugate = X.det • X := by
    rw [← one_mul (X.adjugate), ← smul_mul_assoc, ← h, mul_assoc, mul_adjugate, mul_smul_one]
  have h2 := congrArg Matrix.trace h1
  rw [trace_smul, trace_smul, hX, smul_zero] at h2
  have h3 : (X * X).trace = -2 * X.adjugate.trace := by
    have h22 : X 2 2 = -X 0 0 - X 1 1 := by
      rw [trace_fin_three] at hX
      linear_combination hX
    simp [trace_fin_three, adjugate_fin_three, mul_apply, Fin.sum_univ_three, h22]
    ring
  rw [h, trace_smul, trace_one] at h3
  simp at h2 h3
  rcases h2 with h2 | h2
  · exact h2
  · simpa [h2] using h3

/-- No inner automorphism of `SL₃` is `-1` on a Cartan subalgebra. -/
theorem not_forall_adjoint_eq_neg (g : SpecialLinearFunctions ℂ 3 →ₐ[ℂ] ℂ)
    (H : LieSubalgebra ℂ (PointDerivation ℂ (SpecialLinearFunctions ℂ 3)))
    [hH : H.IsCartanSubalgebra] : ¬ ∀ ξ ∈ H, PointDerivation.adjoint g ξ = -ξ := by
  intro hneg
  have hK : LieAlgebra.IsKilling ℂ (PointDerivation ℂ (SpecialLinearFunctions ℂ 3)) :=
    ComplexAlgebraicGroup.SpecialLinearLie.isKilling
  have hfin : FiniteDimensional ℂ (PointDerivation ℂ (SpecialLinearFunctions ℂ 3)) :=
    FiniteDimensional.of_injective tangentMatrix tangentMatrix_injective
  let P := g.mapMatrix (generic ℂ 3)
  have hP : P.det = 1 := by
    rw [← AlgHom.map_det, det_generic, map_one]
  have hPP : P.adjugate * P = 1 := by rw [adjugate_mul, hP, one_smul]
  -- elements of the Cartan subalgebra have square zero
  have hsq : ∀ ξ ∈ H, tangentMatrix ξ * tangentMatrix ξ = 0 := by
    intro ξ hξ
    let X := tangentMatrix ξ
    let c : ℂ := (X * X).trace / 3
    let Y : Matrix (Fin 3) (Fin 3) ℂ := X * X - c • 1
    have hY : Y.trace = 0 := by
      simp [Y, trace_sub, trace_smul, c]
    obtain ⟨η, hη⟩ := exists_tangent hY
    have hηH : η ∈ H := by
      rw [← hH.self_normalizing, LieSubalgebra.mem_normalizer_iff]
      intro ζ hζ
      have hcomm : X * tangentMatrix ζ = tangentMatrix ζ * X := by
        have h := congrArg Subtype.val (trivial_lie_zero H H (⟨ξ, hξ⟩ : H) ⟨ζ, hζ⟩)
        rw [LieSubalgebra.coe_bracket] at h
        have h' := congrArg tangentMatrix h
        rw [tangentMatrix_lie] at h'
        exact sub_eq_zero.1 (h'.trans (map_zero _))
      have h0 : ⁅η, ζ⁆ = 0 := tangentMatrix_injective (by
        rw [tangentMatrix_lie, hη, map_zero, sub_eq_zero, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, hcomm,
          ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc])
      rw [h0]
      exact H.zero_mem
    have h1 : P * X * P.adjugate = -X := by
      rw [← tangentMatrix_adjoint_point, hneg ξ hξ, map_neg]
    have h2 : P * Y * P.adjugate = -Y := by
      rw [← hη, ← tangentMatrix_adjoint_point, hneg η hηH, map_neg]
    have h3 : P * Y * P.adjugate = Y := by
      have : P * (X * X) * P.adjugate = (P * X * P.adjugate) * (P * X * P.adjugate) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P.adjugate P, hPP, Matrix.one_mul]
      rw [Matrix.mul_sub, Matrix.sub_mul, this, h1, neg_mul_neg, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, mul_adjugate, hP, one_smul]
    have hY0 : Y = 0 := by
      have h4 : (2 : ℂ) • Y = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero, ← h2, h3]
      exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
    have hXX : X * X = c • 1 := sub_eq_zero.1 hY0
    rw [show tangentMatrix ξ * tangentMatrix ξ = c • 1 from hXX,
      eq_zero_of_mul_self_eq_smul_one (trace_tangentMatrix ξ) hXX, zero_smul]
  have hnt : Nontrivial (PointDerivation ℂ (SpecialLinearFunctions ℂ 3)) := by
    obtain ⟨ξ, hξ⟩ := exists_tangent (k := ℂ) (M := single (0 : Fin 3) 1 1) (by simp)
    exact ⟨ξ, 0, fun h ↦ by simpa [h] using (congrFun (congrFun hξ 0) 1).symm⟩
  refine LieSubalgebra.ne_bot_of_isCartanSubalgebra H ((LieSubalgebra.eq_bot_iff _).2 fun ξ hξ ↦ ?_)
  have hss := LieAlgebra.IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra hξ
  have hnil : IsNilpotent (LieAlgebra.ad ℂ _ ξ) := by
    refine ⟨3, LinearMap.ext fun η ↦ tangentMatrix_injective ?_⟩
    have h0 := hsq ξ hξ
    have h1 : ∀ M, tangentMatrix ξ * (tangentMatrix ξ * M) = 0 := fun M ↦ by
      rw [← Matrix.mul_assoc, h0, Matrix.zero_mul]
    simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, LieAlgebra.ad_apply,
      tangentMatrix_lie, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc, h0, h1, Matrix.mul_zero, sub_zero, zero_sub, LinearMap.zero_apply, map_zero,
      neg_zero]
  have had := Module.End.eq_zero_of_isNilpotent_isSemisimple hnil hss
  have hc : ξ ∈ LieAlgebra.center ℂ (PointDerivation ℂ (SpecialLinearFunctions ℂ 3)) :=
    (LieModule.mem_maxTrivSubmodule ℂ _ _ ξ).2 fun η ↦ by
      rw [← lie_skew]
      exact neg_eq_zero.2 (LinearMap.congr_fun had η)
  rwa [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at hc

end StatementNotions
