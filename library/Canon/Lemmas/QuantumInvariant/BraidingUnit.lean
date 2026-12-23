/-
The braiding of a sum of highest weight modules is invertible.
-/
import Canon.QuantumInvariant.LinkValue
import Canon.Lemmas.QuantumInvariant.HighestWeightLattice
import Canon.Lemmas.QuantumInvariant.HighestWeightDominant

/-!
# Invertibility of the braiding

The braiding `QuantumGroup.braiding` of a sum of highest weight modules, along a reduced word of
the longest element of the Weyl group, is an invertible matrix: the product formula for the
R-matrix has an inverse of the same shape.

## Main results

* `QuantumGroup.isUnit_det_submatrix_rMatrix`: for a module that is the sum of its weight spaces,
  the matrix of the product formula `QuantumGroup.rMatrixFormula` along any word, composed with the
  exchange of the two factors, is invertible.
* `QuantumGroup.isUnit_det_braiding`: the braiding of a sum of highest weight modules along a
  reduced word of the longest element is invertible.
-/

namespace QuantumGroup

open QuantumInvariant

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
variable {K : Type*} [Field K] (s : Kˣ)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)

/-- For a module that is the sum of its weight spaces, at a parameter that is not a root of
unity, the matrix of the product formula for the R-matrix along any word, composed with the
exchange of the two factors, is invertible: the product formula has a right inverse in the
tensor square of the matrix algebra. -/
theorem isUnit_det_submatrix_rMatrix (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (w : List I) :
    IsUnit ((Matrix.kroneckerAlgEquiv ι ι K
      (rMatrixFormula (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K))
        (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
        (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ) w)).submatrix id Prod.swap).det := by
  obtain ⟨N, hN⟩ := exists_dividedPower_eq_zero (ρ := ρ) hq hW
  obtain ⟨-, R', -, h1, -⟩ := rMatrix_mem_and_exists_inverse (k := K) (B := Matrix ι ι K)
    ⊤ ⊤ ⊤ (fun _ _ _ _ => Subring.mem_top _) (fun _ _ _ _ => Subring.mem_top _)
    (fun _ _ _ _ => Subring.mem_top _)
    (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K))
    (fun μ ν => ((s ^ C.scaledWeightForm (-μ) ν : Kˣ) : K))
    (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
    (fun _ _ => Subring.mem_top _) (fun _ _ => Subring.mem_top _)
    (fun μ ν => by
      rw [CartanDatum.scaledWeightForm_neg_left, ← Units.val_mul, ← zpow_add, add_neg_cancel,
        zpow_zero, Units.val_one])
    (fun _ => Subring.mem_top _) (fun _ => Subring.mem_top _)
    (fun _ _ => Subring.mem_top _) (fun _ _ => Subring.mem_top _) (fun _ => Subring.mem_top _)
    (weightProj_mul_self hq hW)
    (fun μ ν h => weightProj_mul_of_ne hq hW h) (finite_setOf_weightProj_ne_zero hq hW)
    (finsum_weightProj hq hW)
    (fun i => by rw [eDiv, dividedPower_zero, map_one])
    (fun i => by rw [fDiv, dividedPower_zero, map_one])
    (fun i t u => by
      rw [eDiv, eDiv, eDiv, ← map_mul, dividedPower_mul_dividedPower _ _
        (KBinomial.qFactorial_ne_zero (pow_d_pow_ne_one hq i) _), map_smul])
    ⟨N, fun i t ht => (hN i t ht).1⟩
    (fun i => (braidElt_mul_braidElt_inv_matrix hq hW i).1)
    (fun i => (braidElt_mul_braidElt_inv_matrix hq hW i).2) w
  refine Matrix.isUnit_det_of_right_inverse
    (B := (Matrix.kroneckerAlgEquiv ι ι K R').submatrix Prod.swap id) ?_
  have h2 := Matrix.submatrix_mul_equiv (Matrix.kroneckerAlgEquiv ι ι K
    (rMatrixFormula (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K))
      (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ)
      (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ) w))
    (Matrix.kroneckerAlgEquiv ι ι K R') id (Equiv.prodComm ι ι) id
  rw [Equiv.coe_prodComm] at h2
  rw [h2, ← map_mul, h1, map_one, Matrix.submatrix_id_id]

/-- The braiding of a sum of highest weight modules along a reduced word of the longest
element is invertible. -/
theorem isUnit_det_braiding (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (col : ι → I → ℤ)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ col) (w₀ : List I) (hw₀ : C.IsLongestWord w₀) :
    IsUnit (braiding C s ρ ρ w₀).det := by
  rw [braiding_of_isLongestWord hw₀]
  exact isUnit_det_submatrix_rMatrix C s ρ hq (hρ.iSup_weightVectors_eq_top hq) w₀

end QuantumGroup
