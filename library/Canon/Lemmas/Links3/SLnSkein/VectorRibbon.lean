/-
The twist of the category of the vector representation of quantum sl_n is a ribbon structure.
-/
import Canon.Lemmas.Comodule.Dimension
import Canon.Lemmas.Pivotal.CurlRibbon
import Canon.Published3.SLnSkein.Crossing
import Canon.Published3.SLnSkein.VectorCategory

/-!
# The ribbon structure of the category of the vector representation

* `Published3.SLnVector.VectorCat.induction`: induction on the objects.
* `Published3.SLnVector.VectorCat.finrank_dual`, `Published3.SLnVector.VectorCat.exists_finrank`:
  the dimensions of the objects.
* `Published3.SLnVector.VectorCat.braiding_inv_strand`: the inverse of the braiding of two strands
  is a crossing.
* `Published3.SLnVector.VectorCat.twist_strand`, `Published3.SLnVector.VectorCat.twist_dual`: the
  twist is `(-1)^(n-1) q^((1-n²)/n)` on the vector comodule and on its duals.
* `Published3.SLnVector.VectorCat.isTwist_twist`: the balancing axiom.
* `Published3.SLnVector.VectorCat.isRibbon_twist`: the twist commutes with duality.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory QuantumGroup FDComod

namespace Published3.SLnVector.VectorCat

variable {v : ℂˣ} {n : ℕ}

/-- Induction on the objects of the category. -/
theorem induction {P : VectorCat v n → Prop} (unit : P (𝟙_ (VectorCat v n)))
    (strand : P (strand v n))
    (dual : ∀ (D : FDComod ℂ (OqSL ℂ (v ^ (2 * n)) n).1)
      (p : ExactPairing (OqSL.vectorComodule (v ^ (2 * n)) n) D), P ⟨D, .dual p⟩)
    (tensor : ∀ X Y : VectorCat v n, P X → P Y → P (X ⊗ Y)) (X : VectorCat v n) : P X := by
  obtain ⟨X, hX⟩ := X
  induction hX with
  | unit => exact unit
  | vector => exact strand
  | dual p => exact dual _ p
  | tensor _ _ iX iY => exact tensor _ _ iX iY

/-! ### Dimensions -/

/-- A dual of the vector comodule has the dimension `n`. -/
theorem finrank_dual {D : FDComod ℂ (OqSL ℂ (v ^ (2 * n)) n).1}
    (p : ExactPairing (OqSL.vectorComodule (v ^ (2 * n)) n) D) : Module.finrank ℂ D = n := by
  let V := OqSL.vectorComodule (v ^ (2 * n)) n
  let b : Module.Basis (Fin n) ℂ V := Pi.basisFun ℂ (Fin n)
  have hb := isComatrix_coeff V b
  let M := ofMatrix (fun i j => HopfAlgebra.antipode ℂ (coeff V b j i)) hb.transpose_antipode
  let p' : ExactPairing (ofMatrix (coeff V b) hb) M :=
    exactPairingOfMatrix _ _ hb hb.transpose_antipode hb.sum_mul_antipode hb.sum_antipode_mul
  let e : D ≅ M := rightDualIso p (exactPairingCongrLeft (isoOfMatrix V b))
  exact (finrank_eq_of_iso e).trans (Module.finrank_fin_fun ℂ)

/-- The dimensions of the objects are powers of `n`. -/
theorem exists_finrank (X : VectorCat v n) : ∃ m, Module.finrank ℂ X.obj = n ^ m := by
  induction X using induction with
  | unit => exact ⟨0, (Module.finrank_self ℂ).trans (pow_zero n).symm⟩
  | strand => exact ⟨1, (Module.finrank_fin_fun ℂ).trans (pow_one n).symm⟩
  | dual D p => exact ⟨1, (finrank_dual p).trans (pow_one n).symm⟩
  | tensor X Y iX iY =>
    obtain ⟨m, hm⟩ := iX
    obtain ⟨l, hl⟩ := iY
    exact ⟨m + l, by rw [pow_add, ← hm, ← hl]; exact finrank_tensorObj X.obj Y.obj⟩

/-! ### The braiding of two strands -/

/-- The r-form on two generators is an entry of a crossing. -/
theorem form_x_x (v : ℂˣ) (n : ℕ) (b : Bool) (m l i j : Fin n) :
    (OqSL.rForm (scale_pow_mul v n)).form (OqSL.x m l) (OqSL.x i j) =
      (crossing v n b b : Matrix _ _ ℂ) (i, m) (l, j) := by
  rw [OqSL.rForm_form_x, OqSL.rCoeff_apply, OqSL.rRep_x, rMat_apply]
  change _ = crossingMatrix v n b b _ _
  rw [crossingMatrix, if_pos rfl, Matrix.smul_apply, Matrix.submatrix_apply, glRMatrix,
    Matrix.of_apply, smul_eq_mul, mul_add]
  simp only [Prod.swap, id, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  grind

/-- The inverse of the braiding of two strands is the crossing, with the factors read in the
opposite order. -/
theorem braiding_inv_strand (v : ℂˣ) (n : ℕ) (b : Bool) (i j : Fin n) :
    FDComod.Hom.toLinearMap (β_ (strand v n) (strand v n)).inv.hom
      ((Pi.single i 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ)) =
      ∑ x : Fin n × Fin n, (crossing v n b b : Matrix _ _ ℂ) x (j, i) •
        ((Pi.single x.2 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single x.1 1 : Fin n → ℂ)) := by
  have h := (OqSL.rForm (scale_pow_mul v n)).braidMap_basis (OqSL.vectorComodule _ n)
    (OqSL.vectorComodule _ n) (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) i j
  simp only [VerlindeSL.coeff_vectorComodule, form_x_x v n b, Pi.basisFun_apply] at h
  refine h.trans ?_
  rw [Finset.sum_comm, Fintype.sum_prod_type]

/-! ### The twist -/

/-- The factor of the kink of the signed pivot on one strand. -/
private def kinkFactor (v : ℂˣ) (n : ℕ) : ℂˣ :=
  (-1) ^ (n - 1) * ((v ^ 2)⁻¹ * (v ^ (2 * n)) ^ n)

private theorem coe_kinkFactor : (kinkFactor v n : ℂ) =
    (-1 : ℂ) ^ (n - 1) * ((((v ^ 2)⁻¹ : ℂˣ) : ℂ) * ((v ^ (2 * n) : ℂˣ) : ℂ) ^ n) := by
  rw [kinkFactor]
  push_cast
  rfl

private theorem kinkFactor_eq [NeZero n] : kinkFactor v n = SLnVector.twist v n := by
  have hn : 0 < n ^ 2 := pow_pos (NeZero.pos n) 2
  rw [kinkFactor, SLnVector.twist]
  congr 1
  rw [inv_mul_eq_iff_eq_mul, ← pow_mul, ← pow_add]
  congr 1
  rw [mul_assoc, ← pow_two]
  omega

private theorem twist_inv_strand_aux :
    (twist v n).inv.app (strand v n) = (kinkFactor v n : ℂ) • 𝟙 _ := by
  rw [coe_kinkFactor]
  exact ObjectProperty.hom_ext _ (signedKink_vectorComodule (scale_pow_mul v n))

private theorem twist_inv_dual_aux {D : FDComod ℂ (OqSL ℂ (v ^ (2 * n)) n).1}
    (p : ExactPairing (OqSL.vectorComodule (v ^ (2 * n)) n) D) :
    (twist v n).inv.app ⟨D, .dual p⟩ = (kinkFactor v n : ℂ) • 𝟙 _ := by
  rw [coe_kinkFactor]
  exact ObjectProperty.hom_ext _ (signedKink_dual (scale_pow_mul v n) p)

private theorem twist_eq_of_inv {X : VectorCat v n} {t : ℂˣ}
    (h : (twist v n).inv.app X = (t : ℂ) • 𝟙 X) :
    (twist v n).hom.app X = ((t⁻¹ : ℂˣ) : ℂ) • 𝟙 X := by
  rw [← cancel_mono ((twist v n).inv.app X), Iso.hom_inv_id_app, h]
  simp

/-- The inverse of the twist of the vector comodule. -/
theorem twist_inv_strand [NeZero n] :
    (twist v n).inv.app (strand v n) = (SLnVector.twist v n : ℂ) • 𝟙 _ := by
  rw [twist_inv_strand_aux, kinkFactor_eq]

/-- The inverse of the twist of a dual of the vector comodule. -/
theorem twist_inv_dual [NeZero n] {D : FDComod ℂ (OqSL ℂ (v ^ (2 * n)) n).1}
    (p : ExactPairing (OqSL.vectorComodule (v ^ (2 * n)) n) D) :
    (twist v n).inv.app ⟨D, .dual p⟩ = (SLnVector.twist v n : ℂ) • 𝟙 _ := by
  rw [twist_inv_dual_aux p, kinkFactor_eq]

/-- The twist of the vector comodule. -/
theorem twist_strand [NeZero n] :
    (twist v n).hom.app (strand v n) = (((SLnVector.twist v n)⁻¹ : ℂˣ) : ℂ) • 𝟙 _ :=
  twist_eq_of_inv twist_inv_strand

/-- The twist of a dual of the vector comodule. -/
theorem twist_dual [NeZero n] {D : FDComod ℂ (OqSL ℂ (v ^ (2 * n)) n).1}
    (p : ExactPairing (OqSL.vectorComodule (v ^ (2 * n)) n) D) :
    (twist v n).hom.app ⟨D, .dual p⟩ = (((SLnVector.twist v n)⁻¹ : ℂˣ) : ℂ) • 𝟙 _ :=
  twist_eq_of_inv (twist_inv_dual p)

/-- The twist of the chosen dual of the vector comodule. -/
theorem twist_rightDual_strand [NeZero n] :
    (twist v n).hom.app ((strand v n)ᘁ : VectorCat v n) =
      (((SLnVector.twist v n)⁻¹ : ℂˣ) : ℂ) • 𝟙 _ :=
  let p : ExactPairing (strand v n) (strand v n)ᘁ := HasRightDual.exact
  twist_dual
    { coevaluation' := p.coevaluation'.hom
      evaluation' := p.evaluation'.hom
      coevaluation_evaluation' := congrArg InducedCategory.Hom.hom p.coevaluation_evaluation'
      evaluation_coevaluation' := congrArg InducedCategory.Hom.hom p.evaluation_coevaluation' }

/-- The balancing axiom for the twist. -/
theorem isTwist_twist : TensorCat.IsTwist (twist v n) := by
  intro X Y
  have h : (twist v n).inv.app (X ⊗ Y) =
      ((twist v n).inv.app X ⊗ₘ (twist v n).inv.app Y) ≫ (β_ Y X).inv ≫ (β_ X Y).inv :=
    ObjectProperty.hom_ext _ (signedKink_tensor _ X.obj Y.obj)
  rw [← cancel_mono ((twist v n).inv.app (X ⊗ Y)), Iso.hom_inv_id_app, h]
  simp only [Functor.id_obj, Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app]
  simp

/-- The mate of a multiple of the identity. -/
theorem rightMate_smul_id (X Y : VectorCat v n) [ExactPairing X Y] (a : ℂ) :
    Pivotal.rightMate X Y X Y (a • 𝟙 X) = a • 𝟙 Y := by
  refine Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := X) (X' := Y) ?_
  rw [Pivotal.rightMate_evaluation X Y X Y]
  simp

/-- A dual of the vector comodule is its dual in the category. -/
@[instance_reducible]
noncomputable def strandPairing {D : FDComod ℂ (OqSL ℂ (v ^ (2 * n)) n).1}
    (p : ExactPairing (OqSL.vectorComodule (v ^ (2 * n)) n) D) :
    ExactPairing (strand v n) ⟨D, .dual p⟩ :=
  let _ : ExactPairing ((IsStrandProduct v n).ι.obj (strand v n))
    ((IsStrandProduct v n).ι.obj ⟨D, .dual p⟩) := p
  .ofFullyFaithful (IsStrandProduct v n).ι _ _

/-- Every object has a dual for which the mate of the twist is the twist. -/
theorem exists_rightMate_twist (X : VectorCat v n) : ∃ (Y : VectorCat v n) (_ : ExactPairing X Y),
    Pivotal.rightMate X Y X Y ((twist v n).hom.app X) = (twist v n).hom.app Y := by
  induction X using induction with
  | unit => exact ⟨𝟙_ _, exactPairingUnit, isTwist_twist.rightMate_app_unit (𝟙_ _)⟩
  | strand =>
    obtain ⟨d⟩ := nonempty_hasRightDual (OqSL.vectorComodule (v ^ (2 * n)) n)
    let _ := strandPairing d.exact
    refine ⟨⟨_, .dual d.exact⟩, inferInstance, ?_⟩
    rw [twist_eq_of_inv twist_inv_strand_aux, twist_eq_of_inv (twist_inv_dual_aux d.exact)]
    exact rightMate_smul_id _ _ _
  | dual D p =>
    let _ := strandPairing p
    let _ := BraidedCategory.exactPairing_swap (strand v n) ⟨D, .dual p⟩
    refine ⟨strand v n, inferInstance, ?_⟩
    rw [twist_eq_of_inv twist_inv_strand_aux, twist_eq_of_inv (twist_inv_dual_aux p)]
    exact rightMate_smul_id _ _ _
  | tensor X Y iX iY =>
    obtain ⟨D, p, hD⟩ := iX
    obtain ⟨E, r, hE⟩ := iY
    exact ⟨E ⊗ D, ExactPairing.tensor, isTwist_twist.rightMate_app_tensor _ D _ E hD hE⟩

/-- The twist is a ribbon structure. -/
theorem isRibbon_twist : TensorCat.IsRibbon (twist v n) := by
  refine ⟨isTwist_twist, fun X => ?_⟩
  obtain ⟨Y, p, h⟩ := exists_rightMate_twist X
  exact TensorCat.rightMate_twist_of_rightMate_twist X Y (Xᘁ : VectorCat v n) h

end Published3.SLnVector.VectorCat
