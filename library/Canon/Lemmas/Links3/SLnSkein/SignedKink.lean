/-
The kink of the signed pivot on the comodules of quantum SL(n).
-/
import Canon.Lemmas.Links3.SLnSkein.SignedPivot
import Canon.Lemmas.VerlindeSL.RibbonTilting

/-!
# The kink of the signed pivot

The kink form of the signed pivot acts on every comodule of `O_q(SL_n)`. On the vector comodule
and on each of its duals it is the scalar `(-1)^(n-1) c q^n`, on the unit it is the identity, and
on a tensor product it is the double braiding after the kinks of the factors.

* `Published3.SLnVector.signedKink`: the kink.
* `Published3.SLnVector.signedKink_vectorComodule`, `Published3.SLnVector.signedKink_dual`,
  `Published3.SLnVector.signedKink_unit`, `Published3.SLnVector.signedKink_tensor`: its values.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory QuantumGroup FDComod VerlindeSL

namespace Published3.SLnVector

variable {q : ℂˣ} {n : ℕ} {c : ℂ} (hc : c ^ n * (q : ℂ) = 1)

/-- A multiple of the identity by a number other than zero is invertible. -/
theorem isIso_smul_id {a : ℂ} (ha : a ≠ 0) (X : FDComod ℂ (OqSL ℂ q n).1) : IsIso (a • 𝟙 X) :=
  ⟨a⁻¹ • 𝟙 X, by
    rw [Linear.smul_comp, Category.id_comp, smul_smul, mul_inv_cancel₀ ha, one_smul], by
    rw [Linear.smul_comp, Category.id_comp, smul_smul, inv_mul_cancel₀ ha, one_smul]⟩

/-- The kink of the signed pivot on a comodule. -/
noncomputable def signedKink (X : FDComod ℂ (OqSL ℂ q n).1) : X ⟶ X :=
  (OqSL.rForm hc).kinkHom (signedPivot q n) antipode_antipode_hitL_signedPivot X

/-- The kink is natural. -/
theorem signedKink_naturality {X Y : FDComod ℂ (OqSL ℂ q n).1} (f : X ⟶ Y) :
    f ≫ signedKink hc Y = signedKink hc X ≫ f :=
  (OqSL.rForm hc).kinkHom_naturality _ _ f

/-- The kink of the vector comodule is `(-1)^(n-1) c q^n`. -/
theorem signedKink_vectorComodule : signedKink hc (OqSL.vectorComodule q n) =
    ((-1) ^ (n - 1) * (c * (q : ℂ) ^ n)) • 𝟙 (OqSL.vectorComodule q n) :=
  FDComod.hom_ext <| act_eq_smul_id (OqSL.vectorComodule q n) (Pi.basisFun ℂ (Fin n)) _ _
    fun i j => by rw [coeff_vectorComodule, kinkForm_signedPivot_x]

/-- The kink of a dual of the vector comodule is `(-1)^(n-1) c q^n`. -/
theorem signedKink_dual {D : FDComod ℂ (OqSL ℂ q n).1}
    (p : ExactPairing (OqSL.vectorComodule q n) D) :
    signedKink hc D = ((-1) ^ (n - 1) * (c * (q : ℂ) ^ n)) • 𝟙 D := by
  let b : Module.Basis (Fin n) ℂ (OqSL.vectorComodule q n) := Pi.basisFun ℂ (Fin n)
  have hb := isComatrix_coeff (OqSL.vectorComodule q n) b
  let M := ofMatrix (fun i j => HopfAlgebra.antipode ℂ
    (coeff (OqSL.vectorComodule q n) b j i)) hb.transpose_antipode
  let p' : ExactPairing (ofMatrix (coeff (OqSL.vectorComodule q n) b) hb) M :=
    exactPairingOfMatrix _ _ hb hb.transpose_antipode hb.sum_mul_antipode hb.sum_antipode_mul
  let e : D ≅ M := rightDualIso p
    (exactPairingCongrLeft (isoOfMatrix (OqSL.vectorComodule q n) b))
  have hM : signedKink hc M = ((-1) ^ (n - 1) * (c * (q : ℂ) ^ n)) • 𝟙 M := by
    refine FDComod.hom_ext (act_eq_smul_id M (Pi.basisFun ℂ (Fin n)) _ _ fun i j => ?_)
    have hij : coeff M (Pi.basisFun ℂ (Fin n)) i j =
        HopfAlgebra.antipode ℂ (OqSL.x (q := q) j i) := by
      rw [coeff, Pi.basisFun_apply, ofMatrix_coact_single, map_sum, Finset.sum_eq_single i]
      · rw [← Pi.basisFun_apply, coordTensor_basis_tmul, if_pos rfl, coeff_vectorComodule]
      · intro u _ hu
        rw [← Pi.basisFun_apply, coordTensor_basis_tmul, if_neg (Ne.symm hu)]
      · exact fun h => absurd (Finset.mem_univ i) h
    rw [hij, kinkForm_signedPivot_antipode_x]
  calc signedKink hc D = (e.hom ≫ signedKink hc M) ≫ e.inv := by
        rw [signedKink_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = _ := by
        rw [hM, Linear.comp_smul, Category.comp_id, Linear.smul_comp, Iso.hom_inv_id]

/-- The kink form of the signed pivot is `1` at `1`. -/
theorem kinkForm_signedPivot_one : (OqSL.rForm hc).kinkForm (signedPivot q n) 1 = 1 := by
  simp only [RForm.kinkForm, LinearMap.comp_apply, Bialgebra.comul_one,
    Algebra.TensorProduct.one_def, TensorProduct.lift.tmul, LinearMap.compl₂_apply,
    LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
    AlgHom.toLinearMap_apply, map_one, RForm.form_apply_one, Bialgebra.counit_one, one_smul]

/-- The kink of the unit is the identity. -/
theorem signedKink_unit : signedKink hc (𝟙_ (FDComod ℂ (OqSL ℂ q n).1)) = 𝟙 _ := by
  refine FDComod.hom_ext ?_
  change act ((OqSL.rForm hc).kinkForm (signedPivot q n)) (𝟙_ (FDComod ℂ (OqSL ℂ q n).1)) = _
  rw [act_unit, kinkForm_signedPivot_one, one_smul]
  rfl

/-- The kink of a tensor product is the double braiding after the kinks of the factors. -/
theorem signedKink_tensor (X Y : FDComod ℂ (OqSL ℂ q n).1) :
    signedKink hc (X ⊗ Y) = (signedKink hc X ⊗ₘ signedKink hc Y) ≫
      ((OqSL.rForm hc).braidIso X Y).hom ≫ ((OqSL.rForm hc).braidIso Y X).hom :=
  FDComod.hom_ext ((OqSL.rForm hc).act_kinkForm_tensor _ antipode_antipode_hitL_signedPivot X Y)

end Published3.SLnVector
