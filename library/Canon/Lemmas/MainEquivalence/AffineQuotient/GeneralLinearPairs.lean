import Canon.Lemmas.AffineGroup.GeneralLinearQuotient
import Canon.Lemmas.MainEquivalence.Groups.GeneralLinearOrbit
import Canon.Lemmas.MainEquivalence.HighestParts.InverseMatrix
import Canon.MainEquivalence.MatrixAction
import Canon.MainEquivalence.TwoSidedMap

/-!
# Invertible matrices with the action from two sides

Two representations of a group act on invertible matrices from two sides, naturally in the group.
For the group `GL_n` and the two projections of `GL_n × GL_n` to it, the invertible matrices are
`GL_n` itself.

## Main results

* `MainEquivalence.generalLinearCoaction_coact_eq`: naturality.
* `MainEquivalence.IsGeneralLinear.exists_isTwoSidedMap`: the action of `GL_n × GL_n`.
-/

universe u

open CategoryTheory DerivedGeometry FDComod HopfAlgebra SatakeTheory.DerivedFoundations
open HopfAlgebra.GeneralLinearQuotient
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- **The action on invertible matrices is natural** in the group. -/
theorem generalLinearCoaction_coact_eq {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {n : ℕ}
    {v w : Fin n → Fin n → H} {v' w' : Fin n → Fin n → H'} (hv : IsComatrix (k := k) v)
    (hw : IsComatrix (k := k) w) (hv' : IsComatrix (k := k) v') (hw' : IsComatrix (k := k) w')
    (ψ : H →ₐc[k] H') (h : ∀ i j, ψ (v i j) = v' i j) (h' : ∀ i j, ψ (w i j) = w' i j) :
    (generalLinearCoaction hv' hw').coact =
      (Algebra.TensorProduct.map (ψ : H →ₐ[k] H') (.id k _)).comp
        (generalLinearCoaction hv hw).coact := by
  have hS (i j) : ψ (antipode k (w i j)) = antipode k (w' i j) := by
    have e : Units.map ((ψ : H →ₐ[k] H').toRingHom.mapMatrix).toMonoidHom (comatrixUnit hw) =
      comatrixUnit hw' := Units.ext (Matrix.ext h')
    exact congrArg (fun U => (U⁻¹).val i j) e
  refine IsLocalization.algHom_ext (A := MvPolynomial (Fin n × Fin n) k)
    (.powers (Matrix.mvPolynomialX (Fin n) (Fin n) k).det) ?_
  refine (awayCoaction_comp _ _ _).trans (Eq.trans ?_ ((congrArg (AlgHom.comp _)
    (awayCoaction_comp _ _ _)).symm.trans (AlgHom.comp_assoc ..).symm))
  refine MvPolynomial.algHom_ext fun p => ?_
  simp [matrixCoaction, h, hS]

/-- **Invertible matrices are `GL_n`** with its action on itself from two sides. -/
theorem IsGeneralLinear.exists_isTwoSidedMap {C : Type u} [CommRing C] [HopfAlgebra k C] {n : ℕ}
    {u : Fin n → Fin n → C} (hu : IsGeneralLinear (k := k) u) :
    ∃ α : C →ₐ[k] Localization.Away (Matrix.mvPolynomialX (Fin n) (Fin n) k).det,
      Function.Bijective α ∧ IsTwoSidedMap (generalLinearCoaction
        (hu.isComatrix.map (i := includeLeftBialgHom k C C))
        (hu.isComatrix.map (i := includeRightBialgHom k C C))) α := by
  let X := Matrix.mvPolynomialX (Fin n) (Fin n) k
  let L := Localization.Away X.det
  let j : MvPolynomial (Fin n × Fin n) k →ₐ[k] L := IsScalarTower.toAlgHom k _ L
  have hU : IsUnit (X.map j) := (Matrix.isUnit_iff_isUnit_det _).2
    (j.map_det X ▸ IsLocalization.Away.algebraMap_isUnit (S := L) X.det)
  obtain ⟨α, hα', -⟩ := hu.existsUnique_map hU
  have hα (i l) : α (u i l) = j (MvPolynomial.X (i, l)) := congrFun (congrFun hα' i) l
  let f : MvPolynomial (Fin n × Fin n) k →ₐ[k] C := MvPolynomial.aeval fun p => u p.1 p.2
  have hf : IsUnit (f X.det) := by
    have e : f.mapMatrix X = comatrixUnit hu.isComatrix :=
      Matrix.ext fun _ _ => MvPolynomial.aeval_X ..
    rw [f.map_det, e]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (comatrixUnit hu.isComatrix).isUnit
  let β : L →ₐ[k] C := IsLocalization.liftAlgHom (M := .powers X.det) (f := f) (by
    rintro ⟨_, m, rfl⟩
    exact (map_pow f X.det m) ▸ hf.pow m)
  have hβ (p) : β (j (MvPolynomial.X p)) = u p.1 p.2 :=
    (IsLocalization.lift_eq _ _).trans (MvPolynomial.aeval_X ..)
  have h₁ : β.comp α = .id k _ := hu.algHom_ext fun i l => (congrArg β (hα i l)).trans (hβ _)
  have h₂ : α.comp β = .id k _ := IsLocalization.algHom_ext (A := MvPolynomial (Fin n × Fin n) k)
    (.powers X.det) (MvPolynomial.algHom_ext fun p => (congrArg α (hβ p)).trans (hα _ _))
  refine ⟨α, Function.bijective_iff_has_inverse.2 ⟨β, DFunLike.congr_fun h₁, DFunLike.congr_fun h₂⟩,
    fun T g x => Units.ext (WithConv.ofConv_injective (hu.algHom_ext fun i l => ?_))⟩
  have hv := hu.isComatrix.map (i := includeLeftBialgHom k C C)
  have hw := hu.isComatrix.map (i := includeRightBialgHom k C C)
  have hr (a : C) : (pointsPrecomp (includeRightBialgHom k C C) T g)⁻¹.val.ofConv a =
      algHom g (antipode k (includeRightBialgHom k C C a)) := by
    have h : g = pointsMap k (C ⊗[k] C) (algHom g) (universalPoint k (C ⊗[k] C)) :=
      Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))
    rw [← map_inv]
    conv_lhs => rw [h, ← map_inv]
    rfl
  have hm (p q : WithConv (C →ₐ[k] T)) (i l) : (p * q).ofConv (u i l) =
      ∑ m, p.ofConv (u i m) * q.ofConv (u m l) :=
    (congrFun (congrFun (map_comatrix_convMul hu.isComatrix p q) i) l).trans (Matrix.mul_apply ..)
  refine Eq.trans ?_ ((hm _ _ _ _).trans (Finset.sum_congr rfl fun q _ =>
    congrArg₂ (· * ·) (hm _ _ _ _) (hr _))).symm
  change Algebra.TensorProduct.productMap (algHom g) x
    ((generalLinearCoaction hv hw).coact (α (u i l))) = ∑ q, (∑ p,
      algHom g (includeLeftBialgHom k C C (u i p)) * x (α (u p q))) *
        algHom g (antipode k (includeRightBialgHom k C C (u q l)))
  have e := DFunLike.congr_fun (awayCoaction_comp (R' := L) (matrixCoaction hv hw)
    (isUnit_det_mul hv hw) (matrixCoaction_det hv hw)) (MvPolynomial.X (i, l))
  rw [hα]
  refine (congrArg _ e).trans ?_
  simp only [matrixCoaction, hα, Fintype.sum_prod_type_right, Finset.sum_mul, AlgHom.comp_apply,
    MvPolynomial.aeval_X, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.productMap_apply_tmul, map_mul]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => mul_right_comm _ _ _

end MainEquivalence

end
