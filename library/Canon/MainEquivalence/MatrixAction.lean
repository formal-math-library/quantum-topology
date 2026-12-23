import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineAction
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Two representations act on matrices from two sides

Two representations of an affine group `G = Spec H` by `n × n` matrices `v` and `w` give an action
of `G` on matrices, `x ↦ v x w⁻¹`.  The determinant is multiplied by a character, so `G` acts on the
invertible matrices, too.

## Main definitions

* `MainEquivalence.matrixCoaction hv hw`: the action on matrices.
* `MainEquivalence.awayCoaction R' c hχ hf`: the action where a function is invertible.
* `MainEquivalence.generalLinearCoaction hv hw`: the action on invertible matrices.

## Main results

* `MainEquivalence.matrixCoaction_det`: the determinant is multiplied by `det v / det w`.
-/

noncomputable section

universe u

open HopfAlgebra SatakeTheory.DerivedFoundations TensorProduct
open Algebra.TensorProduct (includeLeft includeRight map productMap)

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Extension

variable {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- An extension of a coaction along an epimorphism is a coaction. -/
def extendCoaction (c : AffineCoaction k H R) (j : R →ₐ[k] R')
    (hj : ∀ {B : Type u} [CommRing B] [Algebra k B] {f g : R' →ₐ[k] B},
      f.comp j = g.comp j → f = g) (L : R' →ₐ[k] H ⊗[k] R')
    (hL : L.comp j = (map (.id k H) j).comp c.coact) : AffineCoaction k H R' where
  coact := L
  counit_coact := by
    have h : (productMap ((Algebra.ofId k R').comp (Bialgebra.counitAlgHom k H)) (.id k R')).comp
        (map (.id k H) j) = j.comp
          (productMap ((Algebra.ofId k R).comp (Bialgebra.counitAlgHom k H)) (.id k R)) := by
      ext <;> simp
    refine hj ?_
    rw [AlgHom.comp_assoc, hL, ← AlgHom.comp_assoc, h, AlgHom.comp_assoc, c.counit_coact]
    rfl
  comul_coact := by
    have h₁ : (map (Bialgebra.comulAlgHom k H) (.id k R')).comp (map (.id k H) j) =
        (map (.id k (H ⊗[k] H)) j).comp (map (Bialgebra.comulAlgHom k H) (.id k R)) := by
      ext <;> simp
    have h₂ : (map (.id k (H ⊗[k] H)) j).comp
        (Algebra.TensorProduct.assoc k k k H H R).symm.toAlgHom =
          (Algebra.TensorProduct.assoc k k k H H R').symm.toAlgHom.comp
            (map (.id k H) (map (.id k H) j)) := by
      ext <;> simp [Algebra.TensorProduct.one_def]
    have h₃ : (map (.id k H) L).comp (map (.id k H) j) =
        (map (.id k H) (map (.id k H) j)).comp (map (.id k H) c.coact) := by
      rw [← Algebra.TensorProduct.map_comp, hL, ← Algebra.TensorProduct.map_comp]
    refine hj ?_
    rw [AlgHom.comp_assoc, hL, ← AlgHom.comp_assoc, h₁, AlgHom.comp_assoc, c.comul_coact,
      ← AlgHom.comp_assoc, h₂, AlgHom.comp_assoc, ← AlgHom.comp_assoc _ _ c.coact, ← h₃]
    simp only [AlgHom.comp_assoc, hL]

variable [Algebra R R'] [IsScalarTower k R R']

/-- A function that is multiplied by a unit is a unit where it is invertible. -/
theorem isUnit_map_coact (c : AffineCoaction k H R) {f : R} [IsLocalization.Away f R'] {χ : H}
    (hχ : IsUnit χ) (hf : c.coact f = χ ⊗ₜ f) (y : Submonoid.powers f) :
    IsUnit (((map (.id k H) (IsScalarTower.toAlgHom k R R')).comp c.coact) y) := by
  obtain ⟨_, n, rfl⟩ := y
  have h := (hχ.map (includeLeft : H →ₐ[k] H ⊗[k] R')).mul
    ((IsLocalization.Away.algebraMap_isUnit (S := R') f).map (includeRight : R' →ₐ[k] H ⊗[k] R'))
  simpa [hf] using h.pow n

/-- The extension of a coaction to functions with a denominator extends it. -/
theorem liftAlgHom_comp (c : AffineCoaction k H R) {f : R} [IsLocalization.Away f R'] {χ : H}
    (hχ : IsUnit χ) (hf : c.coact f = χ ⊗ₜ f) :
    (IsLocalization.liftAlgHom (isUnit_map_coact c hχ hf)).comp (IsScalarTower.toAlgHom k R R') =
      (map (.id k H) (IsScalarTower.toAlgHom k R R')).comp c.coact := by
  ext a
  rw [AlgHom.comp_apply, IsLocalization.liftAlgHom_apply, IsScalarTower.toAlgHom_apply,
    IsLocalization.lift_eq]
  rfl

variable (R') in
/-- An action that multiplies a function by a unit acts where that function is invertible. -/
def awayCoaction (c : AffineCoaction k H R) {f : R} [IsLocalization.Away f R'] {χ : H}
    (hχ : IsUnit χ) (hf : c.coact f = χ ⊗ₜ f) : AffineCoaction k H R' :=
  extendCoaction c (IsScalarTower.toAlgHom k R R')
    (fun h => IsLocalization.algHom_ext (A := R) (.powers f) h) _ (liftAlgHom_comp c hχ hf)

/-- Functions restrict equivariantly to the place where a function is invertible. -/
theorem awayCoaction_comp (c : AffineCoaction k H R) {f : R} [IsLocalization.Away f R'] {χ : H}
    (hχ : IsUnit χ) (hf : c.coact f = χ ⊗ₜ f) :
    (awayCoaction R' c hχ hf).coact.comp (IsScalarTower.toAlgHom k R R') =
      (map (.id k H) (IsScalarTower.toAlgHom k R R')).comp c.coact :=
  liftAlgHom_comp c hχ hf

end Extension

variable {n : ℕ} {v w : Fin n → Fin n → H}

/-- The coaction of `x ↦ v x w⁻¹` on functions on `n × n` matrices. -/
def matrixCoaction (hv : FDComod.IsComatrix (k := k) v) (hw : FDComod.IsComatrix (k := k) w) :
    AffineCoaction k H (MvPolynomial (Fin n × Fin n) k) where
  coact := MvPolynomial.aeval fun p =>
    ∑ q : Fin n × Fin n, (v p.1 q.1 * antipode k (w q.2 p.2)) ⊗ₜ[k] MvPolynomial.X q
  counit_coact := by
    refine MvPolynomial.algHom_ext fun p => ?_
    simp [hv.2, hw.2, HopfAlgebra.counit_antipode, apply_ite MvPolynomial.C, Fintype.sum_prod_type]
  comul_coact := by
    refine MvPolynomial.algHom_ext fun p => ?_
    have h (q : Fin n × Fin n) :
        Coalgebra.comul (R := k) (v p.1 q.1 * antipode k (w q.2 p.2)) =
          ∑ r : Fin n × Fin n, (v p.1 r.1 * antipode k (w r.2 p.2)) ⊗ₜ
            (v r.1 q.1 * antipode k (w q.2 r.2)) := by
      rw [Bialgebra.comul_mul, hv.1, Hopf.comul_antipode_eq_sum _ _ _ (hw.1 _ _),
        Finset.sum_mul_sum, Fintype.sum_prod_type]
      simp only [Algebra.TensorProduct.tmul_mul_tmul]
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, Algebra.TensorProduct.map_tmul,
      Bialgebra.comulAlgHom_apply, h, tmul_sum, sum_tmul]
    exact Finset.sum_comm

/-- The generic matrix `x` goes to `v x w⁻¹`. -/
theorem map_matrixCoaction (hv : FDComod.IsComatrix (k := k) v)
    (hw : FDComod.IsComatrix (k := k) w) :
    (Matrix.mvPolynomialX (Fin n) (Fin n) k).map (matrixCoaction hv hw).coact =
      (Matrix.of v).map (· ⊗ₜ 1) * (Matrix.mvPolynomialX (Fin n) (Fin n) k).map (1 ⊗ₜ ·) *
        (Matrix.of w).map (antipode k · ⊗ₜ 1) := by
  ext i j
  simp [matrixCoaction, Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right]

/-- The determinant is multiplied by the character `det v / det w`. -/
theorem matrixCoaction_det (hv : FDComod.IsComatrix (k := k) v)
    (hw : FDComod.IsComatrix (k := k) w) :
    (matrixCoaction hv hw).coact (Matrix.mvPolynomialX (Fin n) (Fin n) k).det =
      ((Matrix.of v).det * antipode k (Matrix.of w).det) ⊗ₜ
        (Matrix.mvPolynomialX (Fin n) (Fin n) k).det := by
  let i : H →ₐ[k] H ⊗[k] MvPolynomial (Fin n × Fin n) k := includeLeft
  let j : _ →ₐ[k] H ⊗[k] MvPolynomial (Fin n × Fin n) k := includeRight
  have h := congrArg Matrix.det (map_matrixCoaction hv hw)
  rw [Matrix.det_mul, Matrix.det_mul] at h
  refine ((matrixCoaction hv hw).coact.map_det _).trans (h.trans ?_)
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (i.map_det (.of v)).symm (j.map_det _).symm)
    ((i.comp (antipodeAlgHom k H)).map_det (.of w)).symm).trans ?_
  simp [i, j]

/-- The character `det v / det w` is invertible. -/
theorem isUnit_det_mul (hv : FDComod.IsComatrix (k := k) v) (hw : FDComod.IsComatrix (k := k) w) :
    IsUnit ((Matrix.of v).det * antipode k (Matrix.of w).det) := by
  have h {u : Fin n → Fin n → H} (hu : FDComod.IsComatrix (k := k) u) : IsUnit (Matrix.of u).det :=
    (Matrix.of u).isUnit_det_of_right_inverse (B := .of fun i j => antipode k (u i j)) (by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply, hu.sum_mul_antipode])
  exact (h hv).mul ((h hw).map (antipodeAlgHom k H))

/-- The coaction of `x ↦ v x w⁻¹` on functions on invertible `n × n` matrices. -/
def generalLinearCoaction (hv : FDComod.IsComatrix (k := k) v)
    (hw : FDComod.IsComatrix (k := k) w) :
    AffineCoaction k H (Localization.Away (Matrix.mvPolynomialX (Fin n) (Fin n) k).det) :=
  awayCoaction _ (matrixCoaction hv hw) (isUnit_det_mul hv hw) (matrixCoaction_det hv hw)

end MainEquivalence

end
