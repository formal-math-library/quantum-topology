/-
Formal paths in a semisimple group that act on the Lie algebra by polynomials.
-/
import Canon.Lemmas.AffineGroup.AdjointDeterminant.Reductive
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Eigenforms.Fibre
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.Reductive
import Canon.Lemmas.Lie.Cohomology.Whitehead
import Canon.Lemmas.StatementNotions.CartanTorus
import Canon.Lemmas.StatementNotions.Transporter.PolynomialMatrix
import Canon.Lemmas.Unicity.DimBound
import Mathlib.Algebra.Algebra.Subalgebra.Matrix

/-!
# Formal paths in a semisimple group

A formal path in a connected semisimple group is a homomorphism from the functions to power series.
If it acts on the Lie algebra by polynomials, all functions are polynomials along it.

On a simple representation the Lie algebra generates all endomorphisms.  So the products of the
matrix coefficients with those of the inverse are polynomials along the path; the matrix is a
multiple of an invertible matrix of polynomials, and the factor is constant since the determinant
is one.

## Main definitions

* `StatementNotions.adjointCoord`: the coordinates of the adjoint representation.

## Main results

* `StatementNotions.exists_algHom_polynomial`: the statement on formal paths.
-/

noncomputable section

open CategoryTheory FurtherTheory.GinzburgKazhdan HopfAlgebra LieAlgebra Module SatakeCategory
  TensorProduct WithConv
open scoped Polynomial PowerSeries

universe u

namespace StatementNotions

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The value of a matrix coefficient at a point. -/
theorem apply_coeffMap (M : FDComod k H) (η : M →ₗ[k] k) (v : M) (g : H →ₐ[k] k) :
    g (FDComod.coeffMap M η v) = η (pointAct M (toConv g) v) :=
  (FDComod.apply_act M η g.toLinearMap v).symm

variable [Algebra.FiniteType k H]

variable (k H) in
/-- The functions on the group whose values are those of a linear form on the Lie algebra along the
adjoint representation. -/
def adjointCoord (η : Dual k (PointDerivation k H)) : PointDerivation k H →ₗ[k] H :=
  FDComod.coeffMap (adjointComodule k H) η

theorem apply_adjointCoord (g : H →ₐ[k] k) (η : Dual k (PointDerivation k H))
    (ξ : PointDerivation k H) :
    g (adjointCoord k H η ξ) = η (lieAdjointRepresentation k H (toConv g) ξ) :=
  (apply_coeffMap (adjointComodule k H) η ξ g).trans
    (congrArg η (convAction_adjointComodule_point g ξ))

variable [CharZero k] [IsAlgClosed k] {n : ℕ} (e : Basis (Fin n) k (PointDerivation k H))

/-- The points of the group move the action of the Lie algebra by the adjoint representation. -/
theorem coeffMap_lieAction (M : FDComod k H) (η : M →ₗ[k] k) (ξ : PointDerivation k H) (v : M) :
    FDComod.coeffMap M η (M.lieAction ξ v) = ∑ i, adjointCoord k H (e.coord i) ξ *
      FDComod.coeffMap M (η ∘ₗ M.lieAction (e i)) v := by
  refine sub_eq_zero.1 (eq_zero_of_forall_point (k := k) fun g ↦ ?_)
  rw [map_sub, sub_eq_zero, apply_coeffMap, pointAct_lieAction,
    ← e.sum_repr (lieAdjointRepresentation k H (toConv g) ξ)]
  simp only [map_sum, map_mul, apply_adjointCoord, apply_coeffMap, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, Basis.coord_apply]

variable [ConnectedSpace (PrimeSpectrum H)]

/-- The products of the matrix coefficients of a simple representation with those of its inverse
lie in every algebra that contains the coefficients of the adjoint representation. -/
theorem coeff_mul_antipode_mem {P : Subalgebra k H}
    (hP : ∀ i j, adjointCoord k H (e.coord i) (e j) ∈ P)
    (Z : FDComod k H) [Simple Z] {d : ℕ} (b : Basis (Fin d) k Z) (i l m j : Fin d) :
    FDComod.coeff Z b i l * antipode k (FDComod.coeff Z b m j) ∈ P := by
  have hc := FDComod.isComatrix_coeff Z b
  let C : (Matrix (Fin d) (Fin d) H)ˣ :=
    { val := .of (FDComod.coeff Z b)
      inv := .of fun i j ↦ antipode k (FDComod.coeff Z b i j)
      val_inv := Matrix.ext fun i j ↦ (hc.sum_mul_antipode i j).trans (Matrix.one_apply ..).symm
      inv_val := Matrix.ext fun i j ↦ (hc.sum_antipode_mul i j).trans (Matrix.one_apply ..).symm }
  let M : End k Z →ₐ[k] Matrix (Fin d) (Fin d) H :=
    (Algebra.ofId k H).mapMatrix.comp (LinearMap.toMatrixAlgEquiv b).toAlgHom
  have hM (T : End k Z) (i j) : M T i j = algebraMap k H (b.repr (T (b j)) i) := by
    change algebraMap k H (LinearMap.toMatrixAlgEquiv b T i j) = _
    rw [LinearMap.toMatrixAlgEquiv_apply]
  have hCM (T : End k Z) (i j) :
      (C.1 * M T) i j = FDComod.coeffMap Z (b.coord i) (T (b j)) := by
    conv_rhs => rw [← b.sum_repr (T (b j)), map_sum]
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [hM, map_smul, Algebra.smul_def, mul_comm]
      rfl
  have hMC (T : End k Z) (i j) :
      (M T * C.1) i j = FDComod.coeffMap Z (b.coord i ∘ₗ T) (b j) := by
    rw [← b.sum_dual_apply_smul_coord (b.coord i ∘ₗ T), ← FDComod.coeffTensor_tmul,
      TensorProduct.sum_tmul, map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [hM, ← TensorProduct.smul_tmul', map_smul, Algebra.smul_def]
      rfl
  -- the endomorphisms whose conjugates have entries in the algebra
  let R : Subalgebra k (End k Z) :=
    P.matrix.comap ((MulSemiringAction.toAlgHom k _ (ConjAct.toConjAct C)).comp M)
  have hL (ξ) : Z.lieAction ξ ∈ R := by
    have h : C.1 * M (Z.lieAction ξ) = (∑ n, adjointCoord k H (e.coord n) ξ •
        M (Z.lieAction (e n))) * C.1 := Matrix.ext fun i j ↦ by
      rw [hCM, coeffMap_lieAction e, Finset.sum_mul, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun n _ ↦ by
        rw [Matrix.smul_mul, Matrix.smul_apply, hMC, smul_eq_mul]
    change C.1 * M (Z.lieAction ξ) * C⁻¹.1 ∈ P.matrix
    rw [h, mul_assoc, Units.mul_inv, mul_one]
    refine sum_mem fun n _ i j ↦ ?_
    rw [Matrix.smul_apply, hM]
    refine P.mul_mem ?_ (P.algebraMap_mem _)
    rw [← e.sum_repr ξ, map_sum]
    exact sum_mem fun l _ ↦ (map_smul (adjointCoord k H (e.coord n)) (e.repr ξ l) (e l)).symm ▸
      P.smul_mem (hP n l) _
  have : Nontrivial Z := nontrivial_of_finrank_pos (R := k)
    (Nat.pos_of_ne_zero (FDComod.finrank_ne_zero_of_simple Z))
  have : IsSimpleModule R Z :=
    { eq_bot_or_eq_top W := by
        refine (FDComod.eq_bot_or_eq_top_of_simple Z (W.restrictScalars k) fun φ w hw ↦
          FDComod.act_mem_of_forall_lieAction (fun ξ v hv ↦ W.smul_mem ⟨_, hL ξ⟩ hv) φ hw).imp ?_ ?_
        · simp
        · simp }
  obtain ⟨⟨T, hT⟩, hr⟩ := Unicity.exists_smul_eq_of_isSimpleModule k (R := R)
    ((LinearMap.toMatrixAlgEquiv b).symm (Matrix.single l m 1))
  obtain rfl : _ = T := LinearMap.ext hr
  have h : (C.1 * M ((LinearMap.toMatrixAlgEquiv b).symm (Matrix.single l m 1)) * C⁻¹.1) i j ∈ P :=
    hT i j
  have hs : M ((LinearMap.toMatrixAlgEquiv b).symm (Matrix.single l m 1)) =
      Matrix.single l m 1 := by
    change (Algebra.ofId k H).mapMatrix (LinearMap.toMatrixAlgEquiv b _) = _
    rw [AlgEquiv.apply_symm_apply, AlgHom.mapMatrix_apply, Matrix.map_single, map_one]
  rwa [hs, Matrix.mul_apply, Finset.sum_eq_single m (fun t _ ht ↦ by
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ ht, zero_mul]) (by simp),
    Matrix.mul_single_apply_same, mul_one] at h

variable [IsKilling k (PointDerivation k H)]

/-- The determinant of a representation of a connected semisimple group is one. -/
theorem det_coeff {d : ℕ} (M : FDComod k H) (b : Basis (Fin d) k M) :
    (Matrix.of (FDComod.coeff M b)).det = 1 := by
  refine det_eq_one_of_forall_trace_eq_zero (FDComod.isComatrix_coeff M b) fun ξ ↦ ?_
  rw [← trace_lieAction_eq_sum]
  let := LieRingModule.compLieHom M M.toRightComodule.lieAction
  have := LieModule.compLieHom M M.toRightComodule.lieAction
  exact LieModule.trace_toEnd_eq_zero_of_mem_lcs k (PointDerivation k H) M le_rfl
    ((IsKilling.derivedSeries_one_eq_top k (PointDerivation k H)).ge (LieSubmodule.mem_top ξ))

/-- **Formal paths.** A formal path in a connected semisimple group is polynomial if its action on
the Lie algebra is. -/
theorem exists_algHom_polynomial {B : Type*} [CommRing B] [IsDomain B] [Algebra k B]
    (U : H →ₐ[k] B⟦X⟧)
    (hU : ∀ i j, ∃ p : B[X], (p : B⟦X⟧) = U (adjointCoord k H (e.coord i) (e j))) :
    ∃ P : H →ₐ[k] B[X], ∀ f, (P f : B⟦X⟧) = U f := by
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap k B).injective
  let φ : B[X] →ₐ[k] B⟦X⟧ :=
    { Polynomial.coeToPowerSeries.ringHom with
      commutes' := fun r ↦ (Polynomial.coe_C (algebraMap k B r)).trans
        (PowerSeries.algebraMap_apply (A := B) (r := r)).symm }
  suffices h : ∀ f, U f ∈ φ.range from
    ⟨(AlgEquiv.ofInjective φ (Polynomial.coe_injective B)).symm.toAlgHom.comp
      (U.codRestrict φ.range h), fun f ↦ congrArg Subtype.val
        ((AlgEquiv.ofInjective φ (Polynomial.coe_injective B)).apply_symm_apply ⟨U f, h f⟩)⟩
  intro f
  obtain ⟨N, hN⟩ := FDComod.exists_mem_coeffSpan (k := k) f
  refine (iSup_le fun Z ↦ ?_ : _ ≤ (φ.range.comap U).toSubmodule)
    (FDComod.coeffSpan_le_iSup (fun Z : {Z : FDComod k H // Simple Z} ↦ Z.1)
      (fun Z hZ ↦ ⟨⟨Z, hZ⟩, ⟨Iso.refl _⟩⟩) N
      ((isReductive_of_isSemisimple (k := k) (H := H)).isActSemisimple N) hN)
  have := Z.2
  let b := finBasis k Z.1
  rw [FDComod.coeffSpan_eq_span_of_basis _ b _ (FDComod.coact_basis _ b), Submodule.span_le]
  rintro _ ⟨⟨i, l⟩, rfl⟩
  obtain ⟨P, hP⟩ := exists_polynomial_matrix (U := U.mapMatrix (.of (FDComod.coeff Z.1 b)))
    (W := U.mapMatrix (.of fun i j ↦ antipode k (FDComod.coeff Z.1 b i j))) (by
      rw [← map_mul, ← map_one U.mapMatrix]
      exact congrArg _ (Matrix.ext fun i j ↦
        ((FDComod.isComatrix_coeff Z.1 b).sum_mul_antipode i j).trans (Matrix.one_apply ..).symm))
    (by rw [← AlgHom.map_det, det_coeff, map_one]) fun i l m j ↦ by
      obtain ⟨p, hp⟩ := coeff_mul_antipode_mem e (P := φ.range.comap U) hU Z.1 b i l m j
      exact ⟨p, hp.trans (map_mul U _ _)⟩
  exact ⟨P i l, hP i l⟩

end StatementNotions
