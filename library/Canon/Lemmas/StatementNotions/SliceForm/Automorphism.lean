/-
The automorphism of a Lie algebra given by a polynomial family of points of the group.
-/
import Canon.Lemmas.StatementNotions.SliceForm.AdjointFamily
import Canon.Lemmas.StatementNotions.SliceForm.Scalars

/-!
# The adjoint action of a polynomial family of points

Let `g v` be a family of points of an affine group that depends polynomially on a vector `v`.  Its
adjoint action on polynomial maps to the Lie algebra extends to an automorphism of the Lie algebra
over any algebra over the ring of polynomial functions.

## Main definitions

* `StatementNotions.IsAdjointMap φ g M`: the linear map `M` extends the adjoint action.

## Main results

* `StatementNotions.exists_lieEquiv_of_isPolynomialFamily`: the automorphism.
-/

noncomputable section

open HopfAlgebra Module TensorProduct WithConv

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The linear extension of a map that is compatible with the bracket. -/
theorem liftBaseChange_lie {k K L : Type*} [CommRing k] [CommRing K] [Algebra k K] [LieRing L]
    [LieAlgebra k L] {μ : L →ₗ[k] K ⊗[k] L} (hμ : ∀ x y, μ ⁅x, y⁆ = ⁅μ x, μ y⁆)
    (z z' : K ⊗[k] L) :
    μ.liftBaseChange K ⁅z, z'⁆ = ⁅μ.liftBaseChange K z, μ.liftBaseChange K z'⁆ := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w h h' => rw [add_lie, map_add, map_add, h, h', add_lie]
  | tmul c x =>
    induction z' using TensorProduct.induction_on with
    | zero => simp
    | add z w h h' => rw [lie_add, map_add, map_add, h, h', lie_add]
    | tmul d y => simp [LieAlgebra.ExtendScalars.bracket_tmul, hμ, mul_smul, smul_comm d c]

variable {k V H : Type*} [Field k] [AddCommGroup V] [Module k V] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- The adjoint action of a polynomial family of points is polynomial. -/
theorem exists_adjointMap {g : V → WithConv (H →ₐ[k] k)} (hg : IsPolynomialFamily g) :
    ∃ μ : PointDerivation k H →ₗ[k] FunctionRing k V ⊗[k] PointDerivation k H,
      ∀ x v, valueAt v (μ x) = lieAdjointRepresentation k H (g v) x := by
  choose μ hμ using fun x : PointDerivation k H ↦
    exists_valueAt_eq (isPolynomialMap_adjoint hg (isPolynomialMap_const x))
  exact ⟨{
    toFun := μ
    map_add' := fun x y ↦ ext_valueAt fun v ↦ by simp only [map_add, hμ]
    map_smul' := fun c x ↦ ext_valueAt fun v ↦ by simp only [map_smul, hμ, RingHom.id_apply] }, hμ⟩

variable {K : Type*} [CommRing K] [Algebra k K] (φ : FunctionRing k V →ₐ[k] K)

/-- The linear map `M` extends the adjoint action of the family `g` of points. -/
def IsAdjointMap (g : V → WithConv (H →ₐ[k] k))
    (M : K ⊗[k] PointDerivation k H →ₗ[K] K ⊗[k] PointDerivation k H) : Prop :=
  ∀ m m' : FunctionRing k V ⊗[k] PointDerivation k H,
    (∀ v, valueAt v m' = lieAdjointRepresentation k H (g v) (valueAt v m)) →
      M (φ.toLinearMap.rTensor _ m) = φ.toLinearMap.rTensor _ m'

/-- The adjoint action of a polynomial family of points extends to a homomorphism. -/
theorem exists_isAdjointMap {g : V → WithConv (H →ₐ[k] k)} (hg : IsPolynomialFamily g) :
    ∃ M, IsAdjointMap φ g M ∧ ∀ z z', M ⁅z, z'⁆ = ⁅M z, M z'⁆ := by
  obtain ⟨μ, hμ⟩ := exists_adjointMap hg
  refine ⟨(φ.toLinearMap.rTensor _ ∘ₗ μ).liftBaseChange K, fun m m' h ↦ ?_,
    liftBaseChange_lie fun x y ↦ ?_⟩
  · have hμ' : ∀ m v, valueAt v (μ.liftBaseChange (FunctionRing k V) m) =
        lieAdjointRepresentation k H (g v) (valueAt v m) := fun m v ↦ by
      induction m using TensorProduct.induction_on with
      | zero => simp
      | add z w h h' => simp only [map_add, h, h']
      | tmul p x => simp [hμ]
    obtain rfl : μ.liftBaseChange (FunctionRing k V) m = m' := ext_valueAt fun v ↦ by rw [hμ', h]
    clear h
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add z w h h' => simp only [map_add, h, h']
    | tmul p x => simp [rTensor_smul]
  · have hμ' : μ ⁅x, y⁆ = ⁅μ x, μ y⁆ := ext_valueAt fun v ↦ by
      rw [valueAt_lie, hμ, hμ, hμ]
      exact PointDerivation.adjoint_bracket _ x y
    exact (congrArg _ hμ').trans (rTensor_lie φ _ _)

/-- The extensions for two inverse families are inverse to each other. -/
theorem IsAdjointMap.apply_apply {g g' : V → WithConv (H →ₐ[k] k)} (hg' : IsPolynomialFamily g')
    (hgg' : ∀ v, g v * g' v = 1) {M M'} (hM : IsAdjointMap φ g M) (hM' : IsAdjointMap φ g' M') (z) :
    M (M' z) = z := by
  obtain ⟨μ, hμ⟩ := exists_adjointMap hg'
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w h h' => rw [map_add, map_add, h, h']
  | tmul c x =>
    have h1 := hM' (1 ⊗ₜ x) (μ x) fun v ↦ by simp [hμ]
    have h2 := hM (μ x) (1 ⊗ₜ x) fun v ↦ by
      rw [hμ, ← Module.End.mul_apply, ← map_mul, hgg']
      simp
    rw [← h1] at h2
    have h3 : c ⊗ₜ[k] x = c • φ.toLinearMap.rTensor _ (1 ⊗ₜ x) := by
      simp [TensorProduct.smul_tmul']
    rw [h3, map_smul, map_smul, h2]

/-- **The adjoint action of a polynomial family of points** of a group is an automorphism of the Lie
algebra over every algebra over the ring of polynomial functions. -/
theorem exists_lieEquiv_of_isPolynomialFamily {g : V → WithConv (H →ₐ[k] k)}
    (hg : IsPolynomialFamily g) :
    ∃ M : K ⊗[k] PointDerivation k H ≃ₗ⁅K⁆ K ⊗[k] PointDerivation k H,
      ∀ m m' : FunctionRing k V ⊗[k] PointDerivation k H,
        (∀ v, valueAt v m' = lieAdjointRepresentation k H (g v) (valueAt v m)) →
          M (φ.toLinearMap.rTensor _ m) = φ.toLinearMap.rTensor _ m' := by
  obtain ⟨M, hM, hlie⟩ := exists_isAdjointMap φ hg
  obtain ⟨M', hM', -⟩ := exists_isAdjointMap φ hg.inv
  exact ⟨{
    toLinearMap := M
    map_lie' := hlie _ _
    invFun := M'
    left_inv := hM'.apply_apply φ hg (fun v ↦ inv_mul_cancel _) hM
    right_inv := hM.apply_apply φ hg.inv (fun v ↦ mul_inv_cancel _) hM' }, hM⟩

end StatementNotions
