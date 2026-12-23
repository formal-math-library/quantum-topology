import Canon.Lemmas.MainEquivalence.Isogeny.ConstantComplement
import Canon.Lemmas.MainEquivalence.Isogeny.ConstantFactors
import Canon.Lemmas.MainEquivalence.Isogeny.ProductSections

/-!
# Relative determinants along the factors of a product

The Lie algebra of a product of groups projects to that of a factor.  So the relative determinants
of chains of modifications for a factor are those of the induced chains for the product.

## Main definitions

* `MainEquivalence.leftRetraction`, `MainEquivalence.rightRetraction`: the projections of the Lie
  algebras.
* `MainEquivalence.leftTransfer`, `MainEquivalence.rightTransfer`: the isomorphisms of relative
  determinants.

## Main results

* `MainEquivalence.sectionsAlong_eq_retractSections`: the projection of adjoint sections is the map
  along a map of torsors.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral FactorisationOperation FDComod
open scoped TensorProduct

namespace MainEquivalence

section

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {ψ : H₁ →ₐc[k] H₂} {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {D : PuncturedDiscData X}
  {P' : SchemeTorsor (hopfGroup k H₁) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {P : SchemeTorsor (hopfGroup k H₂) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}

/-- The retraction of adjoint sections is the map along a map of torsors back to the first one. -/
theorem sectionsAlong_eq_retractSections (p : LieRetraction φ) (hp : p.map = lieMap ψ)
    (w : TorsorMapAlong φ P' P) (w' : TorsorMapAlong ψ P P') (h : w.hom ≫ w'.hom = 𝟙 _)
    (s : DiscSections D P) : sectionsAlong w' s = retractSections p w s := by
  have e : (totalAlong w).comp (totalAlong w') = AlgHom.id k _ := AlgHom.ext fun a =>
    (totalPullback_totalPullback_top _ _ _ _ _ _ _ (Category.id_comp _) _ w'.left_proj _
      (Category.id_comp _) _ w.left_proj (Category.id_comp _)
        ((Category.id_comp _).trans (Category.comp_id _).symm) (congrArg CommaMorphism.left h)
          a).trans (totalPullback_id_top _ _ (Category.id_comp _) _ rfl a)
  have h₁ := congrArg ((totalAlong w).toLinearMap.rTensor _) (valAlong_sectionsAlong w' s)
  refine DiscSections.ext ?_
  rw [val_retractSections, hp]
  refine Eq.trans ?_ (h₁.trans ?_)
  · change _ = (totalAlong w).toLinearMap.rTensor _
      ((totalAlong w').toLinearMap.rTensor _ (sectionsAlong w' s).val)
    rw [← LinearMap.rTensor_comp_apply, ← AlgHom.comp_toLinearMap, e]
    exact (LinearMap.rTensor_id_apply _ _ _).symm
  · change _ = (lieMap ψ).lTensor _ ((totalAlong w).toLinearMap.rTensor _ s.val)
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]

end

variable (k H₁ H₂ : Type u) [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  [Algebra.FiniteType k (H₁ ⊗[k] H₂)]

/-- The projection of the Lie algebra of a product to that of the first factor. -/
def leftRetraction : LieRetraction (leftFactor k H₁ H₂) where
  map := lieMap (includeLeftBialgHom k H₁ H₂)
  map_lieMap := map_includeLeft_map_leftFactor
  coact_ker v hv := by
    have h := eq_lieLeft_add_lieRight v
    rw [show PointDerivation.map (includeLeftBialgHom k H₁ H₂) v = 0 from hv, map_zero,
      zero_add] at h
    rw [h]
    exact lTensor_adjointCoact_map (rightFactor k H₁ H₂) (leftFactor k H₁ H₂)
      (commute_factors _ _) _

/-- The projection of the Lie algebra of a product to that of the second factor. -/
def rightRetraction : LieRetraction (rightFactor k H₁ H₂) where
  map := lieMap (includeRightBialgHom k H₁ H₂)
  map_lieMap := map_includeRight_map_rightFactor
  coact_ker v hv := by
    have h := eq_lieLeft_add_lieRight v
    rw [show PointDerivation.map (includeRightBialgHom k H₁ H₂) v = 0 from hv, map_zero,
      add_zero] at h
    rw [h]
    exact lTensor_adjointCoact_map (leftFactor k H₁ H₂) (rightFactor k H₁ H₂)
      (commute_factors _ _).symm _

variable {k H₁ H₂} [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)] [ConnectedSpace (PrimeSpectrum (H₁ ⊗[k] H₂))]

/-- **Relative determinants along the first factor of a product.** -/
def leftTransfer (hH₁ : IsReductive k H₁) (hH : IsReductive k (H₁ ⊗[k] H₂)) :
    DetTransfer.{u, w} (leftFactor k H₁ H₂) :=
  (leftRetraction k H₁ H₂).detTransfer hH₁ hH

/-- **Relative determinants along the second factor of a product.** -/
def rightTransfer (hH₂ : IsReductive k H₂) (hH : IsReductive k (H₁ ⊗[k] H₂)) :
    DetTransfer.{u, w} (rightFactor k H₁ H₂) :=
  (rightRetraction k H₁ H₂).detTransfer hH₂ hH

end MainEquivalence

end
