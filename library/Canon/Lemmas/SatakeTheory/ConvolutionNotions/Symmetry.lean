import Canon.Lemmas.LanglandsSatake.ExternalProduct.Associator

/-!
# The external product is symmetric

Exchanging the factors of `X × Y` carries `N ⊠ M` to `M ⊠ N`, by `n ⊠ m ↦ m ⊠ n`.

## Main results

* `SatakeTheory.exists_externalProductSwap`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsSatake

namespace SatakeTheory

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {A B W Z : Over (Spec (CommRingCat.of k))}
  [Smooth A.hom] [Smooth B.hom] [Smooth W.hom] [Smooth Z.hom]
  (M : SheafOfModules.{u} (differentialOperatorSheaf A))
  (N : SheafOfModules.{u} (differentialOperatorSheaf B))

set_option maxHeartbeats 400000 in
/-- The inverse image of a tensor product of two inverse images, with the factors exchanged. -/
theorem exists_tensorSwapPullbackIso (pA : Z ⟶ A) (pB : Z ⟶ B) (F : W ⟶ Z) {qA : W ⟶ A} {qB : W ⟶ B}
    (hA : F ≫ pA = qA) (hB : F ≫ pB = qB) :
    ∃ θ : (modulePullback F).obj
          (tensorOverFunctions (transferPullback pB N) (transferPullback pA M)) ≅
        tensorOverFunctions (transferPullback qA M) (transferPullback qB N),
      ∀ (U : A.left.Opens) (V : B.left.Opens) (m : DSections M U) (n : DSections N V),
        Carries F θ.hom ((pairingOfMaps (transferUnit pB N) (transferUnit pA M)).app V U n m)
          ((pairingOfMaps (transferUnit qA M) (transferUnit qB N)).app U V m n) := by
  obtain ⟨ρM, hM⟩ := exists_compareIso hA M
  obtain ⟨ρN, hN⟩ := exists_compareIso hB N
  obtain ⟨e, he⟩ := exists_tensorCarriesIso F ρN ρM
  refine ⟨e ≪≫ tensorSwapIso _ _, fun U V m n => ?_⟩
  have h := (he _ _ _ _ _ _ _ ((hN V n).restrict (inf_le_left : pB.left ⁻¹ᵁ V ⊓ pA.left ⁻¹ᵁ U ≤ _))
    ((hM U m).restrict inf_le_right)).postcomp (tensorSwapIso _ _).hom
  rw [tensorSwapIso_sectionTensor] at h
  refine ⟨h.choose.trans (inf_comm _ _).le, (h.app le_rfl h.choose).trans ?_⟩
  rw [pairingOfMaps_transferUnit_app, sectionTensor_restrict₂, ← sectionTensor_restrict,
    restrictDSection_restrictDSection, restrictDSection_restrictDSection]

/-- The exchange, at targets of pairings equal to the tensor products. -/
theorem exists_swap_of_heq (pA : Z ⟶ A) (pB : Z ⟶ B) (F : W ⟶ Z) {qA : W ⟶ A} {qB : W ⟶ B}
    (hA : F ≫ pA = qA) (hB : F ≫ pB = qB) {E : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {E' : SheafOfModules.{u} (differentialOperatorSheaf W)} {φ : DModulePairing pB pA N M E}
    {φ' : DModulePairing qA qB M N E'}
    (hE : E = tensorOverFunctions (transferPullback pB N) (transferPullback pA M))
    (hE' : E' = tensorOverFunctions (transferPullback qA M) (transferPullback qB N))
    (hφ : φ ≍ pairingOfMaps (transferUnit pB N) (transferUnit pA M))
    (hφ' : φ' ≍ pairingOfMaps (transferUnit qA M) (transferUnit qB N)) :
    ∃ θ : (modulePullback F).obj E ≅ E', ∀ (U : A.left.Opens) (V : B.left.Opens)
      (m : DSections M U) (n : DSections N V),
        Carries F θ.hom (φ.app V U n m) (φ'.app U V m n) := by
  subst hE hE'
  cases hφ; cases hφ'
  exact exists_tensorSwapPullbackIso M N pA pB F hA hB

/-- **The external product is symmetric**: the inverse image of `N ⊠ M` along the exchange of the
factors is `M ⊠ N`, by `n ⊠ m ↦ m ⊠ n`. -/
theorem exists_externalProductSwap [Smooth (A ⨯ B).hom] [Smooth (B ⨯ A).hom] :
    ∃ θ : (modulePullback (prod.braiding A B).hom).obj (((externalProduct B A).obj N).obj M) ≅
        ((externalProduct A B).obj M).obj N,
      ∀ (U : A.left.Opens) (V : B.left.Opens) (m : DSections M U) (n : DSections N V),
        Carries (prod.braiding A B).hom θ.hom ((externalPairing B A N M).app V U n m)
          ((externalPairing A B M N).app U V m n) :=
  exists_swap_of_heq M N prod.snd prod.fst _ (prod.lift_snd _ _) (prod.lift_fst _ _)
    (externalProduct_obj_obj_eq N M) (externalProduct_obj_obj_eq M N) (externalPairing_heq N M)
    (externalPairing_heq M N)

end SatakeTheory

end
