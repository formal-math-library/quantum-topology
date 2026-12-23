import Canon.Lemmas.LanglandsSatake.Convolution.PullbackIdentitySections
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Associator

/-!
# The external product along the diagonal

The inverse image of `M ⊠ N` along the diagonal is the tensor product `M ⊗ N` over the functions, by
`m ⊠ n ↦ m ⊗ n`.

## Main results

* `SatakeTheory.exists_diagonalPullbackIso`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsSatake

namespace SatakeTheory

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Z.hom] (M N : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- An inverse image along a map and then along a section of it is the module. -/
theorem exists_sectionPullbackIso {p : Z ⟶ X} {F : X ⟶ Z} (h : F ≫ p = 𝟙 X) :
    ∃ ρ : (modulePullback F).obj (transferPullback p M) ≅ M, ∀ (U : X.left.Opens)
      (m : DSections M U), Carries F ρ.hom (transferUnitOn p M le_rfl m) m := by
  obtain ⟨ρ, hρ⟩ := exists_compareIso h M
  refine ⟨ρ ≪≫ (transferPullbackIdIso X).app M, fun U m => ?_⟩
  have h₁ := (hρ U m).postcomp ((transferPullbackIdIso X).hom.app M)
  exact (congrArg (Carries F _ (transferUnitOn p M le_rfl m))
    (transferPullbackIdIso_apply M U m)).mp h₁

/-- The inverse image of a tensor product of two inverse images along a common section. -/
theorem exists_sectionPullbackTensorIso {p q : Z ⟶ X} {F : X ⟶ Z} (hp : F ≫ p = 𝟙 X)
    (hq : F ≫ q = 𝟙 X) :
    ∃ θ : (modulePullback F).obj
          (tensorOverFunctions (transferPullback p M) (transferPullback q N)) ≅
        tensorOverFunctions M N,
      ∀ (U V : X.left.Opens) (m : DSections M U) (n : DSections N V),
        Carries F θ.hom ((pairingOfMaps (transferUnit p M) (transferUnit q N)).app U V m n)
          (sectionTensor M N (U ⊓ V) (restrictDSection M inf_le_left m)
            (restrictDSection N inf_le_right n)) := by
  obtain ⟨ρ, hρ⟩ := exists_sectionPullbackIso M hp
  obtain ⟨σ, hσ⟩ := exists_sectionPullbackIso N hq
  obtain ⟨e, he⟩ := exists_tensorCarriesIso F ρ σ
  exact ⟨e, fun U V m n => he _ _ _ _ _ _ _
    ((hρ U m).restrict (inf_le_left : p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V ≤ _))
    ((hσ V n).restrict inf_le_right)⟩

/-- The same for a pairing equal to that of the two units. -/
theorem exists_sectionPullback_of_heq {p q : Z ⟶ X} {F : X ⟶ Z} (hp : F ≫ p = 𝟙 X)
    (hq : F ≫ q = 𝟙 X) {E : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {φ : DModulePairing p q M N E}
    (hE : E = tensorOverFunctions (transferPullback p M) (transferPullback q N))
    (hφ : φ ≍ pairingOfMaps (transferUnit p M) (transferUnit q N)) :
    ∃ θ : (modulePullback F).obj E ≅ tensorOverFunctions M N,
      ∀ (U V : X.left.Opens) (m : DSections M U) (n : DSections N V),
        Carries F θ.hom (φ.app U V m n) (sectionTensor M N (U ⊓ V)
          (restrictDSection M inf_le_left m) (restrictDSection N inf_le_right n)) := by
  subst hE
  cases hφ
  exact exists_sectionPullbackTensorIso M N hp hq

/-- **The inverse image of `M ⊠ N` along the diagonal is `M ⊗ N`**, by `m ⊠ n ↦ m ⊗ n`. -/
theorem exists_diagonalPullbackIso [Smooth (X ⨯ X).hom] :
    ∃ θ : (modulePullback (diag X)).obj (((externalProduct X X).obj M).obj N) ≅
        tensorOverFunctions M N,
      ∀ (U V : X.left.Opens) (m : DSections M U) (n : DSections N V),
        Carries (diag X) θ.hom ((externalPairing X X M N).app U V m n)
          (sectionTensor M N (U ⊓ V) (restrictDSection M inf_le_left m)
            (restrictDSection N inf_le_right n)) :=
  exists_sectionPullback_of_heq M N (prod.lift_fst _ _) (prod.lift_snd _ _)
    (externalProduct_obj_obj_eq M N) (externalPairing_heq M N)

end SatakeTheory

end
