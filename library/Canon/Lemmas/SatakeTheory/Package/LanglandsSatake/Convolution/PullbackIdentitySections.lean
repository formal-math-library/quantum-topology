import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GeneratingSections
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothPullbackSystem

/-!
# The comparison for an identity on sections

The inverse image along an identity receives the map `m ↦ 1 ⊗ m`, as tensoring with the transfer
bimodule of an identity is left adjoint to the identity.  So the comparison of the system of
inverse images for an identity carries `1 ⊗ m` to `m`.

## Main results

* `LanglandsSatake.transferPullbackIdHom_apply`, `LanglandsSatake.transferPullbackIdIso_apply`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [CharZero k] {P : Over (Spec (CommRingCat.of k))} [Smooth P.hom]
  (Z : SheafOfModules.{u} (differentialOperatorSheaf P))

/-- The comparison for two identities takes `1 ⊗ m` to `1 ⊗ (1 ⊗ m)`. -/
theorem isPullbackComposition_transferPullbackCompareIso_id :
    IsPullbackComposition (Category.id_comp (𝟙 P)) Z
      ((transferPullbackCompareIso (𝟙 P) (𝟙 P) (Category.id_comp _)).hom.app Z) :=
  isPullbackComposition_compMap (k := k) (P := ⟨P, inferInstance⟩) (Q := ⟨P, inferInstance⟩)
    (W := ⟨P, inferInstance⟩) (𝟙 _) (𝟙 _) (Category.id_comp _) Z

/-- The unit of the adjunction of the transfer bimodule of an identity with the identity. -/
def transferIdUnit : Z ⟶ (transferBimodule (𝟙 P)).sheafTensorOnSheaves.obj Z :=
  ((transferBimodule (𝟙 P)).sheafTensorAdjunction.ofNatIsoRight
    ((isCyclicOn_transferBimodule_id P).sheafHomIso ≪≫ pushforwardSelfIso P)).unit.app Z

omit [CharZero k] [Smooth P.hom] in
/-- It carries `m` to `1 ⊗ m`. -/
theorem transferIdUnit_apply (V : P.left.Opens) (m : DSections Z V) :
    (transferIdUnit Z).val.app (op V) m = transferUnitOn (𝟙 P) Z le_rfl m :=
  rfl

/-- **The inverse of the comparison for an identity carries `m` to `1 ⊗ m`.** -/
theorem transferPullbackIdHom_apply (V : P.left.Opens) (m : DSections Z V) :
    (transferPullbackIdHom Z).val.app (op V) m = transferUnitOn (𝟙 P) Z le_rfl m := by
  have h : transferPullbackIdHom Z = transferIdUnit Z := by
    have := isEquivalence_transferPullback_id P
    refine (transferBimodule (𝟙 P)).sheafTensorOnSheaves.map_injective ?_
    rw [map_transferPullbackIdHom]
    refine ((isGeneratedBy_univ Z).transferPullback (𝟙 P)).hom_ext ?_
    rintro _ ⟨⟨U, n⟩, -, rfl⟩
    exact (isPullbackComposition_transferPullbackCompareIso_id Z _ U n le_rfl le_rfl).trans
      ((congrArg (fun z => transferUnitOn (𝟙 P) _ le_rfl z) (transferIdUnit_apply Z U n).symm).trans
        (sheafTensor_map_sheafTmul (transferBimodule (𝟙 P)) ⟨U, le_rfl⟩ (transferIdUnit Z).val
          (pullbackOperator (𝟙 P) _) n).symm)
  rw [h]
  exact transferIdUnit_apply Z V m

/-- **The comparison for an identity carries `1 ⊗ m` to `m`.** -/
theorem transferPullbackIdIso_apply (V : P.left.Opens) (m : DSections Z V) :
    ((transferPullbackIdIso P).hom.app Z).val.app (op V) (transferUnitOn (𝟙 P) Z le_rfl m) = m := by
  rw [← transferPullbackIdHom_apply]
  exact congr($(transferPullbackIdHom_idIso Z).val.app (op V) m)

end SatakePackage.LanglandsSatake

end
