import Canon.Lemmas.DrinfeldCenter.FactorizationPivotal
import Canon.Lemmas.TensorCat.CenterOfBraided
import Canon.Lemmas.TensorCat.DomainWallModels
import Canon.Lemmas.TensorCat.SymmetricModular
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.Lemmas.TensorCat.UnitLocalModules
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.DrinfeldCenter.InducedPivotal
import Canon.TensorCat.ProdTwist
import Canon.TensorCat.SphericalFusion
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The trivial domain wall

The centre of complex vector spaces is their product with themselves, with the trivial twist.
-/

namespace TensorCat.DomainWallTrivial

open CategoryTheory MonoidalCategory DrinfeldCenter
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

/-- The complex vector spaces. -/
abbrev V : Type 1 := FGModuleCat.{0} ℂ

/-- Their duals. -/
@[instance_reducible]
noncomputable def rigid : RigidCategory V := BraidedCategory.rigidCategoryOfRightRigidCategory

attribute [local instance] rigid

theorem isTwist : IsTwist (Iso.refl (𝟭 V)) :=
  (isRibbon_refl_of_symmetric (C := V)).1

/-- The pivotal structure of the trivial twist. -/
@[instance_reducible]
noncomputable def pivotal : PivotalCategoryB V :=
  twistPivotal (Iso.refl _) isTwist

attribute [local instance] pivotal

instance : IsSpherical V :=
  isSpherical_twistPivotal (isRibbon_refl_of_symmetric (C := V))

theorem isSphericalFusion : IsSphericalFusion ℂ V :=
  { toIsFusion := fgModuleCat_isFusion
    toIsSpherical := inferInstance }

theorem pivotalTwist_eq : pivotalTwist V pivotalIso pivotalIso_naturality = Iso.refl (𝟭 V) := by
  refine Iso.ext (NatTrans.ext (funext fun X => ?_))
  change ((Iso.refl (𝟭 V)).app X ≪≫ drinfeldIso X).hom ≫ inv (drinfeldMorphism X) = 𝟙 X
  simp [drinfeldIso]

/-- The product of an object with another one in the centre. -/
noncomputable abbrev pair : V × V ⥤ DrinfeldCenter V :=
  (ofBraided V).prod (ofReverseBraided V) ⋙ tensor (DrinfeldCenter V)

theorem isDeligneProduct_pair : IsDeligneProduct ℂ pair :=
  isDeligneProduct_ofBraided_ofReverseBraided_of_pivotalTwist (by
    rw [pivotalTwist_eq]
    exact fgModuleCat_isModular_refl ℂ)

/-- The twist of the centre is trivial. -/
theorem pivotalTwist_center (Z : DrinfeldCenter V) :
    (pivotalTwist (DrinfeldCenter V) pivotalIso pivotalIso_naturality).hom.app Z = 𝟙 Z := by
  let X : V := Z.1
  obtain ⟨e⟩ : Nonempty ((ofBraided V).obj X ≅ Z) :=
    TensorCat.nonempty_ofBraided_iso (unitDetects_fgModuleCat ℂ) Z.1 Z.2
  have h := map_pivotalTwist_ofBraided X
  rw [pivotalTwist_eq] at h
  have hn := (pivotalTwist (DrinfeldCenter V) pivotalIso pivotalIso_naturality).hom.naturality e.hom
  simp only [Functor.id_map] at hn
  rw [← cancel_epi e.hom]
  erw [hn, ← h]
  simp

theorem isProdTwist_pair :
    IsProdTwist pair (Iso.refl (𝟭 V)) (Iso.refl (𝟭 V)).symm
      (pivotalTwist (DrinfeldCenter V) pivotalIso pivotalIso_naturality) := fun X Y =>
  (pivotalTwist_center _).trans (pair.map_id (X, Y)).symm

theorem finrank_end_unit : Module.finrank ℂ (𝟙_ V ⟶ 𝟙_ V) = 1 := by
  let e : (𝟙_ V ⟶ 𝟙_ V) ≃ₗ[ℂ] ℂ :=
    { toFun := fun f => f.hom.hom (1 : ℂ)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl
      invFun := fun c => FGModuleCat.ofHom (LinearMap.toSpanSingleton ℂ _ c)
      left_inv := fun f => ObjectProperty.hom_ext _ (ModuleCat.hom_ext
        (LinearMap.ext_ring (one_smul ℂ (f.hom.hom (1 : ℂ)))))
      right_inv := fun c => one_mul c }
  rw [e.finrank_eq]
  simp

/-- The automorphism of the identity by the scalar `2`. -/
noncomputable def double : 𝟭 V ≅ 𝟭 V :=
  NatIso.ofComponents
    (fun X => { hom := (2 : ℂ) • 𝟙 X, inv := (2⁻¹ : ℂ) • 𝟙 X
                hom_inv_id := by simp [Linear.comp_smul, smul_smul]
                inv_hom_id := by simp [Linear.comp_smul, smul_smul] })
    fun f => by simp [Linear.smul_comp, Linear.comp_smul]

end TensorCat.DomainWallTrivial
