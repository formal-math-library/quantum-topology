import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Biproduct
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.TransferPullback
import Canon.Lemmas.LanglandsSatake.InverseImage.PullbackComposition

/-!
# Inverse images of D-modules compose

On smooth schemes over a field of characteristic zero the composite of two universal maps of
D-modules is universal: the inverse image of an inverse image is the inverse image along the
composite.

## Main results

* `SatakeTheory.exists_iso_of_isUniversal`: two inverse images along one map agree.
* `SatakeTheory.isUniversal_comp`: inverse images compose.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry Opposite TopologicalSpace

namespace SatakeTheory

attribute [local instance] sectionsAlgebra

section Ring

variable {k : Type u} [CommRing k] {X Y : Over (Spec (CommRingCat.of k))} {f : Y ⟶ X}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- Two inverse images of a D-module along one map are isomorphic under the module. -/
theorem exists_iso_of_isUniversal {φ : DModuleMap f M N} {φ' : DModuleMap f M N'}
    (h : φ.IsUniversal) (h' : φ'.IsUniversal) :
    ∃ e : N ≅ N', DModuleMap.postHom φ e.hom = φ' := by
  obtain ⟨g, hg, -⟩ := h N' φ'
  obtain ⟨g', hg', -⟩ := h' N φ
  refine ⟨⟨g, g', ?_, ?_⟩, DModuleMap.ext (funext fun U => AddMonoidHom.ext (hg U))⟩
  · exact (h N φ).unique (fun U m => (congrArg (g'.val.app _).hom (hg U m)).trans (hg' U m))
      fun _ _ => rfl
  · exact (h' N' φ').unique (fun U m => (congrArg (g.val.app _).hom (hg' U m)).trans (hg U m))
      fun _ _ => rfl

end Ring

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] {f : Y ⟶ X} {g : Z ⟶ Y}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {L : SheafOfModules.{u} (differentialOperatorSheaf Z)}

/-- **Inverse images compose.** -/
theorem isUniversal_comp (hM : isQuasicoherentDModule X M) {φ : DModuleMap f M N}
    {ψ : DModuleMap g N L} (hφ : φ.IsUniversal) (hψ : ψ.IsUniversal) :
    (φ.comp ψ).IsUniversal := by
  have hu := isUniversal_transferUnit f hM
  have hN : isQuasicoherentDModule Y (transferPullback f M) :=
    haveI : ((forgetAction X).obj M).IsQuasicoherent := hM
    hu.isQuasicoherent
  obtain ⟨α, rfl⟩ := exists_iso_of_isUniversal hu hφ
  obtain ⟨β, hβ⟩ := exists_iso_of_isUniversal (isUniversal_transferUnit g hN) (hψ.preHom_iso α)
  let γ := (LanglandsSatake.transferPullbackCompIso g f).app M
  have hγ : ∀ (U : X.left.Opens) (m : DSections M U),
      γ.inv.val.app (op ((g ≫ f).left ⁻¹ᵁ U)) ((transferUnit (g ≫ f) M).app U m) =
        (transferUnit g (transferPullback f M)).app _ ((transferUnit f M).app U m) := by
    intro U m
    let T := transferBimodule (g ≫ f)
    have key : γ.hom.val.app (op (g.left ⁻¹ᵁ (f.left ⁻¹ᵁ U)))
        (transferUnitOn g (transferPullback f M) le_rfl (transferUnitOn f M le_rfl m)) =
          transferUnitOn (g ≫ f) M le_rfl m :=
      (LanglandsSatake.transferPullbackCompIso_hom_sheafTmul g f ⟨_, le_rfl⟩ ⟨U, le_rfl⟩
        (pullbackOperator g _) (pullbackOperator f (f.left ⁻¹ᵁ U)) m).trans
        (congrArg (fun z => LanglandsSatake.sheafTmul T (M := M.val) ⟨U, le_rfl⟩ z m)
          (composeOperators_pullbackOperator le_rfl))
    refine (congrArg (γ.inv.val.app (op ((g ≫ f).left ⁻¹ᵁ U))) key.symm).trans ?_
    exact congrArg (fun e => e.val.app (op ((g ≫ f).left ⁻¹ᵁ U))
      (transferUnitOn g (transferPullback f M) le_rfl (transferUnitOn f M le_rfl m))) γ.hom_inv_id
  have key : (DModuleMap.postHom (transferUnit f M) α.hom).comp ψ =
      DModuleMap.postHom (transferUnit (g ≫ f) M) (γ.symm ≪≫ β).hom := by
    refine DModuleMap.ext (funext fun U => AddMonoidHom.ext fun m => ?_)
    refine Eq.trans ?_ (congrArg (β.hom.val.app _) (hγ U m)).symm
    exact congr(($hβ).app (f.left ⁻¹ᵁ U) ((transferUnit f M).app U m)).symm
  rw [key]
  exact (isUniversal_transferUnit _ hM).postHom_iso _

end SatakeTheory

end
