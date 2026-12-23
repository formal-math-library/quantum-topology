import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionTargetForms
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionTransfer

/-!
# The two lifts of `D ⊗ ω⁻¹` along a morphism agree

`D_{X→Y}` tensored with the second action of `D_Y ⊗ ω⁻¹` and `D_{Y←X}` tensored with the first
action of `D_X ⊗ ω⁻¹` are both the operators `f⁻¹ω_Y → O_X`, as modules over `D_X ⊗ f⁻¹D_Y`.

## Main definitions

* `ClassicalLanglands.IsTensorPair.swapLiftMap`: maps from modules of the second action to modules
  of the first which take each action to the other.

## Main results

* `ClassicalLanglands.nonempty_transferLiftTensor_dualityTarget_iso`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

namespace IsTensorPair

variable {Z : TopCat.{u}} {S P : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  {Q : (Opens Z)ᵒᵖ ⥤ RingCat.{u}} {K : Type u} [CommRing K]
  {cS : ∀ U : Opens Z, K →+* S.obj.obj (op U)} {cP : ∀ U : Opens Z, K →+* P.obj.obj (op U)}
  {φ₀ : S.obj ⟶ Q} {π₀ : P.obj ⟶ Q} {E : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  {toE : Q ⟶ E.obj} [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Z) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Z) toE]
  {φ : S ⟶ E} {π : P ⟶ E} (h : IsTensorPair cS cP φ₀ π₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)

/-- A map from a module of the second action to one of the first which takes each action to the
other, as a map of the modules over `E`. -/
def swapLiftMap {N : SheafOfModules.{u} P} {a : CommutingAction S N} {ha : a.HasConstants cP cS}
    {M : SheafOfModules.{u} S} {b : CommutingAction P M} {hb : b.HasConstants cS cP}
    (g : ∀ U : Opens Z, N.val.obj (op U) →+ M.val.obj (op U))
    (hres : ∀ {U V : Opens Z} (i : V ≤ U) (x : N.val.obj (op U)),
      g V (resHom N i x) = resHom M i (g U x))
    (hS : ∀ (U : Opens Z) (s : S.obj.obj (op U)) (x : N.val.obj (op U)),
      g U (a.act U s x) = s • g U x)
    (hP : ∀ (U : Opens Z) (p : P.obj.obj (op U)) (x : N.val.obj (op U)),
      g U (p • x) = b.act U p (g U x)) :
    h.symm.liftModule a ha toE ⟶ h.liftModule b hb toE :=
  h.homMk hφ hπ g hres
    (fun U s x => (congrArg (g U) (h.symm.liftModule_smul_right a ha hφ U s x)).trans
      ((hS U s x).trans (h.liftModule_smul_left b hb hφ U s _).symm))
    fun U p x => (congrArg (g U) (h.symm.liftModule_smul_left a ha hπ U p x)).trans
      ((hP U p x).trans (h.liftModule_smul_right b hb hπ U p _).symm)

end IsTensorPair

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y)

/-- Composition, as a map of the first lift to the operators over both rings. -/
def transferLiftTargetHom :
    (transferLiftTensor f).obj (dualityTarget Y) ⟶ mixedTargetPair f :=
  (isTensorPair_pairPresheaf (operatorConstants X)
    ((operatorConstants Y).pullback f.left.base)).liftMap
      (φ := pairFirst (operatorConstants X) ((operatorConstants Y).pullback f.left.base))
      (π := pairSecond (operatorConstants X) ((operatorConstants Y).pullback f.left.base)) rfl rfl
      _ (mixedTargetAction_hasConstants f) (transferTargetIso f).hom (isHom_transferTargetIso f)

/-- Composition, as a map of the second lift to the operators over both rings. -/
def transferLeftLiftTargetHom :
    (transferLeftLiftTensor f).obj (dualityTarget X) ⟶ mixedTargetPair f :=
  (isTensorPair_pairPresheaf (operatorConstants X)
    ((operatorConstants Y).pullback f.left.base)).swapLiftMap
      (φ := pairFirst (operatorConstants X) ((operatorConstants Y).pullback f.left.base))
      (π := pairSecond (operatorConstants X) ((operatorConstants Y).pullback f.left.base)) rfl rfl
      (N := (transferBimoduleLeft f).sheafTensorOnSheaves.obj (firstDualityTarget X))
      (a := (firstDualityAction X).map
        (transferBimoduleLeft f).isLocalAlong_sheafTensorOnSheaves)
      (M := mixedTarget f) (b := mixedTargetAction f) (hb := mixedTargetAction_hasConstants f)
      (fun U => ((formTargetIso f).hom.val.app (op U)).hom.toAddMonoidHom)
      (fun i x => PresheafOfModules.naturality_apply (formTargetIso f).hom.val (homOfLE i).op x)
      (isHom_formTargetIso f)
      fun U p x => ((formTargetIso f).hom.val.app (op U)).hom.map_smul p x

omit [Smooth X.hom] in
theorem isIso_transferLiftTargetHom : IsIso (transferLiftTargetHom f) := by
  have : IsIso ((SheafOfModules.toSheaf _).map (transferLiftTargetHom f)) :=
    inferInstanceAs (IsIso ((SheafOfModules.toSheaf.{u} (differentialOperatorSheaf X)).map
      (transferTargetIso f).hom))
  exact isIso_of_reflects_iso (transferLiftTargetHom f) (SheafOfModules.toSheaf _)

theorem isIso_transferLeftLiftTargetHom : IsIso (transferLeftLiftTargetHom f) := by
  have : IsIso ((SheafOfModules.toSheaf _).map (transferLeftLiftTargetHom f)) :=
    inferInstanceAs (IsIso ((SheafOfModules.toSheaf.{u}
      (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)).map
      (formTargetIso f).hom))
  exact isIso_of_reflects_iso (transferLeftLiftTargetHom f) (SheafOfModules.toSheaf _)

/-- **The two lifts of `D ⊗ ω⁻¹` agree**: both are the operators `f⁻¹ω_Y → O_X`. -/
theorem nonempty_transferLiftTensor_dualityTarget_iso :
    Nonempty ((transferLiftTensor f).obj (dualityTarget Y) ≅
      (transferLeftLiftTensor f).obj (dualityTarget X)) := by
  have := isIso_transferLiftTargetHom f
  have := isIso_transferLeftLiftTargetHom f
  exact ⟨asIso (transferLiftTargetHom f) ≪≫ (asIso (transferLeftLiftTargetHom f)).symm⟩

end SatakePackage.ClassicalLanglands

end
