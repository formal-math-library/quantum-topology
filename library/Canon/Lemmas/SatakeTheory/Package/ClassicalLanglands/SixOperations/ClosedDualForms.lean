import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ClosedDualSetting
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjectionTargetIso

/-!
# The two tensor products with `D ⊗ ω⁻¹` along a morphism

For a morphism `g : X ⟶ Y` of smooth schemes, both `D_{Y←X} ⊗ (D_X ⊗ ω⁻¹)`, formed for the second
action, and `D_{X→Y} ⊗ (D_Y ⊗ ω⁻¹)`, formed for the first, are the operators `g⁻¹ω_Y → O_X`, on
which `D_X` acts by composition after and `g⁻¹D_Y` by composition before with transposes. They are
the tensor products for the other actions, after the transposition of `D ⊗ ω⁻¹`.

## Main definitions

* `ClassicalLanglands.targetSwapIso`: the transposition, exchanging the two actions.

## Main results

* `ClassicalLanglands.nonempty_transferSecondTensor_iso_transferFirstTensor`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k]

section Exchange

variable {T : TopCat.{u}} {S E : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {K : Type u} [CommRing K] {cS cS' : ∀ U : Opens T, K →+* S.obj.obj (op U)}
  {Q : (Opens T)ᵒᵖ ⥤ RingCat.{u}} {φ₀ π₀ : S.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ π : S ⟶ E} {σ : E ⟶ E}
  {N : SheafOfModules.{u} E}

/-- A map of a module to itself, semilinear over an exchange of two actions, is a map from the
module of the first to the module of the second. -/
private def exchangeMap (hσ : φ ≫ σ = π) (s : N ⟶ (SheafOfModules.restrictScalars σ).obj N) :
    (SheafOfModules.restrictScalars φ).obj N ⟶ (SheafOfModules.restrictScalars π).obj N :=
  homOfApp (M := (SheafOfModules.restrictScalars φ).obj N)
    (N := (SheafOfModules.restrictScalars π).obj N)
    (fun V => (s.val.app (op V)).hom.toAddMonoidHom)
    (fun i x => PresheafOfModules.naturality_apply s.val (homOfLE i).op x)
    fun V p x => by
      subst hσ
      exact (s.val.app (op V)).hom.map_smul (φ.hom.app (op V) p) x

/-- An involution of a module that is semilinear over the exchange of two commuting actions
identifies the modules of the two actions, and exchanges the two others. -/
private theorem exists_exchange (h : IsTensorPair cS cS' φ₀ π₀) (hφ : φ.hom = φ₀ ≫ toE)
    (hπ : π.hom = π₀ ≫ toE) (hσ : φ ≫ σ = π) (hσ' : π ≫ σ = φ)
    (s : N ⟶ (SheafOfModules.restrictScalars σ).obj N)
    (hs : ∀ (V : (Opens T)ᵒᵖ) (x : N.val.obj V),
      (s.val.app V (s.val.app V x : N.val.obj V) : N.val.obj V) = x) :
    ∃ e : (SheafOfModules.restrictScalars φ).obj N ≅ (SheafOfModules.restrictScalars π).obj N,
      (h.moduleAction hφ hπ N).IsHom (h.symm.moduleAction hπ hφ N) e.hom ∧
        (h.symm.moduleAction hπ hφ N).IsHom (h.moduleAction hφ hπ N) e.inv := by
  refine ⟨⟨exchangeMap hσ s, exchangeMap hσ' s, ?_, ?_⟩, fun V p x => ?_, fun V p x => ?_⟩
  · exact SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext <|
      LinearMap.ext fun x => hs V x
  · exact SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext <|
      LinearMap.ext fun x => hs V x
  · subst hσ'
    exact (s.val.app (op V)).hom.map_smul (π.hom.app (op V) p) x
  · subst hσ
    exact (s.val.app (op V)).hom.map_smul (φ.hom.app (op V) p) x

/-- A semilinear map is an involution if it is one on a set of generators. -/
private theorem apply_apply_of_surjective (s : N ⟶ (SheafOfModules.restrictScalars σ).obj N)
    {A : (Opens T)ᵒᵖ → Type u} (t : ∀ V, A V → N.val.obj V) (ht : ∀ V, Function.Surjective (t V))
    (f : ∀ V, A V → A V) (hf : ∀ V a, f V (f V a) = a)
    (h : ∀ V a, (s.val.app V (t V a) : N.val.obj V) = t V (f V a)) (V : (Opens T)ᵒᵖ)
    (x : N.val.obj V) : (s.val.app V (s.val.app V x : N.val.obj V) : N.val.obj V) = x := by
  obtain ⟨a, rfl⟩ := ht V x
  exact (congrArg (fun y : N.val.obj V => (s.val.app V y : N.val.obj V)) (h V a)).trans
    ((h V _).trans (congrArg (t V) (hf V a)))

end Exchange

section Swap

variable (Y : Over (Spec (CommRingCat.of k))) [Smooth Y.hom]

theorem exists_targetSwapIso : ∃ e : firstDualityTarget Y ≅ secondDualityTarget Y,
    (firstDualityAction Y).IsHom (secondDualityAction Y) e.hom ∧
      (secondDualityAction Y).IsHom (firstDualityAction Y) e.inv :=
  exists_exchange (isTensorPair_biOperators Y) rfl rfl (firstFactor_biOperatorSwap Y)
    (secondFactor_biOperatorSwap Y) (dualityTargetSwap Y)
    (apply_apply_of_surjective _ (fun V => dualityTargetSection Y V.unop)
      (fun V => (dualityTargetSection_bijective Y V.unop).2) (fun _ => swapFormHom)
      (fun _ => swapFormHom_swapFormHom) fun V => dualityTargetSwap_dualityTargetSection Y V.unop)

/-- The transposition, from `D_Y ⊗ ω⁻¹` with the first action to it with the second. -/
def targetSwapIso : firstDualityTarget Y ≅ secondDualityTarget Y :=
  (exists_targetSwapIso Y).choose

/-- It takes the second action to the first. -/
theorem isHom_targetSwapIso :
    (firstDualityAction Y).IsHom (secondDualityAction Y) (targetSwapIso Y).hom :=
  (exists_targetSwapIso Y).choose_spec.1

/-- Its inverse takes the first action to the second. -/
theorem isHom_targetSwapIso_inv :
    (secondDualityAction Y).IsHom (firstDualityAction Y) (targetSwapIso Y).inv :=
  (exists_targetSwapIso Y).choose_spec.2

end Swap

variable {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y)

/-- `D_{X→Y}` tensored with `D_Y ⊗ ω⁻¹` for the first action is the operators `g⁻¹ω_Y → O_X`. -/
def transferFirstTargetIso :
    (transferBimodule g).sheafTensorOnSheaves.obj (firstDualityTarget Y) ≅ mixedTarget g :=
  (transferBimodule g).sheafTensorOnSheaves.mapIso (targetSwapIso Y) ≪≫ transferTargetIso g

omit [Smooth X.hom] in
theorem isHom_transferFirstTargetIso :
    ((firstDualityAction Y).pullback (isLocalAlong_transferTensor g)).IsHom (mixedTargetAction g)
      (transferFirstTargetIso g).hom := by
  refine CommutingAction.IsHom.comp ?_ (isHom_transferTargetIso g)
  refine CommutingAction.isHom_of_toGerms _ fun U V i p x => ?_
  exact (congrArg _
    (CommutingAction.pullback_act_toGerms _ (isLocalAlong_transferTensor g) i p x)).trans
      (((isHom_targetSwapIso Y).map_mapEnd (isLocalAlong_transferTensor g) i p x).trans
        ((secondDualityAction Y).pullback_act_toGerms (isLocalAlong_transferTensor g) i p _).symm)

/-- `D_{Y←X}` tensored with `D_X ⊗ ω⁻¹` for the second action is the operators
`g⁻¹ω_Y → O_X`. -/
def transferSecondTargetIso :
    (transferBimoduleLeft g).sheafTensorOnSheaves.obj (secondDualityTarget X) ≅
      mixedTargetInverse g :=
  (transferBimoduleLeft g).sheafTensorOnSheaves.mapIso (targetSwapIso X).symm ≪≫ formTargetIso g

theorem isHom_transferSecondTargetIso :
    ((secondDualityAction X).map (transferBimoduleLeft g).isLocalAlong_sheafTensorOnSheaves).IsHom
      (mixedInverseAction g) (transferSecondTargetIso g).hom :=
  ((isHom_targetSwapIso_inv X).map
    (transferBimoduleLeft g).isLocalAlong_sheafTensorOnSheaves).comp (isHom_formTargetIso g)

/-- The first isomorphism, as a map of modules over both rings. -/
def transferFirstTensorTargetHom :
    (transferFirstTensor g).obj (dualityTarget Y) ⟶ mixedTargetPair g :=
  (isTensorPair_pairPresheaf (operatorConstants X)
    ((operatorConstants Y).pullback g.left.base)).liftMap
      (φ := pairFirst (operatorConstants X) ((operatorConstants Y).pullback g.left.base))
      (π := pairSecond (operatorConstants X) ((operatorConstants Y).pullback g.left.base)) rfl rfl
      _ (mixedTargetAction_hasConstants g) (transferFirstTargetIso g).hom
      (isHom_transferFirstTargetIso g)

/-- The second isomorphism, as a map of modules over both rings. -/
def transferSecondTensorTargetHom :
    (transferSecondTensor g).obj (dualityTarget X) ⟶ mixedTargetPair g :=
  (isTensorPair_pairPresheaf (operatorConstants X)
    ((operatorConstants Y).pullback g.left.base)).swapLiftMap
      (φ := pairFirst (operatorConstants X) ((operatorConstants Y).pullback g.left.base))
      (π := pairSecond (operatorConstants X) ((operatorConstants Y).pullback g.left.base)) rfl rfl
      (N := (transferBimoduleLeft g).sheafTensorOnSheaves.obj (secondDualityTarget X))
      (a := (secondDualityAction X).map
        (transferBimoduleLeft g).isLocalAlong_sheafTensorOnSheaves)
      (M := mixedTarget g) (b := mixedTargetAction g) (hb := mixedTargetAction_hasConstants g)
      (fun U => ((transferSecondTargetIso g).hom.val.app (op U)).hom.toAddMonoidHom)
      (fun i x => PresheafOfModules.naturality_apply (transferSecondTargetIso g).hom.val
        (homOfLE i).op x)
      (isHom_transferSecondTargetIso g)
      fun U p x => ((transferSecondTargetIso g).hom.val.app (op U)).hom.map_smul p x

omit [Smooth X.hom] in
theorem isIso_transferFirstTensorTargetHom : IsIso (transferFirstTensorTargetHom g) := by
  have : IsIso ((SheafOfModules.toSheaf _).map (transferFirstTensorTargetHom g)) :=
    inferInstanceAs (IsIso ((SheafOfModules.toSheaf.{u} (differentialOperatorSheaf X)).map
      (transferFirstTargetIso g).hom))
  exact isIso_of_reflects_iso (transferFirstTensorTargetHom g) (SheafOfModules.toSheaf _)

theorem isIso_transferSecondTensorTargetHom : IsIso (transferSecondTensorTargetHom g) := by
  have : IsIso ((SheafOfModules.toSheaf _).map (transferSecondTensorTargetHom g)) :=
    inferInstanceAs (IsIso ((SheafOfModules.toSheaf.{u}
      (inverseImageRing g.left.base (differentialOperatorSheaf Y).obj)).map
      (transferSecondTargetIso g).hom))
  exact isIso_of_reflects_iso (transferSecondTensorTargetHom g) (SheafOfModules.toSheaf _)

/-- **The tensor products of the two transfer bimodules with `D ⊗ ω⁻¹` agree**, with both
actions. -/
theorem nonempty_transferSecondTensor_iso_transferFirstTensor :
    Nonempty ((transferSecondTensor g).obj (dualityTarget X) ≅
      (transferFirstTensor g).obj (dualityTarget Y)) := by
  have := isIso_transferFirstTensorTargetHom g
  have := isIso_transferSecondTensorTargetHom g
  exact ⟨asIso (transferSecondTensorTargetHom g) ≪≫ (asIso (transferFirstTensorTargetHom g)).symm⟩

end SatakePackage.ClassicalLanglands

end
