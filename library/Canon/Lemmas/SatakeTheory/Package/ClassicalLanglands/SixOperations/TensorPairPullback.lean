import Canon.Lemmas.ClassicalLanglands.DModule.SheafHomUnit
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ConstantScalars
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.TensorPairFunctor

/-!
# Lifts of functors local along a map to modules with two actions

Let `(S, P)` be a tensor pair into `E` on `Y` and `(S', f⁻¹P)` one into `E'` on `X`. An additive
functor from `S`-modules to `S'`-modules that is local along `f : X ⟶ Y` and takes the constants
to the constants lifts to a functor from `E`-modules to `E'`-modules, exact if the functor is.

## Main definitions

* `ClassicalLanglands.IsTensorPair.pullbackFunctor`: the lift.
* `ClassicalLanglands.IsTensorPair.pullbackFunctorIso`: it lifts the functor.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits

universe u

namespace SatakePackage.ClassicalLanglands.IsTensorPair

open _root_.ClassicalLanglands

open SatakePackage

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S P : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {S' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {K : Type u} [CommRing K] {α : CentralConstants K S} {β : CentralConstants K P}
  {α' : CentralConstants K S'}
  {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {Q' : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
  {φ₀ : S.obj ⟶ Q} {π₀ : P.obj ⟶ Q}
  {φ₀' : S'.obj ⟶ Q'} {π₀' : (inverseImageRing f P.obj).obj ⟶ Q'}
  {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {E' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {toE : Q ⟶ E.obj} {toE' : Q' ⟶ E'.obj}
  {φ : S ⟶ E} {π : P ⟶ E} {φ' : S' ⟶ E'} {π' : inverseImageRing f P.obj ⟶ E'}
  (h : IsTensorPair α.toRingHom β.toRingHom φ₀ π₀)
  (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)
  (h' : IsTensorPair α'.toRingHom (β.pullback f).toRingHom φ₀' π₀')
  (hφ' : φ'.hom = φ₀' ≫ toE') (hπ' : π'.hom = π₀' ≫ toE')
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) toE']
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) toE']
  {Θ : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S'} [Θ.Additive]
  (hΘ : IsLocalAlong f Θ) (hp : α.Preserved α' Θ)

theorem isHom_pullback_map {A B : SheafOfModules.{u} E} (g : A ⟶ B) :
    ((h.moduleAction hφ hπ A).pullback hΘ).IsHom ((h.moduleAction hφ hπ B).pullback hΘ)
      (Θ.map ((SheafOfModules.restrictScalars φ).map g)) :=
  CommutingAction.isHom_of_toGerms _ fun _ _ i p x =>
    (congrArg _ ((h.moduleAction hφ hπ A).pullback_act_toGerms hΘ i p x)).trans
      (((h.isHom_restrictScalars_map hφ hπ g).map_mapEnd hΘ i p x).trans
        ((h.moduleAction hφ hπ B).pullback_act_toGerms hΘ i p _).symm)

/-- The lift of a functor local along `f` to the modules with two actions. -/
def pullbackFunctor : SheafOfModules.{u} E ⥤ SheafOfModules.{u} E' where
  obj N := h'.liftModule ((h.moduleAction hφ hπ N).pullback hΘ)
    ((h.hasConstants_moduleAction hφ hπ N).pullback hΘ hp) toE'
  map g := h'.liftMap hφ' hπ' _ _ _ (h.isHom_pullback_map hφ hπ hΘ g)
  map_id N := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext <|
    LinearMap.ext fun x => congrArg (fun g => g.val.app U x)
      ((SheafOfModules.restrictScalars φ ⋙ Θ).map_id N)
  map_comp g g' := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => congrArg (fun ψ => ψ.val.app U x)
      ((SheafOfModules.restrictScalars φ ⋙ Θ).map_comp g g')

instance pullbackFunctor_additive :
    (h.pullbackFunctor hφ hπ h' hφ' hπ' hΘ hp).Additive where
  map_add {_ _ g g'} := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => congrArg (fun ψ => ψ.val.app U x)
      ((SheafOfModules.restrictScalars φ ⋙ Θ).map_add (f := g) (g := g'))

/-- It lifts the functor. -/
def pullbackFunctorIso :
    h.pullbackFunctor hφ hπ h' hφ' hπ' hΘ hp ⋙ SheafOfModules.restrictScalars φ' ≅
      SheafOfModules.restrictScalars φ ⋙ Θ :=
  NatIso.ofComponents (fun _ => h'.liftModuleIso hφ' _ _) fun _ =>
    SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
      ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

/-- The lift of an exact functor is exact. -/
theorem preservesHomology_pullbackFunctor [Θ.PreservesHomology] :
    (h.pullbackFunctor hφ hπ h' hφ' hπ' hΘ hp).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun c hc => by
    have := SheafHomComplex.preservesHomology_toSheaf S
    have := SheafHomComplex.preservesHomology_toSheaf S'
    have := SheafHomComplex.preservesHomology_toSheaf E
    have := SheafHomComplex.preservesHomology_toSheaf E'
    have h₁ : (c.map (SheafOfModules.restrictScalars φ)).Exact := by
      rw [← ShortComplex.exact_map_iff_of_faithful _ (SheafOfModules.toSheaf.{u} S)]
      exact hc.map (SheafOfModules.toSheaf.{u} E)
    have h₂ := (ShortComplex.exact_iff_of_iso (c.mapNatIso
      (h.pullbackFunctorIso hφ hπ h' hφ' hπ' hΘ hp))).2 (h₁.map Θ)
    rw [← ShortComplex.exact_map_iff_of_faithful _ (SheafOfModules.toSheaf.{u} E')]
    exact h₂.map (SheafOfModules.toSheaf.{u} S')

end SatakePackage.ClassicalLanglands.IsTensorPair

end
