import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.SuspensionComponents
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SuspendedConstant
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.GluedDeformations

/-!
# Tensor products as loops on suspended modules

For a left fibration local over modules, components of the form `M ⊗ V` on vector spaces are
loops of that form at every section over the suspended vector spaces, compatibly with maps.

## Main definitions

* `LanglandsSpectral.suspendedLoopComponents`.

## Main results

* `LanglandsSpectral.isTensorComponents_suspendedLoopComponents`.
* `LanglandsSpectral.isTensorComponentsMap_suspendedLoopComponents`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat TensorProduct DerivedGeometry
open SSet (leftFibrations overFibreMap)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}
  {D D' : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}
  (h : IsLocalOverModules D)

/-- Tensor products are carried along isomorphisms of functors of components. -/
theorem IsTensorComponents.of_natIso {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
    {E : Over (nerve C : SSet.{u + 1})} {E' : Over (nerve C' : SSet.{u + 1})}
    (hE : leftFibrations E.hom) (hE' : leftFibrations E'.hom) {T : ModuleCat.{u} K ⥤ C}
    {T' : ModuleCat.{u} K ⥤ C'} {M : ModuleCat.{u} K}
    {φ : ∀ V : ModuleCat.{u} K, M ⊗[K] V ≃ SSet.π₀ (objectFibre E (T.obj V))}
    (hφ : IsTensorComponents T M φ) (η : T ⋙ LanglandsSpectral.componentsFunctor hE ≅ T' ⋙
      LanglandsSpectral.componentsFunctor hE') :
    IsTensorComponents T' M (fun V => (φ V).trans (η.app V).toEquiv) := by
  intro V V' f a x x' hx hxx'
  refine (componentsFunctor_map_mk hE' (T'.map f) hxx').symm.trans
    ((congrArg ((LanglandsSpectral.componentsFunctor hE').map (T'.map f)) hx).trans ?_)
  refine (ConcreteCategory.congr_hom (η.hom.naturality f) (φ V a)).symm.trans ?_
  exact congrArg (η.hom.app V') (hφ.map_apply hE f a)

/-- The loops at a section form a left fibration. -/
theorem leftFibrations_loops (hD : leftFibrations D.hom) (t : ModuleSection D) :
    leftFibrations (pathFibreProduct t t).hom :=
  pathFibreProduct.leftFibrations_hom t t ((SSet.leftHornInclusions.rlp).id_mem _)
    ((SSet.leftHornInclusions.rlp).id_mem _) hD

/-- **Components on vector spaces are loops on the suspended ones.** -/
def suspensionComponentsIso (t : ModuleSection D) :
    constModules K ⋙ LanglandsSpectral.componentsFunctor h.leftFibration ≅
      suspendedModules K ⋙ LanglandsSpectral.componentsFunctor
        (leftFibrations_loops h.leftFibration t) :=
  Functor.isoWhiskerLeft (constModules K) (deloopingComponentsIso h t) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (deloopedConstIso K)
      (LanglandsSpectral.componentsFunctor (leftFibrations_loops h.leftFibration t))

/-- The value of the identification. -/
theorem suspensionComponentsIso_hom_app (t : ModuleSection D) (V : ModuleCat.{u} K)
    (z : SSet.π₀ (objectFibre D ((constModules K).obj V))) :
    (suspensionComponentsIso h t).hom.app V z =
      (LanglandsSpectral.componentsFunctor (leftFibrations_loops h.leftFibration t)).map
        ((deloopedConstIso K).hom.app V)
        ((deloopingComponentsIso h t).hom.app ((constModules K).obj V) z) :=
  rfl

/-- **The identification is natural in the left fibration.** -/
theorem suspensionComponentsIso_naturality (h' : IsLocalOverModules D') (r : D ⟶ D')
    {t : ModuleSection D} {t' : ModuleSection D'} (e : t ≫ r = t') (V : ModuleCat.{u} K)
    (z : SSet.π₀ (objectFibre D ((constModules K).obj V))) :
    (suspensionComponentsIso h' t').hom.app V
        (SSet.mapπ₀ (overFibreMap r (LanglandsSpectral.objectVertex ((constModules K).obj V))) z) =
      SSet.mapπ₀ (overFibreMap (loopsMap r e)
        (LanglandsSpectral.objectVertex ((suspendedModules K).obj V)))
        ((suspensionComponentsIso h t).hom.app V z) := by
  subst e
  refine (suspensionComponentsIso_hom_app h' (t ≫ r) V _).trans
    ((congrArg _ (deloopingComponentsIso_naturality h h' r t ((constModules K).obj V) z)).trans ?_)
  refine Eq.trans ?_ (congrArg _ (suspensionComponentsIso_hom_app h t V z)).symm
  exact (ConcreteCategory.congr_hom
    ((LanglandsSpectral.componentsMap (leftFibrations_loops h.leftFibration t)
      (leftFibrations_loops h'.leftFibration (t ≫ r)) (loopsMap r rfl)).naturality
        ((deloopedConstIso K).hom.app V)) _).symm

variable {M M' : ModuleCat.{u} K}
  (φ : ∀ V : ModuleCat.{u} K, M ⊗[K] V ≃ SSet.π₀ (objectFibre D ((constModules K).obj V)))

/-- The loops on suspended modules, as tensor products. -/
def suspendedLoopComponents : LoopComponents D (suspendedModules K) M :=
  fun t V => (φ V).trans ((suspensionComponentsIso h t).app V).toEquiv

/-- **They are natural in the vector space.** -/
theorem isTensorComponents_suspendedLoopComponents (hφ : IsTensorComponents (constModules K) M φ)
    (t : ModuleSection D) :
    IsTensorComponents (suspendedModules K) M (suspendedLoopComponents h φ t) :=
  IsTensorComponents.of_natIso h.leftFibration (leftFibrations_loops h.leftFibration t) hφ
    (suspensionComponentsIso h t)

/-- **They are compatible with maps.** -/
theorem isTensorComponentsMap_suspendedLoopComponents (h' : IsLocalOverModules D') (r : D ⟶ D')
    {φ' : ∀ V : ModuleCat.{u} K, M' ⊗[K] V ≃ SSet.π₀ (objectFibre D' ((constModules K).obj V))}
    {ρ : M ⟶ M'} (hρ : IsTensorComponentsMap r ρ φ φ') (t : ModuleSection D)
    (t' : ModuleSection D') (e : t ≫ r = t') :
    IsTensorComponentsMap (loopsMap r e) ρ (suspendedLoopComponents h φ t)
      (suspendedLoopComponents h' φ' t') := fun V a =>
  (suspensionComponentsIso_naturality h h' r e V (φ V a)).symm.trans
    (congrArg ((suspensionComponentsIso h' t').hom.app V) (hρ V a))

end SatakeTheory.RankOne.LanglandsSpectral

end
