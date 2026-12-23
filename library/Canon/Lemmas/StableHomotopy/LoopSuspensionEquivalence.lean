import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrp
import Canon.Lemmas.StableHomotopy.LoopSuspensionAdjunction
import Canon.Lemmas.StableHomotopy.SuspensionShift
import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# Suspension and loops are inverse equivalences of the homotopy category of spectra

The suspension and the loop spectrum preserve weak equivalences, so they induce functors on the
homotopy category `ho S`.  The adjunction between them induces an adjunction on `ho S`, whose
unit and counit are isomorphisms: the two functors are inverse equivalences of `ho S`.  The
isomorphisms `π_n (ΩZ) ≃ π_{n+1} (Z)` are natural for the morphisms of `ho S`.
-/

universe u

open CategoryTheory

noncomputable section

namespace SequentialSpectrum

/-- The loop spectrum as a functor on the homotopy category of spectra. -/
def hoLoop : HomotopyCategory.{u} ⥤ HomotopyCategory.{u} :=
  Localization.Construction.lift (loopFunctor ⋙ toHomotopyCategory) fun _ _ j hj =>
    weakEquivalences.Q_inverts _ ((weakEquivalences_loopMap_iff j).2 hj)

/-- The suspension as a functor on the homotopy category of spectra. -/
def hoSuspension : HomotopyCategory.{u} ⥤ HomotopyCategory.{u} :=
  Localization.Construction.lift (suspensionFunctor ⋙ toHomotopyCategory) fun _ _ f hf =>
    weakEquivalences.Q_inverts _ (weakEquivalences_suspensionMap f hf)

variable {X Y : SequentialSpectrum.{u}}

/-- The loop functor of `ho S` on the class of a map of spectra. -/
theorem hoLoop_map (j : X ⟶ Y) :
    hoLoop.map (toHomotopyCategory.map j) = toHomotopyCategory.map (loopMap j) := rfl

/-- The suspension functor of `ho S` on the class of a map of spectra. -/
theorem hoSuspension_map (f : X ⟶ Y) :
    hoSuspension.map (toHomotopyCategory.map f) = toHomotopyCategory.map (suspensionMap f) := rfl

/-- The square formed by the loop functor on spectra, the functor `hoLoop` and the two functors to
the homotopy category commutes up to isomorphism. -/
instance hoLoopCatCommSq :
    CatCommSq loopFunctor.{u} toHomotopyCategory toHomotopyCategory hoLoop :=
  ⟨Iso.refl _⟩

/-- The square formed by the suspension functor on spectra, the functor `hoSuspension` and the two
functors to the homotopy category commutes up to isomorphism. -/
instance hoSuspensionCatCommSq :
    CatCommSq suspensionFunctor.{u} toHomotopyCategory toHomotopyCategory hoSuspension :=
  ⟨Iso.refl _⟩

/-- On the homotopy category of spectra the suspension is left adjoint to the loop functor. -/
def hoSuspensionLoopAdjunction : hoSuspension.{u} ⊣ hoLoop.{u} :=
  suspensionLoopAdjunction.localization toHomotopyCategory weakEquivalences toHomotopyCategory
    weakEquivalences hoSuspension hoLoop

/-- The unit of the adjunction on `ho S` at a spectrum is the class of the map
`X → Ω(X ∧ S¹)`. -/
theorem hoSuspensionLoopAdjunction_unit_app (X : SequentialSpectrum.{u}) :
    hoSuspensionLoopAdjunction.unit.app (toHomotopyCategory.obj X) =
      toHomotopyCategory.map X.loopUnit := by
  refine (Adjunction.localization_unit_app suspensionLoopAdjunction toHomotopyCategory
    weakEquivalences toHomotopyCategory weakEquivalences hoSuspension hoLoop X).trans ?_
  change toHomotopyCategory.map X.loopUnit ≫ 𝟙 (toHomotopyCategory.obj X.suspension.loop) ≫
    hoLoop.map (𝟙 (toHomotopyCategory.obj X.suspension)) = _
  exact (congrArg (fun φ => toHomotopyCategory.map X.loopUnit ≫ φ)
    ((Category.id_comp _).trans (hoLoop.map_id (toHomotopyCategory.obj X.suspension)))).trans
      (Category.comp_id (toHomotopyCategory.map X.loopUnit))

/-- The counit of the adjunction on `ho S` at a spectrum is the class of the evaluation map
`ΩZ ∧ S¹ → Z`. -/
theorem hoSuspensionLoopAdjunction_counit_app (Z : SequentialSpectrum.{u}) :
    hoSuspensionLoopAdjunction.counit.app (toHomotopyCategory.obj Z) =
      toHomotopyCategory.map Z.loopCounit := by
  refine (Adjunction.localization_counit_app suspensionLoopAdjunction toHomotopyCategory
    weakEquivalences toHomotopyCategory weakEquivalences hoSuspension hoLoop Z).trans ?_
  change hoSuspension.map (𝟙 (toHomotopyCategory.obj Z.loop)) ≫
    𝟙 (toHomotopyCategory.obj Z.loop.suspension) ≫ toHomotopyCategory.map Z.loopCounit = _
  exact (congrArg₂ (· ≫ ·) (hoSuspension.map_id (toHomotopyCategory.obj Z.loop))
    (Category.id_comp (toHomotopyCategory.map Z.loopCounit))).trans (Category.id_comp _)

/-- The unit of the adjunction between suspension and loops on the homotopy category of spectra is
an isomorphism at every object. -/
instance (A : HomotopyCategory.{u}) : IsIso (hoSuspensionLoopAdjunction.unit.app A) := by
  have h : IsIso (toHomotopyCategory.map
      ((Localization.Construction.objEquiv weakEquivalences).symm A).loopUnit) :=
    weakEquivalences.Q_inverts _ (weakEquivalences_loopUnit _)
  rwa [← hoSuspensionLoopAdjunction_unit_app] at h

/-- The counit of the adjunction between suspension and loops on the homotopy category of spectra is
an isomorphism at every object. -/
instance (A : HomotopyCategory.{u}) : IsIso (hoSuspensionLoopAdjunction.counit.app A) := by
  have h : IsIso (toHomotopyCategory.map
      ((Localization.Construction.objEquiv weakEquivalences).symm A).loopCounit) :=
    weakEquivalences.Q_inverts _ (weakEquivalences_loopCounit _)
  rwa [← hoSuspensionLoopAdjunction_counit_app] at h

/-- The suspension and the loop functor are inverse equivalences of the homotopy category of
spectra. -/
def hoSuspensionLoopEquivalence : HomotopyCategory.{u} ≌ HomotopyCategory.{u} :=
  hoSuspensionLoopAdjunction.toEquivalence

/-- The loop functor on the homotopy category of spectra is an equivalence. -/
instance : hoLoop.{u}.IsEquivalence :=
  hoSuspensionLoopEquivalence.isEquivalence_inverse

/-- The suspension functor on the homotopy category of spectra is an equivalence. -/
instance : hoSuspension.{u}.IsEquivalence :=
  hoSuspensionLoopEquivalence.isEquivalence_functor

/-- The isomorphisms `π_n (X) ≃ π_{n+1} (X ∧ S¹)` are natural in the spectrum. -/
theorem Hom.homotopyGroupMap_suspensionHomotopyGroupEquiv (f : X ⟶ Y) (n : ℤ)
    (x : X.homotopyGroup n) :
    (suspensionMap f).homotopyGroupMap (n + 1) (X.suspensionHomotopyGroupEquiv n x) =
      Y.suspensionHomotopyGroupEquiv n (f.homotopyGroupMap n x) := by
  rw [suspensionHomotopyGroupEquiv_apply, suspensionHomotopyGroupEquiv_apply,
    ← loopHomotopyGroupEquiv_homotopyGroupMap, ← Hom.homotopyGroupMap_comp,
    ← Hom.homotopyGroupMap_comp, loopUnit_naturality]

/-- The isomorphisms `π_n (X) ≃ π_{n+1} (X ∧ S¹)`, as a natural transformation of functors on
spectra. -/
def suspensionHomotopyGroupNatTrans (n : ℤ) :
    homotopyGroupCommGrp.{u} n ⟶ suspensionFunctor ⋙ homotopyGroupCommGrp (n + 1) where
  app X := CommGrpCat.ofHom (X.suspensionHomotopyGroupEquiv n).toMonoidHom
  naturality _ _ f := CommGrpCat.hom_ext (MonoidHom.ext fun x =>
    (f.homotopyGroupMap_suspensionHomotopyGroupEquiv n x).symm)

/-- The isomorphisms `π_n (X) ≃ π_{n+1} (X ∧ S¹)`, as a natural transformation of functors on the
homotopy category of spectra. -/
def hoSuspensionHomotopyGroupNatTrans (n : ℤ) :
    hoHomotopyGroupCommGrp.{u} n ⟶ hoSuspension ⋙ hoHomotopyGroupCommGrp (n + 1) :=
  Localization.Construction.natTransExtension
    (show toHomotopyCategory ⋙ hoHomotopyGroupCommGrp.{u} n ⟶
      toHomotopyCategory ⋙ hoSuspension ⋙ hoHomotopyGroupCommGrp (n + 1) from
      suspensionHomotopyGroupNatTrans n)

/-- The isomorphisms `π_n (X) ≃ π_{n+1} (X ∧ S¹)` are natural for the morphisms of the homotopy
category of spectra. -/
theorem hoHomotopyGroupCommGrp_map_hoSuspension (n : ℤ) (f : HomotopyClasses X Y)
    (x : X.homotopyGroup n) :
    ((hoHomotopyGroupCommGrp (n + 1)).map (hoSuspension.map f)).hom
        (X.suspensionHomotopyGroupEquiv n x) =
      Y.suspensionHomotopyGroupEquiv n (((hoHomotopyGroupCommGrp n).map f).hom x) := by
  have h := (hoSuspensionHomotopyGroupNatTrans n).naturality f
  have hX : (hoSuspensionHomotopyGroupNatTrans n).app (toHomotopyCategory.obj X) =
      CommGrpCat.ofHom (X.suspensionHomotopyGroupEquiv n).toMonoidHom :=
    Localization.Construction.NatTransExtension.app_eq _ X
  have hY : (hoSuspensionHomotopyGroupNatTrans n).app (toHomotopyCategory.obj Y) =
      CommGrpCat.ofHom (Y.suspensionHomotopyGroupEquiv n).toMonoidHom :=
    Localization.Construction.NatTransExtension.app_eq _ Y
  rw [hX, hY] at h
  exact (congrArg (fun φ => φ.hom x) h).symm

end SequentialSpectrum
