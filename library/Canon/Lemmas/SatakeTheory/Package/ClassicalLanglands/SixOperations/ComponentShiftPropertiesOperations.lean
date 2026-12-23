import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageRestrictionDerived
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityShift
import Canon.Lemmas.ClassicalLanglands.SixOperations.ShriekComposition
import Canon.Lemmas.ClassicalLanglands.SixOperations.SupportDualitySheaf

/-!
# Componentwise shifts and the operations on D-modules

Direct images and duality respect supports, so they commute with componentwise shifts: by the
same numbers on the preimages of the parts, and for duality by `d` and `-d`. The case of inverse
images is `ClassicalLanglands.derivedInverseImageShiftIso`.

## Main definitions

* `ClassicalLanglands.directImageComponentShiftIso`.
* `ClassicalLanglands.dualityComponentShiftIso`.
-/

universe w w' w₁ w₂ w₃ u t

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry DerivedGeometry

noncomputable section

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

section Vanishing

variable {X Y : TopCat.{u}} {k : Type u} [Field k] {f : X ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)
  (T : RelativeBimodule f S.obj R.obj) {U : Opens X} {D : Opens Y}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} S)]
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} (restrictSheafRing D R))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (restrictSheafRing U S))]

/-- A derived tensor product vanishes over the preimage of an open where the complex does. -/
theorem RelativeBimodule.isZero_restrict_derivedTensor (hUD : U ≤ (Opens.map f).obj D)
    {A : DerivedCategory (SheafOfModules.{u} R)}
    (hA : IsZero ((restrictModules D R).mapDerivedCategory.obj A)) :
    IsZero ((restrictModules U S).mapDerivedCategory.obj
      ((RelativeBimodule.derivedTensor α T).obj A)) := by
  let g : (Opens.toTopCat X).obj U ⟶ (Opens.toTopCat Y).obj D :=
    TopCat.ofHom ⟨fun x => ⟨f x.1, hUD x.2⟩, by fun_prop⟩
  have w : g ≫ D.inclusion' = U.inclusion' ≫ f := rfl
  exact (Functor.map_isZero _ hA).of_iso
    ((RelativeBimodule.derivedTensorRestrictIso D α T w).app A)

/-- A derived direct image vanishes over an open on whose preimage the complex does. -/
theorem isZero_restrict_kInjectiveDerived_pushforward {X Y : TopCat.{u}} (f : X ⟶ Y) (V : Opens Y)
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
    (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
    [(SheafOfModules.pushforward.{u} φ).Additive]
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} S)]
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (restrictSheafRing ((Opens.map f).obj V) R))]
    [HasDerivedCategory.{w₂} (SheafOfModules.{u} (restrictSheafRing V S))]
    [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint]
    {A : DerivedCategory (SheafOfModules.{u} R)}
    (hA : IsZero ((restrictModules ((Opens.map f).obj V) R).mapDerivedCategory.obj A)) :
    IsZero ((restrictModules V S).mapDerivedCategory.obj
      ((DerivedCategory.Qh.rightAdjoint ⋙ (SheafOfModules.pushforward.{u} φ).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).obj A)) := by
  have := isLeftAdjoint_Qh_sheafOfModules (restrictSheafRing ((Opens.map f).obj V) R)
  have : (SheafOfModules.pushforward.{u} (preimageRestrictRingMap f V φ)).Additive := ⟨rfl⟩
  let T := restrictSheafRing ((Opens.map f).obj V) R
  have : (DerivedCategory.Qh (C := SheafOfModules.{u} T)).rightAdjoint.Additive :=
    (Adjunction.ofIsLeftAdjoint DerivedCategory.Qh).right_adjoint_additive
  refine IsZero.of_iso ?_ ((derivedPushforwardRestrictModulesIso f V φ).app A)
  exact (DerivedCategory.Qh.rightAdjoint ⋙
    (SheafOfModules.pushforward.{u} (preimageRestrictRingMap f V φ)).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map_isZero hA

/-- A derived tensor product followed by a derived direct image vanishes over an open on whose
preimage the complex does. -/
theorem isZero_restrict_derivedTensor_pushforward {X Y : TopCat.{u}} (f : X ⟶ Y) (V : Opens Y)
    {R' R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing X k ⟶ R'.obj)
    (T : RelativeBimodule (𝟙 X) R.obj R'.obj)
    (φ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
    [(SheafOfModules.pushforward.{u} φ).Additive]
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} S)]
    [HasDerivedCategory.{w₃} (SheafOfModules.{u} R')]
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (restrictSheafRing ((Opens.map f).obj V) R'))]
    [HasDerivedCategory.{w₂} (SheafOfModules.{u} (restrictSheafRing V S))]
    [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint]
    {A : DerivedCategory (SheafOfModules.{u} R')}
    (hA : IsZero ((restrictModules ((Opens.map f).obj V) R').mapDerivedCategory.obj A)) :
    IsZero ((restrictModules V S).mapDerivedCategory.obj
      ((DerivedCategory.Qh.rightAdjoint ⋙ (SheafOfModules.pushforward.{u} φ).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).obj
          ((RelativeBimodule.derivedTensor α T).obj A))) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing ((Opens.map f).obj V) R))
  have h := RelativeBimodule.isZero_restrict_derivedTensor (U := (Opens.map f).obj V)
    (D := (Opens.map f).obj V) α T le_rfl hA
  exact isZero_restrict_kInjectiveDerived_pushforward f V φ h

end Vanishing

/-- Vanishing under a composite functor which has a name. -/
private theorem isZero_obj_obj_of_eq {B C D E : Type*} [Category B] [Category C] [Category D]
    [Category E] {F : B ⥤ C} {G : C ⥤ D} {R : D ⥤ E} {H : B ⥤ D} {A : B}
    (h : IsZero (R.obj (G.obj (F.obj A)))) (e : F ⋙ G = H) : IsZero (R.obj (H.obj A)) := by
  subst e
  exact h

section Operations

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- The direct image vanishes over an open on whose preimage the complex does. -/
theorem isZero_restrict_directImage [CharZero k] [Smooth X.hom] [Smooth Y.hom]
    (V : Y.left.Opens)
    [HasDerivedCategory.{w₁}
        (SheafOfModules.{u} (restrictSheafRing V (differentialOperatorSheaf Y)))]
    [HasDerivedCategory.{w₂} (SheafOfModules.{u}
      (restrictSheafRing ((Opens.map f.left.base).obj V) (differentialOperatorSheaf X)))]
    {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hA : IsZero ((restrictModules ((Opens.map f.left.base).obj V)
      (differentialOperatorSheaf X)).mapDerivedCategory.obj A)) :
    IsZero ((restrictModules V (differentialOperatorSheaf Y)).mapDerivedCategory.obj
      ((directImage f).obj A)) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))
  have := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)
  have : (SheafOfModules.pushforward.{u} (operatorsToPushforward f)).Additive := ⟨rfl⟩
  exact isZero_obj_obj_of_eq (isZero_restrict_derivedTensor_pushforward f.left.base V
    (constantsHom X) (transferBimoduleLeft f) (operatorsToPushforward f) hA) rfl

section Shift

variable {ι : Type t} {W : ι → Y.left.Opens} (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥)
  (hcov : ⨆ i, W i = ⊤) [CompactSpace X.left] [CompactSpace Y.left]

/-- **Direct images commute with componentwise shifts.** -/
def directImageComponentShiftIso [CharZero k] [Smooth X.hom] [Smooth Y.hom]
    [(directImage f).Additive] [(directImage f).CommShift ℤ] (d : ι → ℤ) :
    componentShift (differentialOperatorSheaf X) (pairwise_disjoint_preimage f hdisj)
        (iSup_preimage f hcov) d ⋙ directImage f ≅
      directImage f ⋙ componentShift (differentialOperatorSheaf Y) hdisj hcov d :=
  letI : ∀ i, HasDerivedCategory
      (SheafOfModules.{u} (restrictSheafRing (W i) (differentialOperatorSheaf Y))) :=
    fun _ => HasDerivedCategory.standard _
  letI : ∀ i, HasDerivedCategory (SheafOfModules.{u}
      (restrictSheafRing ((Opens.map f.left.base).obj (W i)) (differentialOperatorSheaf X))) :=
    fun _ => HasDerivedCategory.standard _
  componentShiftCompIso (pairwise_disjoint_preimage f hdisj)
    (iSup_preimage f hcov) hdisj hcov id (directImage f) (fun _ _ => rfl)
    fun _ m hm _ hA => isZero_restrict_directImage f (W m) (hA m hm)

/-- **Duality turns componentwise shifts round.** -/
def dualityComponentShiftIso [CharZero k] [Smooth Y.hom]
    [(duality Y).Additive]
    (d : ι → ℤ) :
    (componentShift (differentialOperatorSheaf Y) hdisj hcov d).op ⋙ duality Y ≅
      duality Y ⋙ componentShift (differentialOperatorSheaf Y) hdisj hcov (-d) :=
  letI : ∀ i, HasDerivedCategory
      (SheafOfModules.{u} (restrictSheafRing (W i) (differentialOperatorSheaf Y))) :=
    fun _ => HasDerivedCategory.standard _
  componentShiftCompIsoOp hdisj hcov hdisj hcov id (duality Y) (dualityShiftIso Y) (fun _ _ => rfl)
    fun _ m hm _ hA => supportOutside_duality Y (W m) (hA m hm)

end Shift

end Operations

end SatakePackage.ClassicalLanglands
