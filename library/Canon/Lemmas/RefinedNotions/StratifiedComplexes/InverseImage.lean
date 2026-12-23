import Canon.Lemmas.ComplementaryLemmas.EtalePush.Injective
import Canon.Lemmas.RefinedNotions.StratifiedComplexes.Basic
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Exact inverse images of étale sheaves of modules

The inverse image of étale sheaves of modules along a morphism of schemes is an exact functor: at a
geometric point it is the stalk at the image. So `(T, L)`-constructibility is a condition on the
inverse images on the strata.

## Main definitions

* `RefinedNotions.StratifiedComplexes.pull`: the inverse image.

## Main results

* `RefinedNotions.StratifiedComplexes.isEtaleInverseImage_pull`
* `RefinedNotions.StratifiedComplexes.preservesFiniteLimits_pull`
* `RefinedNotions.StratifiedComplexes.isConstructible_iff`
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace RefinedNotions.StratifiedComplexes

variable (R : Type u) [CommRing R] {X Z : Scheme.{u}} (i : Z ⟶ X)

/-- The direct image of étale sheaves of modules. -/
abbrev push : Sheaf Z.smallEtaleTopology (ModuleCat.{u} R) ⥤
    Sheaf X.smallEtaleTopology (ModuleCat.{u} R) :=
  i.etaleBaseChange.sheafPushforwardContinuous _ X.smallEtaleTopology Z.smallEtaleTopology

instance preservesLimits_push : PreservesLimitsOfSize.{u, u} (push R i) := by
  have : PreservesLimitsOfSize.{u, u}
      (push R i ⋙ sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} R)) :=
    inferInstanceAs (PreservesLimitsOfSize.{u, u}
      (sheafToPresheaf Z.smallEtaleTopology (ModuleCat.{u} R) ⋙
        (Functor.whiskeringLeft _ _ (ModuleCat.{u} R)).obj i.etaleBaseChange.op))
  exact preservesLimits_of_reflects_of_preserves _
    (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} R))

instance isRightAdjoint_push : (push R i).IsRightAdjoint :=
  have : LocallySmall.{u} (Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :=
    IsGrothendieckAbelian.locallySmall
  isRightAdjoint_of_isGrothendieckAbelian.{u} _

/-- The inverse image of étale sheaves of modules. -/
abbrev pull : Sheaf X.smallEtaleTopology (ModuleCat.{u} R) ⥤
    Sheaf Z.smallEtaleTopology (ModuleCat.{u} R) :=
  i.etaleBaseChange.sheafPullback _ X.smallEtaleTopology Z.smallEtaleTopology

/-- The adjunction of inverse and direct image. -/
abbrev pullPushAdj : pull R i ⊣ push R i :=
  i.etaleBaseChange.sheafAdjunctionContinuous _ X.smallEtaleTopology Z.smallEtaleTopology

/-- The inverse image has the universal property. -/
theorem isEtaleInverseImage_pull (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)) :
    IsEtaleInverseImage i F ((pull R i).obj F) ((pullPushAdj R i).unit.app F).hom := fun H => by
  have h := ((pullPushAdj R i).homEquiv F H).bijective
  have h' : (fun g : (pull R i).obj F ⟶ H => ((pullPushAdj R i).unit.app F).hom ≫
      Functor.whiskerLeft _ g.hom) = (fun g => g.hom) ∘ (pullPushAdj R i).homEquiv F H := by
    ext1 g
    exact (congrArg (fun g => g.hom) ((pullPushAdj R i).homEquiv_unit F H g)).symm
  exact (congrArg Function.Bijective h').mpr
    (Function.Bijective.comp ⟨fun _ _ h => ObjectProperty.hom_ext _ h,
      fun ψ => ⟨ObjectProperty.homMk ψ, rfl⟩⟩ h)


/-- The inverse image of étale sheaves of modules preserves monomorphisms: at a geometric point it
is the stalk at the image. -/
instance preservesMonomorphisms_pull : (pull R i).PreservesMonomorphisms where
  preserves {F G} f _ := by
    rw [((isConservativeFamilyOfPoints_pointSmallEtale' Z).jointlyReflectMonomorphisms
      (ModuleCat.{u} R)).mono_iff]
    rintro ⟨_, ⟨y⟩⟩
    have := initiallySmall_elements_fiber i
      ((SpecToEquivOfField (SeparableClosure (Z.residueField y)) _).2
        ⟨y, CommRingCat.ofHom (algebraMap (Z.residueField y) _)⟩)
    have := Functor.PreservesMonomorphisms.of_iso
      ((pointSmallEtale ((SpecToEquivOfField (SeparableClosure (Z.residueField y)) _).2
        ⟨y, CommRingCat.ofHom (algebraMap (Z.residueField y) _)⟩)).sheafFiberComapIso
          i.etaleBaseChange (coverPreserving_etaleBaseChange i) (ModuleCat.{u} R))
    exact (pull R i ⋙ (pointSmallEtale _).sheafFiber).map_mono f

instance : (push R i).Additive := ⟨rfl⟩

instance additive_pull : (pull R i).Additive := (pullPushAdj R i).left_adjoint_additive

instance preservesFiniteColimits_pull : PreservesFiniteColimits (pull R i) :=
  have : PreservesColimitsOfSize.{0, 0} (pull R i) :=
    (pullPushAdj R i).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits _

instance preservesFiniteLimits_pull : PreservesFiniteLimits (pull R i) :=
  (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).2 fun _ hS =>
    ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).1 inferInstance _ hS).1,
      have := hS.mono_f
      inferInstance⟩

/-- A sheaf is constructible exactly when its inverse images on the strata are locally constant with
constituents in `L`. -/
theorem isConstructible_iff {S : Scheme.{u}} {s : X ⟶ S} {T : EtaleConstructibilityPair R s}
    {F : Sheaf X.smallEtaleTopology (ModuleCat.{u} R)} :
    T.IsConstructible F ↔ ∀ t, ((pull R (T.incl t)).obj F).IsLocallyConstantFinite ∧
      ObjectProperty.IsIteratedExtension (fun G => ∃ l, Nonempty (G ≅ T.sheaf t l))
        ((pull R (T.incl t)).obj F) := by
  refine ⟨fun h t => ?_, fun h t => ⟨_, _, isEtaleInverseImage_pull R _ F, h t⟩⟩
  obtain ⟨G, η, hη, hG, hG'⟩ := h t
  obtain ⟨e⟩ := nonempty_iso_of_isEtaleInverseImage hη (isEtaleInverseImage_pull R _ F)
  exact ⟨isLocallyConstantFinite_of_iso e.symm hG, isIteratedExtension_of_iso e hG'⟩

end RefinedNotions.StratifiedComplexes
