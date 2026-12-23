import Canon.Lemmas.MicrolocalSheaf.Derived.StalkPlus
import Canon.Lemmas.MicrolocalSheaf.Derived.CutPlus
import Canon.Lemmas.MicrolocalSheaf.Derived.DirectImage
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Sections supported in a closed subset

For a closed subset `C` of a space `X` the functor that restricts a sheaf to `C` and pushes it
forward again is exact and has a right adjoint, which sends a sheaf to its subsheaf of sections
supported in `C`.  The right derived functor of this adjoint is written `i_* i^!`, for the
inclusion `i` of `C`; it maps to the identity.

## Main definitions

* `closedSections R C`: the sections supported in `C`.
* `supportPlus R C`: its right derived functor.
* `supportPlusMap R C`: the map from it to the identity.
-/

universe w u

open CategoryTheory TopologicalSpace Topology TopCat.Sheaf TopCat.Sheaf.Microlocal
open Limits hiding pullback

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {R : Type u} [Ring R] {X : TopCat.{u}}

variable (R) in
/-- The map from a sheaf to the direct image of its restriction to the complement of a closed
subset. -/
abbrev awayMap (C : Closeds X) : 𝟭 (TopCat.Sheaf (ModuleCat.{u} R) X) ⟶
    pullback (ModuleCat.{u} R) C.compl.inclusion' ⋙
      pushforward (ModuleCat.{u} R) C.compl.inclusion' :=
  (pullbackPushforwardAdjunction (ModuleCat.{u} R) C.compl.inclusion').unit

/-- A morphism from a sheaf supported in a closed subset to a direct image from the complement
is zero. -/
theorem eq_zero_of_isSupportedIn (C : Closeds X) {A : TopCat.Sheaf (ModuleCat.{u} R) X}
    (hA : IsSupportedIn (C : Set X) A)
    {G : TopCat.Sheaf (ModuleCat.{u} R) ((Opens.toTopCat X).obj C.compl)}
    (f : A ⟶ (pushforward (ModuleCat.{u} R) C.compl.inclusion').obj G) : f = 0 := by
  refine ((pullbackPushforwardAdjunction (ModuleCat.{u} R)
    C.compl.inclusion').homEquiv A G).symm.injective ?_
  have hz : IsZero ((pullback (ModuleCat.{u} R) C.compl.inclusion').obj A) :=
    isZero_of_isSupportedIn_empty fun x _ ↦
      (hA x.1 x.2).of_iso ((pullbackStalkIso C.compl.inclusion' x).app A)
  exact hz.eq_of_src _ _

variable (R) in
/-- The functor of sections supported in a closed subset: the kernel of the map to the direct
image of the restriction to the complement. -/
def closedSections (C : Closeds X) :
    TopCat.Sheaf (ModuleCat.{u} R) X ⥤ TopCat.Sheaf (ModuleCat.{u} R) X where
  obj F := kernel ((awayMap R C).app F)
  map f := kernel.map _ _ f _ ((awayMap R C).naturality f).symm
  map_id F := by
    rw [← cancel_mono (kernel.ι _)]
    simp
  map_comp f g := by
    rw [← cancel_mono (kernel.ι _)]
    simp

variable (R) in
/-- The inclusion of the sections supported in a closed subset. -/
def closedSectionsι (C : Closeds X) : closedSections R C ⟶ 𝟭 _ where
  app F := kernel.ι ((awayMap R C).app F)
  naturality _ _ _ := kernel.lift_ι _ _ _

instance (C : Closeds X) (F : TopCat.Sheaf (ModuleCat.{u} R) X) :
    Mono ((closedSectionsι R C).app F) :=
  inferInstanceAs (Mono (kernel.ι _))

instance (C : Closeds X) : (closedSections R C).Additive where
  map_add {F G f g} := by
    rw [← cancel_mono ((closedSectionsι R C).app G), Preadditive.add_comp]
    simp only [NatTrans.naturality, Functor.id_map, Preadditive.comp_add]

/-- The sections supported in a closed subset form a sheaf supported there. -/
theorem isSupportedIn_closedSections (C : Closeds X) (F : TopCat.Sheaf (ModuleCat.{u} R) X) :
    IsSupportedIn (C : Set X) ((closedSections R C).obj F) := fun x hx ↦ by
  have hx' : x ∈ C.compl := hx
  let adj := pullbackPushforwardAdjunction (ModuleCat.{u} R) C.compl.inclusion'
  -- the map to the direct image is an isomorphism on the stalks outside the subset
  have h₁ : IsIso ((pullback (ModuleCat.{u} R) C.compl.inclusion').map ((awayMap R C).app F)) := by
    have := isIso_openCounit (R := R) C.compl.isOpenEmbedding
    have : IsIso ((pullback (ModuleCat.{u} R) C.compl.inclusion').map ((awayMap R C).app F) ≫
        adj.counit.app ((pullback (ModuleCat.{u} R) C.compl.inclusion').obj F)) := by
      erw [adj.left_triangle_components]; exact IsIso.id _
    exact IsIso.of_isIso_comp_right _ (adj.counit.app _)
  have h₂ : IsIso ((moduleStalk R x).map ((awayMap R C).app F)) :=
    (NatIso.isIso_map_iff (pullbackStalkIso (R := R) C.compl.inclusion' ⟨x, hx'⟩)
      ((awayMap R C).app F)).1
      (inferInstanceAs (IsIso ((moduleStalk R (⟨x, hx'⟩ : C.compl)).map
        ((pullback (ModuleCat.{u} R) C.compl.inclusion').map ((awayMap R C).app F)))))
  have h₃ : (moduleStalk R x).map ((closedSectionsι R C).app F) = 0 := by
    rw [← cancel_mono ((moduleStalk R x).map ((awayMap R C).app F)), ← Functor.map_comp,
      zero_comp]
    exact (congrArg _ (kernel.condition ((awayMap R C).app F))).trans (Functor.map_zero _ _ _)
  rw [IsZero.iff_id_eq_zero]
  refine (cancel_mono ((moduleStalk R x).map ((closedSectionsι R C).app F))).1 ?_
  rw [h₃, comp_zero, comp_zero]

/-- A morphism from a sheaf supported in a closed subset factors through the sections supported
there. -/
def closedSectionsLift (C : Closeds X) {A F : TopCat.Sheaf (ModuleCat.{u} R) X}
    (hA : IsSupportedIn (C : Set X) A) (f : A ⟶ F) : A ⟶ (closedSections R C).obj F :=
  kernel.lift _ f (eq_zero_of_isSupportedIn C hA _)

@[reassoc (attr := simp)]
theorem closedSectionsLift_ι (C : Closeds X) {A F : TopCat.Sheaf (ModuleCat.{u} R) X}
    (hA : IsSupportedIn (C : Set X) A) (f : A ⟶ F) :
    closedSectionsLift C hA f ≫ (closedSectionsι R C).app F = f :=
  kernel.lift_ι _ _ _

/-- The map to a closed cut is an epimorphism. -/
theorem epi_cutClosedMap_app (C : Closeds X) (F : TopCat.Sheaf (ModuleCat.{u} R) X) :
    Epi ((cutClosedMap R C).app F) :=
  (cutShortComplex_shortExact (U := C.compl) (fun _ ↦ Iff.rfl) F).epi_g

/-- Restriction to a closed subset followed by push-forward is left adjoint to the sections
supported in the subset. -/
def closedSectionsAdjunction (C : Closeds X) : cutClosed R C ⊣ closedSections R C :=
  haveI (F : TopCat.Sheaf (ModuleCat.{u} R) X) :=
    isIso_cutClosedMap C (isSupportedIn_closedSections C F)
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun A ↦ (cutClosedMap R C).app A ≫
            closedSectionsLift C (isSupportedIn_cutClosed C A) (𝟙 _)
          naturality := fun A B f ↦ by
            rw [← cancel_mono ((closedSectionsι R C).app _)]
            simpa using (cutClosedMap R C).naturality f }
      counit :=
        { app := fun F ↦ inv ((cutClosedMap R C).app ((closedSections R C).obj F)) ≫
            (closedSectionsι R C).app F
          naturality := fun F G f ↦ by
            rw [← cancel_epi ((cutClosedMap R C).app _)]
            have h := (cutClosedMap R C).naturality ((closedSections R C).map f)
            simp only [Functor.id_map] at h
            simp [← reassoc_of% h] }
      left_triangle := by
        ext1; funext A
        have := epi_cutClosedMap_app C A
        let l := closedSectionsLift C (isSupportedIn_cutClosed C A) (𝟙 _)
        have h : (cutClosedMap R C).app A ≫ (cutClosed R C).map ((cutClosedMap R C).app A ≫ l) =
            ((cutClosedMap R C).app A ≫ l) ≫
              (cutClosedMap R C).app ((closedSections R C).obj ((cutClosed R C).obj A)) :=
          ((cutClosedMap R C).naturality _).symm
        rw [← cancel_epi ((cutClosedMap R C).app A)]
        dsimp
        rw [Category.id_comp, reassoc_of% h]
        simp [l]
      right_triangle := by
        ext1; funext F
        have h := (closedSectionsι R C).naturality
          (inv ((cutClosedMap R C).app ((closedSections R C).obj F)) ≫ (closedSectionsι R C).app F)
        rw [← cancel_mono ((closedSectionsι R C).app F)]
        dsimp at h ⊢
        simp only [Category.assoc, Category.id_comp, h]
        simp }

/-! ### The derived functor -/

variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

variable (R) in
/-- The derived functor of sections supported in a closed subset: the push-forward of the
exceptional inverse image. -/
abbrev supportPlus (C : Closeds X) : DPlus R X ⥤ DPlus R X :=
  (closedSections R C).rightDerivedFunctorPlus

/-- The derived functor of sections supported in a closed subset is right adjoint to restriction
followed by push-forward. -/
def supportPlusAdjunction (C : Closeds X) : cutClosedPlus R C ⊣ supportPlus R C :=
  (closedSectionsAdjunction C).derivedPlus

variable (R) in
/-- The map from the derived sections supported in a closed subset to the identity. -/
def supportPlusMap (C : Closeds X) : supportPlus R C ⟶ 𝟭 (DPlus R X) :=
  conjugateEquiv (supportPlusAdjunction C) Adjunction.id (cutClosedPlusMap R C)

end StatementNotions.WebsterWilliamson
