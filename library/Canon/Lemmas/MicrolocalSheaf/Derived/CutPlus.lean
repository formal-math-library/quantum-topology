import Canon.Lemmas.MicrolocalSheaf.Derived.Cut
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus

/-!
# Cuts on bounded below derived categories of sheaves

The open and closed cuts on bounded below derived categories commute with inverse images and with
each other and compose by intersection; the cut to an open subset, to a larger closed trace and to
the difference form natural triangles.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Topology Pretriangulated

noncomputable section

namespace TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X Y : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

variable (R) in
/-- The bounded below derived category of sheaves of modules on a space. -/
abbrev DPlus (X : TopCat.{u}) := DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) X)

variable (R) in
/-- The open cut on the bounded below derived category. -/
abbrev cutOpenPlus (U : Opens X) : DPlus R X ⥤ DPlus R X := (cutOpen R U).mapDerivedPlus

variable (R) in
/-- The closed cut on the bounded below derived category. -/
abbrev cutClosedPlus (C : Closeds X) : DPlus R X ⥤ DPlus R X := (cutClosed R C).mapDerivedPlus

/-- An open cut commutes with inverse image. -/
def cutOpenPlusPullbackIso (f : X ⟶ Y) (U : Opens Y) :
    cutOpenPlus R U ⋙ inverseImagePlus R f ≅
      inverseImagePlus R f ⋙ cutOpenPlus R ((Opens.map f).obj U) :=
  Functor.mapDerivedPlusSquare _ _ _ _ (cutOpenPullbackIso f U)

/-- A closed cut commutes with inverse image. -/
def cutClosedPlusPullbackIso (f : X ⟶ Y) (C : Closeds Y) :
    cutClosedPlus R C ⋙ inverseImagePlus R f ≅
      inverseImagePlus R f ⋙ cutClosedPlus R (C.preimage f.hom.continuous) :=
  Functor.mapDerivedPlusSquare _ _ _ _ (cutClosedPullbackIso f C).symm

/-- Open and closed cuts commute. -/
def cutOpenClosedPlusIso (U : Opens X) (C : Closeds X) :
    cutOpenPlus R U ⋙ cutClosedPlus R C ≅ cutClosedPlus R C ⋙ cutOpenPlus R U :=
  Functor.mapDerivedPlusSquare _ _ _ _ (cutOpenClosedIso U C)

/-- Two open cuts compose to the cut by the intersection. -/
def cutOpenPlusCompIso (U V : Opens X) :
    cutOpenPlus R U ⋙ cutOpenPlus R V ≅ cutOpenPlus R (U ⊓ V) :=
  haveI : PreservesFiniteLimits (cutOpen R U ⋙ cutOpen R V) := comp_preservesFiniteLimits _ _
  haveI : PreservesFiniteColimits (cutOpen R U ⋙ cutOpen R V) := comp_preservesFiniteColimits _ _
  (Functor.mapDerivedPlusComp _ _).symm ≪≫ NatIso.mapDerivedPlus (cutOpenCompIso U V)

/-- Two closed cuts compose to the cut by the intersection. -/
def cutClosedPlusCompIso (C D : Closeds X) :
    cutClosedPlus R C ⋙ cutClosedPlus R D ≅ cutClosedPlus R (C ⊓ D) :=
  haveI : PreservesFiniteLimits (cutClosed R C ⋙ cutClosed R D) := comp_preservesFiniteLimits _ _
  haveI : PreservesFiniteColimits (cutClosed R C ⋙ cutClosed R D) :=
    comp_preservesFiniteColimits _ _
  (Functor.mapDerivedPlusComp _ _).symm ≪≫ NatIso.mapDerivedPlus (cutClosedCompIso C D).symm

variable {U : Opens X} {C : Closeds X} (h : ∀ x, x ∈ U ↔ x ∉ C)

/-- The connecting transformation of complementary cuts. -/
def cutConnecting :
    cutClosedPlus R C ⟶ cutOpenPlus R U ⋙ shiftFunctor (DPlus R X) (1 : ℤ) :=
  NatTrans.connectingPlus (cutOpenMap R U) (cutClosedMap R C)
    (fun G ↦ cutOpenMap_cutClosedMap_app (fun x hx ↦ (h x).1 hx) G)
    (cutShortComplex_shortExact h)

/-- The triangle of complementary cuts at an object. -/
abbrev cutTriangle (F : DPlus R X) : Triangle (DPlus R X) :=
  derivedPlusTriangle (cutOpenMap R U) (cutClosedMap R C)
    (fun G ↦ cutOpenMap_cutClosedMap_app (fun x hx ↦ (h x).1 hx) G)
    (cutShortComplex_shortExact h) F

/-- The triangle of complementary cuts is distinguished. -/
theorem cutTriangle_distinguished (F : DPlus R X) :
    cutTriangle h F ∈ distTriang (DPlus R X) :=
  derivedPlusTriangle_distinguished _ _ _ _ F

/-- A triangulated functor that kills an object turns the connecting map of complementary cuts at
it into an isomorphism. -/
theorem isIso_map_cutConnecting {D : Type*} [Category* D] [HasZeroObject D] [Preadditive D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (H : DPlus R X ⥤ D) [H.CommShift ℤ] [H.IsTriangulated] (F : DPlus R X)
    (h₀ : IsZero (H.obj ((Functor.mapDerivedPlus (𝟭 _)).obj F))) :
    IsIso (H.map ((cutConnecting h).app F)) := by
  have hT := H.map_distinguished _ (cutTriangle_distinguished h F)
  have hz : IsIso (H.mapTriangle.obj (cutTriangle h F)).mor₃ :=
    (Triangle.isZero₂_iff_isIso₃ _ hT).1 h₀
  have e : H.map ((cutConnecting h).app F) = (H.mapTriangle.obj (cutTriangle h F)).mor₃ ≫
      (H.commShiftIso (1 : ℤ)).inv.app _ := by
    change H.map ((cutConnecting h).app F) = (H.map ((cutConnecting h).app F) ≫
      (H.commShiftIso (1 : ℤ)).hom.app _) ≫ (H.commShiftIso (1 : ℤ)).inv.app _
    rw [Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  rw [e]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hz ((H.commShiftIso (1 : ℤ)).symm.app _).isIso_hom

end TopCat.Sheaf.Microlocal
