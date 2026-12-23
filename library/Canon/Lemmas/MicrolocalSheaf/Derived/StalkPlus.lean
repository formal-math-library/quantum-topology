import Canon.Lemmas.MicrolocalSheaf.Assembly.DerivedStalk
import Canon.Lemmas.MicrolocalSheaf.Derived.CutPlus

/-!
# Stalks and supports on bounded below derived categories

Being zero or invertible in the bounded below derived category of sheaves is checked on derived
stalks. The cuts come with natural maps to and from the identity, invertible on the stalks of the
subset, so that an object whose stalks lie in the subset is its own cut.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology

noncomputable section

namespace CategoryTheory

variable (A : Type*) [Category* A] [Abelian A] [HasDerivedCategory A]

/-- The identity functor induces the identity of the bounded below derived category. -/
def Functor.mapDerivedPlusId : (𝟭 A).mapDerivedPlus ≅ 𝟭 (DerivedCategory.Plus A) :=
  (DerivedCategory.TStructure.t.plus.fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft DerivedCategory.Plus.ι Functor.mapDerivedId ≪≫
      Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm)

end CategoryTheory

namespace TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X Y : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

variable (R) in
/-- The derived stalk of a bounded below object. -/
abbrev stalkPlus (x : X) : DPlus R X ⥤ DerivedCategory (ModuleCat.{u} R) :=
  DerivedCategory.Plus.ι ⋙ derivedStalk R x

/-- The derived stalk of an inverse image. -/
def inverseImageStalkPlusIso (f : X ⟶ Y) (x : X) :
    inverseImagePlus R f ⋙ stalkPlus R x ≅ stalkPlus R (f x) :=
  Functor.isoWhiskerLeft DerivedCategory.Plus.ι (derivedPullbackStalkIso f x)

/-- A bounded below object is zero when its derived stalks are. -/
theorem isZero_iff_stalkPlus (F : DPlus R X) : IsZero F ↔ ∀ x, IsZero ((stalkPlus R x).obj F) := by
  refine ⟨fun h x ↦ Functor.map_isZero _ h, fun h ↦ ?_⟩
  exact IsZero.of_full_of_faithful_of_isZero DerivedCategory.Plus.ι F
    ((isZero_iff_derivedStalk _).2 h)

/-- A morphism of bounded below objects is invertible when it is so on derived stalks. -/
theorem isIso_iff_stalkPlus {F G : DPlus R X} (f : F ⟶ G) :
    IsIso f ↔ ∀ x, IsIso ((stalkPlus R x).map f) := by
  refine ⟨fun _ x ↦ inferInstance, fun h ↦ ?_⟩
  have : IsIso (DerivedCategory.Plus.ι.map f) := (isIso_iff_derivedStalk _).2 h
  exact isIso_of_fully_faithful DerivedCategory.Plus.ι f

/-- The stalks of a bounded below object vanish outside a set. -/
abbrev HasStalksInPlus (S : Set X) (F : DPlus R X) : Prop :=
  HasStalksIn S (DerivedCategory.Plus.ι.obj F)

/-- An inverse image has stalks in the preimage. -/
theorem HasStalksInPlus.inverseImage {S : Set Y} {F : DPlus R Y} (h : HasStalksInPlus S F)
    (f : X ⟶ Y) : HasStalksInPlus (f ⁻¹' S) ((inverseImagePlus R f).obj F) :=
  HasStalksIn.derivedPullback h f

/-- An open cut has stalks in the open subset. -/
theorem hasStalksIn_cutOpenPlus (U : Opens X) (F : DPlus R X) :
    HasStalksInPlus (U : Set X) ((cutOpenPlus R U).obj F) :=
  fun x hx ↦ isZero_mapDerived_obj (moduleStalk R x)
    (fun G ↦ isSupportedIn_cutOpen U G x hx) F.obj

/-- A closed cut has stalks in the closed subset. -/
theorem hasStalksIn_cutClosedPlus (C : Closeds X) (F : DPlus R X) :
    HasStalksInPlus (C : Set X) ((cutClosedPlus R C).obj F) :=
  fun x hx ↦ isZero_mapDerived_obj (moduleStalk R x)
    (fun G ↦ isSupportedIn_cutClosed C G x hx) F.obj

variable (R) in
/-- The map from the open cut to the identity. -/
def cutOpenPlusMap (U : Opens X) : cutOpenPlus R U ⟶ 𝟭 (DPlus R X) :=
  NatTrans.mapDerivedPlus (cutOpenMap R U) ≫ (Functor.mapDerivedPlusId _).hom

variable (R) in
/-- The map from the identity to the closed cut. -/
def cutClosedPlusMap (C : Closeds X) : 𝟭 (DPlus R X) ⟶ cutClosedPlus R C :=
  (Functor.mapDerivedPlusId _).inv ≫ NatTrans.mapDerivedPlus (cutClosedMap R C)

/-- On the open subset, the map from the open cut is invertible on stalks. -/
theorem isIso_stalk_cutOpenPlusMap (U : Opens X) {x : X} (hx : x ∈ U) (F : DPlus R X) :
    IsIso ((stalkPlus R x).map ((cutOpenPlusMap R U).app F)) := by
  have : IsIso ((stalkPlus R x).map ((NatTrans.mapDerivedPlus (cutOpenMap R U)).app F)) := by
    change IsIso ((derivedStalk R x).map (DerivedCategory.Plus.ι.map _))
    rw [NatTrans.ι_map_mapDerivedPlus_app]
    exact isIso_map_mapDerived (moduleStalk R x) _ (fun G ↦ isIso_stalk_cutOpenMap U hx G) F.obj
  rw [cutOpenPlusMap, NatTrans.comp_app, Functor.map_comp]
  infer_instance

/-- On the closed subset, the map to the closed cut is invertible on stalks. -/
theorem isIso_stalk_cutClosedPlusMap (C : Closeds X) {x : X} (hx : x ∈ C) (F : DPlus R X) :
    IsIso ((stalkPlus R x).map ((cutClosedPlusMap R C).app F)) := by
  have : IsIso ((stalkPlus R x).map ((NatTrans.mapDerivedPlus (cutClosedMap R C)).app F)) := by
    change IsIso ((derivedStalk R x).map (DerivedCategory.Plus.ι.map _))
    rw [NatTrans.ι_map_mapDerivedPlus_app]
    exact isIso_map_mapDerived (moduleStalk R x) _ (fun G ↦ isIso_stalk_cutClosedMap C hx G) F.obj
  rw [cutClosedPlusMap, NatTrans.comp_app, Functor.map_comp]
  infer_instance

/-- An object with stalks in an open subset is its own open cut. -/
theorem isIso_cutOpenPlusMap (U : Opens X) {F : DPlus R X}
    (h : HasStalksInPlus (U : Set X) F) : IsIso ((cutOpenPlusMap R U).app F) :=
  (isIso_iff_stalkPlus _).2 fun x ↦ by
    by_cases hx : x ∈ U
    · exact isIso_stalk_cutOpenPlusMap U hx F
    · exact ⟨0, IsZero.eq_of_src (hasStalksIn_cutOpenPlus U F x hx) _ _,
        IsZero.eq_of_src (h x hx) _ _⟩

/-- An object with stalks in a closed subset is its own closed cut. -/
theorem isIso_cutClosedPlusMap (C : Closeds X) {F : DPlus R X}
    (h : HasStalksInPlus (C : Set X) F) : IsIso ((cutClosedPlusMap R C).app F) :=
  (isIso_iff_stalkPlus _).2 fun x ↦ by
    by_cases hx : x ∈ C
    · exact isIso_stalk_cutClosedPlusMap C hx F
    · exact ⟨0, IsZero.eq_of_src (h x hx) _ _,
        IsZero.eq_of_src (hasStalksIn_cutClosedPlus C F x hx) _ _⟩

/-- A map invertible on the stalks in a closed subset becomes invertible after the closed cut. -/
theorem isIso_cutClosedPlus_map (C : Closeds X) {H G : DPlus R X} (φ : G ⟶ H)
    (hφ : ∀ x ∈ C, IsIso ((stalkPlus R x).map φ)) : IsIso ((cutClosedPlus R C).map φ) :=
  (isIso_iff_stalkPlus _).2 fun x ↦ by
    by_cases hx : x ∈ C
    · have := hφ x hx
      have := isIso_stalk_cutClosedPlusMap C hx H
      have := isIso_stalk_cutClosedPlusMap C hx G
      have : IsIso ((stalkPlus R x).map ((cutClosedPlusMap R C).app G) ≫
          (stalkPlus R x).map ((cutClosedPlus R C).map φ)) := by
        rw [← Functor.map_comp, ← (cutClosedPlusMap R C).naturality φ, Functor.map_comp]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ (hφ x hx) (isIso_stalk_cutClosedPlusMap C hx H)
      exact IsIso.of_isIso_comp_left ((stalkPlus R x).map ((cutClosedPlusMap R C).app G)) _
    · exact ⟨0, IsZero.eq_of_src (hasStalksIn_cutClosedPlus C G x hx) _ _,
        IsZero.eq_of_src (hasStalksIn_cutClosedPlus C H x hx) _ _⟩

/-- A map invertible on the stalks in an open subset becomes invertible after the open cut. -/
theorem isIso_cutOpenPlus_map (U : Opens X) {H G : DPlus R X} (φ : H ⟶ G)
    (hφ : ∀ x ∈ U, IsIso ((stalkPlus R x).map φ)) : IsIso ((cutOpenPlus R U).map φ) :=
  (isIso_iff_stalkPlus _).2 fun x ↦ by
    by_cases hx : x ∈ U
    · have := hφ x hx
      have := isIso_stalk_cutOpenPlusMap U hx H
      have := isIso_stalk_cutOpenPlusMap U hx G
      have : IsIso ((stalkPlus R x).map ((cutOpenPlus R U).map φ) ≫
          (stalkPlus R x).map ((cutOpenPlusMap R U).app G)) := by
        rw [← Functor.map_comp, (cutOpenPlusMap R U).naturality φ, Functor.map_comp]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_stalk_cutOpenPlusMap U hx H) (hφ x hx)
      exact IsIso.of_isIso_comp_right _ ((stalkPlus R x).map ((cutOpenPlusMap R U).app G))
    · exact ⟨0, IsZero.eq_of_src (hasStalksIn_cutOpenPlus U H x hx) _ _,
        IsZero.eq_of_src (hasStalksIn_cutOpenPlus U G x hx) _ _⟩

/-- A functor with stalks in a closed subset, receiving from `T` a map invertible on the stalks
there, is the closed cut of `T`. -/
def cutClosedPlusIsoOfStalk (C : Closeds X) {D : Type*} [Category* D] {S T : D ⥤ DPlus R X}
    (α : T ⟶ S) (hS : ∀ d, HasStalksInPlus (C : Set X) (S.obj d))
    (hα : ∀ d, ∀ x ∈ C, IsIso ((stalkPlus R x).map (α.app d))) :
    T ⋙ cutClosedPlus R C ≅ S :=
  haveI : IsIso (Functor.whiskerRight α (cutClosedPlus R C)) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun d ↦ isIso_cutClosedPlus_map C (α.app d) (hα d)
  haveI : IsIso (Functor.whiskerLeft S (cutClosedPlusMap R C)) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun d ↦ isIso_cutClosedPlusMap C (hS d)
  asIso (Functor.whiskerRight α (cutClosedPlus R C)) ≪≫
    (asIso (Functor.whiskerLeft S (cutClosedPlusMap R C))).symm ≪≫ Functor.rightUnitor S

/-- A functor with stalks in an open subset, mapping to `T` invertibly on the stalks there, is
the open cut of `T`. -/
def cutOpenPlusIsoOfStalk (U : Opens X) {D : Type*} [Category* D] {S T : D ⥤ DPlus R X}
    (α : S ⟶ T) (hS : ∀ d, HasStalksInPlus (U : Set X) (S.obj d))
    (hα : ∀ d, ∀ x ∈ U, IsIso ((stalkPlus R x).map (α.app d))) :
    S ≅ T ⋙ cutOpenPlus R U :=
  haveI : IsIso (Functor.whiskerRight α (cutOpenPlus R U)) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun d ↦ isIso_cutOpenPlus_map U (α.app d) (hα d)
  haveI : IsIso (Functor.whiskerLeft S (cutOpenPlusMap R U)) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun d ↦ isIso_cutOpenPlusMap U (hS d)
  (Functor.rightUnitor S).symm ≪≫ (asIso (Functor.whiskerLeft S (cutOpenPlusMap R U))).symm ≪≫
    asIso (Functor.whiskerRight α (cutOpenPlus R U))

end TopCat.Sheaf.Microlocal
