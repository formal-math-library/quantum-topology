import Canon.Lemmas.MicrolocalSheaf.Derived.BaseChange
import Canon.Lemmas.MicrolocalSheaf.Derived.ImageIdentities
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Basic

/-!
# Direct images along projections with supports bounded in the fibre

For the projection `V × Y ⟶ Y` and objects with stalks in `B × Y`, `B` compact, the direct image
commutes with inverse images; so its stalks only depend on the stalks over the point, and it
commutes with cuts.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology

noncomputable section

namespace TopCat.Sheaf.Microlocal

variable (V : Type u) [TopologicalSpace V] {R : Type u} [Ring R] {Y Y' : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- The projection `V × Y ⟶ Y`. -/
def fibreProj (Y : TopCat.{u}) : TopCat.of (V × Y) ⟶ Y :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

/-- The map `V × Y' ⟶ V × Y` over a map of bases. -/
def fibreMap (g : Y' ⟶ Y) : TopCat.of (V × Y') ⟶ TopCat.of (V × Y) :=
  TopCat.ofHom ⟨Prod.map id g, continuous_id.prodMap g.hom.continuous⟩

/-- The projections and the maps of bases form a square. -/
theorem fibreProj_comp (g : Y' ⟶ Y) :
    fibreProj V Y' ≫ g = fibreMap V g ≫ fibreProj V Y := rfl

variable {V} [T2Space V] {B : Set V}

/-- The stalks of `G` lie over the compact part `B` of the fibre. -/
abbrev HasFibreSupport (B : Set V) (G : DPlus R (TopCat.of (V × Y))) : Prop :=
  HasStalksInPlus (Prod.fst ⁻¹' B) G

omit [T2Space V] in
/-- The cohomology sheaves of an object with stalks in a set have zero stalks outside it. -/
theorem HasStalksInPlus.isZero_stalk_homology {X : TopCat.{u}} {S : Set X} {G : DPlus R X}
    (hG : HasStalksInPlus S G) (n : ℤ) {x : X} (hx : x ∉ S) :
    IsZero ((moduleStalk R x).obj ((DerivedCategory.Plus.homologyFunctor _ n).obj G)) :=
  (Functor.map_isZero (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n) (hG x hx)).of_iso
    (((moduleStalk R x).mapDerivedHomologyIso n).app G.obj).symm

/-- Base change along a projection with supports bounded in the fibre. -/
theorem isIso_fibreBaseChange [T2Space Y] [T2Space Y'] (hB : IsCompact B) (g : Y' ⟶ Y)
    {G : DPlus R (TopCat.of (V × Y))} (hG : HasFibreSupport B G) :
    IsIso ((baseChange R (fibreProj_comp V g)).app G) := by
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB
  have closed (W : TopCat.{u}) :
      IsClosedMap (((Prod.fst : V × W → V) ⁻¹' B).domRestrict (Prod.snd : V × W → W)) :=
    let e : ((Prod.fst : V × W → V) ⁻¹' B : Set (V × W)) ≃ₜ B × W :=
      { toFun := fun z ↦ (⟨z.1.1, z.2⟩, z.1.2)
        invFun := fun z ↦ ⟨(z.1.1, z.2), z.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    ((isClosedMap_snd_of_compactSpace (X := B) (Y := W)).comp e.isClosedMap :)
  refine isIso_baseChange_app (S := Prod.fst ⁻¹' B) (fibreProj_comp V g) G
    (hB.isClosed.preimage continuous_fst) (fun n z hz ↦ hG.isZero_stalk_homology n hz) (closed Y)
    (closed Y') (fun y' ↦ ?_) (fun y' ↦ ?_) fun y' ↦ ?_
  · exact (hB.prod (isCompact_singleton (x := y'))).of_isClosed_subset
      ((isClosed_singleton.preimage continuous_snd).inter (hB.isClosed.preimage continuous_fst))
      fun z hz ↦ ⟨hz.2, hz.1⟩
  · intro a ha b hb h
    have h' : (Prod.map id g a : V × Y) = Prod.map id g b := h
    have h₁ := congrArg Prod.fst h'
    exact Prod.ext h₁ (ha.1.trans hb.1.symm)
  · intro z hz
    exact ⟨(z.1, y'), ⟨rfl, hz.2⟩, Prod.ext rfl hz.1.symm⟩

omit [T2Space V] in
/-- The inverse image over a map of bases keeps the fibre support. -/
theorem HasFibreSupport.inverseImage {G : DPlus R (TopCat.of (V × Y))} (hG : HasFibreSupport B G)
    (g : Y' ⟶ Y) : HasFibreSupport B ((inverseImagePlus R (fibreMap V g)).obj G) :=
  HasStalksInPlus.inverseImage hG (fibreMap V g)

/-- Base change along a projection, as a natural isomorphism after a functor with supports bounded
in the fibre. -/
def fibreBaseChangeIso [T2Space Y] [T2Space Y'] (hB : IsCompact B) (g : Y' ⟶ Y) {C : Type*}
    [Category* C] (F : C ⥤ DPlus R (TopCat.of (V × Y))) (hF : ∀ c, HasFibreSupport B (F.obj c)) :
    (F ⋙ directImagePlus R (fibreProj V Y)) ⋙ inverseImagePlus R g ≅
      F ⋙ inverseImagePlus R (fibreMap V g) ⋙ directImagePlus R (fibreProj V Y') :=
  haveI (c : C) : IsIso ((Functor.whiskerLeft F (baseChange R (fibreProj_comp V g))).app c) :=
    isIso_fibreBaseChange hB g (hF c)
  Functor.associator _ _ _ ≪≫ @asIso _ _ _ _ (Functor.whiskerLeft F (baseChange R (fibreProj_comp V g)))
    (NatIso.isIso_of_isIso_app _)

/-- The inclusion of a point. -/
def pointMap (y : Y) : TopCat.of PUnit.{u + 1} ⟶ Y :=
  TopCat.ofHom ⟨fun _ ↦ y, continuous_const⟩

/-- The stalk at a point is the stalk of the inverse image to the point. -/
def pointStalkIso (y : Y) :
    inverseImagePlus R (pointMap y) ⋙ stalkPlus R (X := TopCat.of PUnit.{u + 1}) PUnit.unit ≅
      stalkPlus R y :=
  inverseImageStalkPlusIso (pointMap y) _

/-- A direct image is invertible on the stalk at a point over which the map is invertible on
stalks. -/
theorem isIso_stalk_fibreDirectImage [T2Space Y] (hB : IsCompact B)
    {G G' : DPlus R (TopCat.of (V × Y))} (hG : HasFibreSupport B G) (hG' : HasFibreSupport B G')
    (f : G ⟶ G') {y : Y} (hf : ∀ v, IsIso ((stalkPlus R (v, y)).map f)) :
    IsIso ((stalkPlus R y).map ((directImagePlus R (fibreProj V Y)).map f)) := by
  let g := pointMap y
  have := isIso_fibreBaseChange (R := R) hB g hG
  have := isIso_fibreBaseChange (R := R) hB g hG'
  have h₁ : IsIso ((inverseImagePlus R (fibreMap V g)).map f) :=
    (isIso_iff_stalkPlus _).2 fun z ↦
      (NatIso.isIso_map_iff (inverseImageStalkPlusIso (R := R) (fibreMap V g) z) f).2
        (hf z.1)
  have h₂ : IsIso ((inverseImagePlus R g).map ((directImagePlus R (fibreProj V Y)).map f) ≫
      (baseChange R (fibreProj_comp V g)).app G') := by
    have hn := (baseChange R (fibreProj_comp V g)).naturality f
    dsimp at hn
    rw [hn]
    infer_instance
  have h₃ : IsIso ((inverseImagePlus R g).map ((directImagePlus R (fibreProj V Y)).map f)) :=
    IsIso.of_isIso_comp_right _ ((baseChange R (fibreProj_comp V g)).app G')
  have h₄ : IsIso ((stalkPlus R (X := TopCat.of PUnit.{u + 1}) PUnit.unit).map
      ((inverseImagePlus R g).map ((directImagePlus R (fibreProj V Y)).map f))) := inferInstance
  exact (NatIso.isIso_map_iff (pointStalkIso (R := R) y) _).1 h₄

/-- A direct image has zero stalk at a point over which the object has zero stalks. -/
theorem isZero_stalk_fibreDirectImage [T2Space Y] (hB : IsCompact B)
    {G : DPlus R (TopCat.of (V × Y))} (hG : HasFibreSupport B G) {y : Y}
    (h : ∀ v, IsZero ((stalkPlus R (v, y)).obj G)) :
    IsZero ((stalkPlus R y).obj ((directImagePlus R (fibreProj V Y)).obj G)) := by
  let g := pointMap y
  have := isIso_fibreBaseChange (R := R) hB g hG
  have hz : IsZero ((inverseImagePlus R (fibreMap V g)).obj G) :=
    (isZero_iff_stalkPlus _).2 fun z ↦
      (h z.1).of_iso ((inverseImageStalkPlusIso (R := R) (fibreMap V g) z).app G)
  have hz' : IsZero ((inverseImagePlus R g).obj ((directImagePlus R (fibreProj V Y)).obj G)) :=
    (Functor.map_isZero (directImagePlus R (fibreProj V (TopCat.of PUnit.{u + 1}))) hz).of_iso
      (asIso ((baseChange R (fibreProj_comp V g)).app G))
  exact (Functor.map_isZero (stalkPlus R (X := TopCat.of PUnit.{u + 1}) PUnit.unit) hz').of_iso
    ((pointStalkIso (R := R) y).symm.app ((directImagePlus R (fibreProj V Y)).obj G))

omit [T2Space V] in
/-- A closed cut keeps the fibre support. -/
theorem HasFibreSupport.cutClosed {G : DPlus R (TopCat.of (V × Y))} (hG : HasFibreSupport B G)
    (C : Closeds (TopCat.of (V × Y))) : HasFibreSupport B ((cutClosedPlus R C).obj G) := by
  intro z hz
  by_cases hC : z ∈ C
  · have := isIso_stalk_cutClosedPlusMap C hC G
    exact (hG z hz).of_iso (asIso ((stalkPlus R z).map ((cutClosedPlusMap R C).app G))).symm
  · exact hasStalksIn_cutClosedPlus C G z hC

omit [T2Space V] in
/-- An open cut keeps the fibre support. -/
theorem HasFibreSupport.cutOpen {G : DPlus R (TopCat.of (V × Y))} (hG : HasFibreSupport B G)
    (U : Opens (TopCat.of (V × Y))) : HasFibreSupport B ((cutOpenPlus R U).obj G) := by
  intro z hz
  by_cases hU : z ∈ U
  · have := isIso_stalk_cutOpenPlusMap U hU G
    exact (hG z hz).of_iso (asIso ((stalkPlus R z).map ((cutOpenPlusMap R U).app G)))
  · exact hasStalksIn_cutOpenPlus U G z hU

/-- The map to the closed cut over a closed subset of the base gives a map on direct images,
invertible on the stalks in the subset. -/
theorem isIso_stalk_fibreCutClosed [T2Space Y] (hB : IsCompact B) (C : Closeds Y) {y : Y}
    (hy : y ∈ C) {G : DPlus R (TopCat.of (V × Y))} (hG : HasFibreSupport B G) :
    IsIso ((stalkPlus R y).map ((directImagePlus R (fibreProj V Y)).map
      ((cutClosedPlusMap R (C.preimage (fibreProj V Y).hom.continuous)).app G))) :=
  isIso_stalk_fibreDirectImage hB (G := G) hG (hG.cutClosed _) _
    fun v ↦ isIso_stalk_cutClosedPlusMap (x := (v, y))
      (C.preimage (fibreProj V Y).hom.continuous) hy G

/-- The map from the open cut over an open subset of the base gives a map on direct images,
invertible on the stalks in the subset. -/
theorem isIso_stalk_fibreCutOpen [T2Space Y] (hB : IsCompact B) (U : Opens Y) {y : Y}
    (hy : y ∈ U) {G : DPlus R (TopCat.of (V × Y))} (hG : HasFibreSupport B G) :
    IsIso ((stalkPlus R y).map ((directImagePlus R (fibreProj V Y)).map
      ((cutOpenPlusMap R ((Opens.map (fibreProj V Y)).obj U)).app G))) :=
  isIso_stalk_fibreDirectImage hB (G' := G) (hG.cutOpen _) hG _
    fun v ↦ isIso_stalk_cutOpenPlusMap (x := (v, y)) ((Opens.map (fibreProj V Y)).obj U) hy G

/-- The direct image of a closed cut over a closed subset of the base has stalks there. -/
theorem hasStalksIn_fibreCutClosed [T2Space Y] (hB : IsCompact B) (C : Closeds Y)
    {G : DPlus R (TopCat.of (V × Y))} (hG : HasFibreSupport B G) :
    HasStalksInPlus (C : Set Y) ((directImagePlus R (fibreProj V Y)).obj
      ((cutClosedPlus R (C.preimage (fibreProj V Y).hom.continuous)).obj G)) :=
  fun y hy ↦ isZero_stalk_fibreDirectImage hB (hG.cutClosed _)
    fun v ↦ hasStalksIn_cutClosedPlus _ G (v, y) hy

/-- The direct image of an open cut over an open subset of the base has stalks there. -/
theorem hasStalksIn_fibreCutOpen [T2Space Y] (hB : IsCompact B) (U : Opens Y)
    {G : DPlus R (TopCat.of (V × Y))} (hG : HasFibreSupport B G) :
    HasStalksInPlus (U : Set Y) ((directImagePlus R (fibreProj V Y)).obj
      ((cutOpenPlus R ((Opens.map (fibreProj V Y)).obj U)).obj G)) :=
  fun y hy ↦ isZero_stalk_fibreDirectImage hB (hG.cutOpen _)
    fun v ↦ hasStalksIn_cutOpenPlus _ G (v, y) hy

/-- A closed cut on the base is the direct image of the closed cut over it. -/
def fibreCutClosedIso [T2Space Y] (hB : IsCompact B) (C : Closeds Y) {D : Type*} [Category* D]
    (F : D ⥤ DPlus R (TopCat.of (V × Y))) (hF : ∀ d, HasFibreSupport B (F.obj d)) :
    (F ⋙ directImagePlus R (fibreProj V Y)) ⋙ cutClosedPlus R C ≅
      (F ⋙ cutClosedPlus R (C.preimage (fibreProj V Y).hom.continuous)) ⋙
        directImagePlus R (fibreProj V Y) :=
  cutClosedPlusIsoOfStalk (S := (F ⋙ cutClosedPlus R (C.preimage (fibreProj V Y).hom.continuous)) ⋙
      directImagePlus R (fibreProj V Y)) (T := F ⋙ directImagePlus R (fibreProj V Y)) C
    { app := fun d ↦ (directImagePlus R (fibreProj V Y)).map
        ((cutClosedPlusMap R (C.preimage (fibreProj V Y).hom.continuous)).app (F.obj d))
      naturality := fun _ _ g ↦ by
        dsimp
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg _ ((cutClosedPlusMap R _).naturality (F.map g)) }
    (fun d ↦ hasStalksIn_fibreCutClosed hB C (hF d))
    (fun d _ hy ↦ isIso_stalk_fibreCutClosed hB C hy (hF d))

/-- An open cut on the base is the direct image of the open cut over it. -/
def fibreCutOpenIso [T2Space Y] (hB : IsCompact B) (U : Opens Y) {D : Type*} [Category* D]
    (F : D ⥤ DPlus R (TopCat.of (V × Y))) (hF : ∀ d, HasFibreSupport B (F.obj d)) :
    (F ⋙ directImagePlus R (fibreProj V Y)) ⋙ cutOpenPlus R U ≅
      (F ⋙ cutOpenPlus R ((Opens.map (fibreProj V Y)).obj U)) ⋙
        directImagePlus R (fibreProj V Y) :=
  (cutOpenPlusIsoOfStalk (S := (F ⋙ cutOpenPlus R ((Opens.map (fibreProj V Y)).obj U)) ⋙
      directImagePlus R (fibreProj V Y)) (T := F ⋙ directImagePlus R (fibreProj V Y)) U
    { app := fun d ↦ (directImagePlus R (fibreProj V Y)).map
        ((cutOpenPlusMap R ((Opens.map (fibreProj V Y)).obj U)).app (F.obj d))
      naturality := fun _ _ g ↦ by
        dsimp
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg _ ((cutOpenPlusMap R _).naturality (F.map g)) }
    (fun d ↦ hasStalksIn_fibreCutOpen hB U (hF d))
    (fun d _ hy ↦ isIso_stalk_fibreCutOpen hB U hy (hF d))).symm

end TopCat.Sheaf.Microlocal
