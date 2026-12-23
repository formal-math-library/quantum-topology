import Canon.Lemmas.MicrolocalSheaf.Strata.ConstantSheaves
import Canon.Lemmas.MicrolocalSheaf.Strata.Sheaves
import Mathlib.Topology.LocalAtTarget

/-!
# Inverse images of sheaves that are locally constant along a subset

## Main results

* `MicrolocalSheaf.IsLocallyConstantOn.pullback`: inverse images are locally constant along
  preimages.
* `MicrolocalSheaf.isLocallyConstantOn_of_forall_exists`: local constancy along a subset can be seen
  on an open cover.
-/

universe u

open CategoryTheory Set TopologicalSpace TopCat.Sheaf TopCat.Sheaf.Microlocal Topology

noncomputable section

namespace MicrolocalSheaf

variable {k : Type u} [Field k] {X Y Z : TopCat.{u}}

/-- A sheaf is locally constant if it is constant on a neighbourhood of each point. -/
theorem isLocallyConstant_iff {F : TopCat.Sheaf (ModuleCat.{u} k) X} :
    F.IsLocallyConstant ↔ ∀ x : X, ∃ U : Opens X, x ∈ U ∧
      ((pullback (ModuleCat.{u} k) U.inclusion').obj F).IsConstant (Opens.grothendieckTopology U) :=
  forall_congr' fun _ ↦ exists_congr fun U ↦ and_congr_right fun _ ↦
    let e := (U.isOpenEmbedding.sheafPullbackIso (ModuleCat.{u} k)).app F
    ⟨fun h ↦ isConstant_of_iso h e.symm, fun h ↦ isConstant_of_iso h e⟩

/-- An inverse image of a locally constant sheaf is locally constant. -/
theorem isLocallyConstant_pullback (f : X ⟶ Y) {F : TopCat.Sheaf (ModuleCat.{u} k) Y}
    (h : F.IsLocallyConstant) : ((pullback (ModuleCat.{u} k) f).obj F).IsLocallyConstant := by
  refine isLocallyConstant_iff.2 fun x ↦ ?_
  obtain ⟨U, hx, hU⟩ := isLocallyConstant_iff.1 h (f x)
  let g : TopCat.of ((Opens.map f).obj U) ⟶ TopCat.of U :=
    TopCat.ofHom ⟨fun y ↦ ⟨f y, y.2⟩, by fun_prop⟩
  exact ⟨(Opens.map f).obj U, hx, isConstant_of_iso
    (isConstant_pullback_of_comp g (h := ((Opens.map f).obj U).inclusion' ≫ f) rfl hU)
      ((pullbackCompIso k _ f).symm.app F)⟩

/-- A sheaf is locally constant if its inverse images to an open cover are. -/
theorem isLocallyConstant_of_forall_exists {F : TopCat.Sheaf (ModuleCat.{u} k) X}
    (h : ∀ x, ∃ (Y : TopCat.{u}) (g : Y ⟶ X), IsOpenEmbedding g ∧ x ∈ range g ∧
      ((pullback (ModuleCat.{u} k) g).obj F).IsLocallyConstant) : F.IsLocallyConstant := by
  refine isLocallyConstant_iff.2 fun x ↦ ?_
  obtain ⟨Y, g, hg, ⟨y, rfl⟩, hF⟩ := h x
  obtain ⟨V, hy, hV⟩ := isLocallyConstant_iff.1 hF y
  have hi : IsOpenEmbedding (V.inclusion' ≫ g) := hg.comp V.isOpenEmbedding
  let e := hi.isEmbedding.toHomeomorph
  let f : TopCat.of (range (V.inclusion' ≫ g)) ⟶ TopCat.of V :=
    TopCat.ofHom ⟨e.symm, e.symm.continuous⟩
  refine ⟨⟨_, hi.isOpen_range⟩, ⟨⟨y, hy⟩, rfl⟩, isConstant_pullback_of_comp f ?_
    (isConstant_of_iso hV ((pullbackCompIso k _ g).app F))⟩
  ext u
  exact congrArg Subtype.val (e.apply_symm_apply u)

variable {S : Set X} {F : TopCat.Sheaf (ModuleCat.{u} k) X}

/-- A map between the preimage of a subset and the subset. -/
private def preimageMap (S : Set X) (g : Y ⟶ X) : TopCat.of (g ⁻¹' S) ⟶ TopCat.of S :=
  TopCat.ofHom ⟨S.restrictPreimage g, g.hom.continuous.restrictPreimage⟩

/-- The inverse image to the preimage of a subset, in two ways. -/
private def pullbackPreimageIso (S : Set X) (F : TopCat.Sheaf (ModuleCat.{u} k) X) (g : Y ⟶ X) :
    (pullback (ModuleCat.{u} k) (subspaceInclusion (g ⁻¹' S))).obj
        ((pullback (ModuleCat.{u} k) g).obj F) ≅
      (pullback (ModuleCat.{u} k) (preimageMap S g)).obj
        ((pullback (ModuleCat.{u} k) (subspaceInclusion S)).obj F) :=
  (pullbackCompIso k (subspaceInclusion (g ⁻¹' S)) g).app F ≪≫
    (pullbackCompIso k (preimageMap S g) (subspaceInclusion S)).symm.app F

/-- An inverse image of a sheaf that is locally constant along a subset is locally constant along
its preimage. -/
theorem IsLocallyConstantOn.pullback (h : IsLocallyConstantOn S F) (g : Y ⟶ X) :
    IsLocallyConstantOn (g ⁻¹' S) ((TopCat.Sheaf.pullback (ModuleCat.{u} k) g).obj F) :=
  (locallyConstant _ k).prop_of_iso (pullbackPreimageIso S F g).symm
    (isLocallyConstant_pullback _ h)

/-- A sheaf is locally constant along a subset if its inverse images to an open cover of the subset
are locally constant along the preimages. -/
theorem isLocallyConstantOn_of_forall_exists (h : ∀ x ∈ S, ∃ (Y : TopCat.{u}) (g : Y ⟶ X),
      IsOpenEmbedding g ∧ x ∈ range g ∧
        IsLocallyConstantOn (g ⁻¹' S) ((TopCat.Sheaf.pullback (ModuleCat.{u} k) g).obj F)) :
    IsLocallyConstantOn S F :=
  isLocallyConstant_of_forall_exists fun ⟨_, hx⟩ ↦ by
    obtain ⟨Y, g, hg, ⟨y, rfl⟩, h⟩ := h _ hx
    exact ⟨_, preimageMap S g, hg.restrictPreimage S, ⟨⟨y, hx⟩, rfl⟩,
      (locallyConstant _ k).prop_of_iso (pullbackPreimageIso S F g) h⟩

end MicrolocalSheaf
