import Canon.Lemmas.MicrolocalSheaf.Derived.FibreSegments
import Canon.Lemmas.MicrolocalSheaf.Derived.ImageIdentities
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Homotopy invariance of inverse images

Let `f : X ⟶ Y` be a map with a section `s`, with `X` Hausdorff. If `f ≫ s` is homotopic to the
identity over `Y`, the inverse image along `f` is fully faithful on bounded below derived
categories of sheaves, so `F ⟶ Rf_* f^* F` is invertible.

## Main results

* `full_of_cylinder`: the formal part.
* `isIso_unit_of_fibreHomotopy`.
-/

universe w u

open CategoryTheory Limits TopologicalSpace unitInterval TopCat.Sheaf.Microlocal

noncomputable section

namespace StatementNotions.WebsterWilliamson

section Cylinder

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- A functor `F` with a retraction `G` is full when there are a full functor `P` with two
retractions `I₀` and `I₁`, and a functor `H` that agrees with `P` on the values of `F` and that
`I₀` retracts to the identity and `I₁` to `G ⋙ F`. -/
theorem full_of_cylinder {F : C ⥤ D} {G : D ⥤ C} {P H : D ⥤ E} {I₀ I₁ : E ⥤ D} [P.Full]
    (c : F ⋙ G ≅ 𝟭 C) (a₀ : P ⋙ I₀ ≅ 𝟭 D) (a₁ : P ⋙ I₁ ≅ 𝟭 D) (b₀ : H ⋙ I₀ ≅ 𝟭 D)
    (b₁ : H ⋙ I₁ ≅ G ⋙ F) (e : F ⋙ H ≅ F ⋙ P) : F.Full := by
  -- the two retractions compare every `F.obj X` with `F.obj (G.obj (F.obj X))`
  let δ (X : C) : F.obj X ≅ F.obj (G.obj (F.obj X)) :=
    (b₀.app (F.obj X)).symm ≪≫ I₀.mapIso (e.app X) ≪≫ a₀.app (F.obj X) ≪≫
      (a₁.app (F.obj X)).symm ≪≫ I₁.mapIso (e.app X).symm ≪≫ b₁.app (F.obj X)
  have key {X Y : C} (φ : F.obj X ⟶ F.obj Y) :
      φ ≫ (δ Y).hom = (δ X).hom ≫ F.map (G.map φ) := by
    obtain ⟨φ', hφ'⟩ := P.map_surjective (e.inv.app X ≫ H.map φ ≫ e.hom.app Y)
    have h₀ : H.map φ ≫ e.hom.app Y = e.hom.app X ≫ P.map φ' := by simp [hφ']
    have h₁ : P.map φ' ≫ e.inv.app Y = e.inv.app X ≫ H.map φ := by simp [hφ']
    have h₀' := congrArg I₀.map h₀
    have h₁' := congrArg I₁.map h₁
    have n₀ := b₀.inv.naturality φ
    have n₀' := a₀.hom.naturality φ'
    have n₁ := b₁.hom.naturality φ
    have n₁' := a₁.inv.naturality φ'
    dsimp at h₀' h₁' n₀ n₀' n₁ n₁'
    simp only [Functor.map_comp] at h₀' h₁'
    simp only [δ, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [reassoc_of% n₀, reassoc_of% h₀', reassoc_of% n₀', reassoc_of% n₁', reassoc_of% h₁', n₁]
  have nat {X Y : C} (f : X ⟶ Y) : F.map f ≫ (δ Y).hom = (δ X).hom ≫ F.map (G.map (F.map f)) :=
    key _
  -- so the comparison comes from `C`
  have hδ (X : C) : ∃ d : X ≅ G.obj (F.obj X), F.map d.hom = (δ X).hom := by
    let u : X ≅ G.obj (F.obj X) := (c.app X).symm
    refine ⟨u ≪≫ G.mapIso (δ X) ≪≫ (G.mapIso (F.mapIso u)).symm, ?_⟩
    have h := nat u.hom
    rw [(cancel_epi (δ X).hom).1 (key (δ X).hom)] at h
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, F.map_comp]
    rw [reassoc_of% h, ← F.map_comp, ← G.map_comp, ← F.map_comp, u.hom_inv_id]
    simp
  refine ⟨fun {X Y} φ ↦ ?_⟩
  obtain ⟨dX, hX⟩ := hδ X
  obtain ⟨dY, hY⟩ := hδ Y
  refine ⟨dX.hom ≫ G.map φ ≫ dY.inv, ?_⟩
  rw [F.map_comp, F.map_comp, hX, ← Category.assoc, ← key, Category.assoc, ← hY, ← F.map_comp,
    dY.hom_inv_id, F.map_id, Category.comp_id]

/-- A functor with a retraction is faithful. -/
theorem faithful_of_retraction {F : C ⥤ D} {G : D ⥤ C} (c : F ⋙ G ≅ 𝟭 C) : F.Faithful :=
  have : (F ⋙ G).Faithful := Functor.Faithful.of_iso c.symm
  Functor.Faithful.of_comp F G

end Cylinder

variable {R : Type u} [Ring R] {X Y : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

/-- The projection of the cylinder on a space. -/
abbrev cylinderProj (X : TopCat.{u}) : TopCat.of (X × I) ⟶ X :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

/-- The ends of the cylinder on a space. -/
abbrev cylinderEnd (X : TopCat.{u}) (t : I) : X ⟶ TopCat.of (X × I) :=
  TopCat.ofHom ⟨fun x ↦ (x, t), by fun_prop⟩

/-- The direct image along the projection of a cylinder is inverse to the inverse image. -/
instance isIso_unit_cylinderProj [T2Space X] :
    IsIso (directImageAdjunction R (cylinderProj X)).unit :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun A ↦ by
    rw [← Adjunction.homEquiv_id]
    refine isIso_homEquiv_of_segments (S := Set.univ) isClosed_univ ?_ (fun x ↦ ?_) _
      (fun n z hz ↦ (hz (Set.mem_univ z)).elim) fun n z _ ↦ ?_
    · exact (isClosedMap_fst_of_compactSpace (X := X) (Y := I)).comp
        isClosed_univ.isClosedMap_subtype_val
    · refine ⟨⟨fun t ↦ (x, Set.projIcc 0 1 zero_le_one t), by fun_prop⟩, 0, 1, zero_le_one,
        fun _ ↦ rfl, fun s hs t ht h ↦ ?_, ?_⟩
      · have := congrArg Subtype.val (congrArg Prod.snd h)
        simpa [Set.projIcc_of_mem _ hs, Set.projIcc_of_mem _ ht] using this
      · ext ⟨x', t⟩
        constructor
        · rintro ⟨-, rfl⟩
          exact ⟨t, t.2, by simp⟩
        · rintro ⟨s, -, h⟩
          exact ⟨Set.mem_univ _, (congrArg Prod.fst h).symm⟩
    · exact @Functor.map_isIso _ _ _ _ _ _ (moduleStalk R z) _
        (@Functor.map_isIso _ _ _ _ _ _ _ _ (IsIso.id _))

/-- **Homotopy invariance.** If `f` has a section `s` and `f ≫ s` is homotopic to the identity by a
homotopy over the target, the unit of inverse and direct image along `f` is invertible. -/
theorem isIso_unit_of_fibreHomotopy [T2Space X] {f : X ⟶ Y} {s : Y ⟶ X} (hs : s ≫ f = 𝟙 Y)
    (h : TopCat.of (X × I) ⟶ X) (h₀ : cylinderEnd X 0 ≫ h = 𝟙 X)
    (h₁ : cylinderEnd X 1 ≫ h = f ≫ s) (hf : h ≫ f = cylinderProj X ≫ f) :
    IsIso (directImageAdjunction R f).unit := by
  have hp (t : I) : cylinderEnd X t ≫ cylinderProj X = 𝟙 X := rfl
  have : (inverseImagePlus R (cylinderProj X)).Full :=
    (directImageAdjunction R (cylinderProj X)).full_L_of_isSplitEpi_unit_app
  have := full_of_cylinder (F := inverseImagePlus R f) (G := inverseImagePlus R s)
    (P := inverseImagePlus R (cylinderProj X)) (H := inverseImagePlus R h)
    (inverseImagePlusSectionIso hs) (inverseImagePlusSectionIso (hp 0))
    (inverseImagePlusSectionIso (hp 1)) (inverseImagePlusSectionIso h₀)
    (inverseImagePlusSquareIso h₁) (inverseImagePlusSquareIso hf)
  have := faithful_of_retraction (F := inverseImagePlus R f) (inverseImagePlusSectionIso hs)
  infer_instance

end StatementNotions.WebsterWilliamson
