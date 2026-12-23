import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Locality
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.EmbeddingExtension

/-!
# Maps out of an embedding image into extensions from opens

Let `f` be a closed embedding, `V` an open of `Y` with preimage `U` and `ε : f_*(T ⊗ P) ⟶ M`
universal, so that `u ↦ f_*(T ⊗ u) ≫ ε` is bijective on maps into `P`. Then the maps into the
extension of `P` from `U` are those of their images into the extension of `M` from `V`.

## Main results

* `LanglandsStatement.bijective_comp_extendFromOpenUnit`
* `ClassicalLanglands.RelativeBimodule.bijective_map_imageExtend`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits SheafOfModules LanglandsStatement

universe u

namespace SatakePackage

/-- A map out of an image is tested on a subobject and before units. -/
theorem CategoryTheory.bijective_map_comp_of_unit {C D : Type*} [Category* C] [Category* D]
    {G : C ⥤ D} {P Q N N₀ : C} {M M' : D} {η : P ⟶ Q} {η' : M ⟶ M'} {c : G.obj Q ⟶ M'}
    {ε : G.obj P ⟶ M} (i : N₀ ⟶ N) (h : G.map η ≫ c = ε ≫ η')
    (h₁ : Function.Bijective fun w : N₀ ⟶ P => w ≫ η)
    (h₂ : Function.Bijective fun g : G.obj N₀ ⟶ M => g ≫ η')
    (h₃ : Function.Bijective fun u : N₀ ⟶ P => G.map u ≫ ε)
    (h₄ : Function.Bijective fun g : G.obj N ⟶ M' => G.map i ≫ g)
    (h₅ : Function.Bijective fun u : N ⟶ Q => i ≫ u) :
    Function.Bijective fun u : N ⟶ Q => G.map u ≫ c := by
  have h₀ : Function.Bijective fun u : N₀ ⟶ Q => G.map u ≫ c := by
    refine (Function.Bijective.of_comp_iff _ h₁).1 ?_
    convert h₂.comp h₃ using 1
    funext w
    simp [h]
  refine (Function.Bijective.of_comp_iff' h₄ _).1 ?_
  convert h₀.comp h₅ using 1
  funext u
  simp

end SatakePackage

namespace SatakePackage.LanglandsStatement

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {U : Opens X}

open ClassicalLanglands _root_.ClassicalLanglands in
/-- Maps out of a module supported in `U` are maps to the direct image from `U`. -/
theorem bijective_comp_extendFromOpenUnit {A : SheafOfModules.{u} R}
    [IsIso (sectionsSupportedInι A U)] (P : SheafOfModules.{u} R) :
    Function.Bijective fun g : A ⟶ P =>
      g ≫ (show P ⟶ (openDirectImage U).obj P from (extendFromOpenUnit U R).app P) := by
  have key : ∀ g : A ⟶ P,
      g ≫ (show P ⟶ (openDirectImage U).obj P from (extendFromOpenUnit U R).app P) =
        supportedHomEquiv A P (sectionsSupportedInι A U ≫ g) := fun g =>
    SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext
      (LinearMap.ext fun s => restrictSection_app g (inf_le_right : U ⊓ W.unop ≤ W.unop) s))
  have hb : Function.Bijective fun g : A ⟶ P => sectionsSupportedInι A U ≫ g :=
    Function.bijective_iff_has_inverse.2 ⟨fun g => inv (sectionsSupportedInι A U) ≫ g,
      fun g => IsIso.inv_hom_id_assoc _ g, fun g => IsIso.hom_inv_id_assoc _ g⟩
  exact (funext key) ▸ (supportedHomEquiv A P).bijective.comp hb

end SatakePackage.LanglandsStatement

namespace SatakePackage.ClassicalLanglands.RelativeBimodule

open _root_.ClassicalLanglands

open SatakePackage

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj A.obj) (V : Opens Y)

/-- Precomposition with the inclusion of the sections supported in the preimage is bijective on
maps out of the image into an extension from the open. -/
theorem bijective_comp_map_sectionsSupportedInι (N : SheafOfModules.{u} A)
    (B : SheafOfModules.{u} R) :
    Function.Bijective fun g : T.embeddingImage.obj N ⟶ (openDirectImage V).obj B =>
      T.embeddingImage.map (sectionsSupportedInι N ((Opens.map f).obj V)) ≫ g := by
  let U := (Opens.map f).obj V
  let ι := T.embeddingImage.map (sectionsSupportedInι N U)
  let F := sectionsSupportedInFunctor (R := R) V
  have hι : IsIso (F.map ι) := by
    refine isIso_sectionsSupportedInMap_of_stalks _ fun y hy =>
      isIso_stalkAb_map_of_bijective V _ (fun W hW => ?_) hy
    exact T.isLocalAlong_sheafTensorOnSheaves (sectionsSupportedInι N U) U
      (fun W' hW' => ⟨fun a b e => Subtype.ext e,
        fun s => ⟨⟨s, fun x hx hxU => absurd (hW' hx) hxU⟩, rfl⟩⟩)
      ((Opens.map f).obj W) ((Opens.map f).map (homOfLE hW)).le
  let e := fun A' => (openDirectImageAdj (R := R) V).homEquiv A' B
  have key : ∀ g : T.embeddingImage.obj N ⟶ (openDirectImage V).obj B,
      ι ≫ g = e _ (F.map ι ≫ (e _).symm g) := fun g => by
    rw [← (openDirectImageAdj V).homEquiv_naturality_left_symm]
    exact ((e _).apply_symm_apply _).symm
  have hb : Function.Bijective fun g : F.obj (T.embeddingImage.obj N) ⟶ B => F.map ι ≫ g :=
    Function.bijective_iff_has_inverse.2 ⟨fun g => inv (F.map ι) ≫ g,
      fun g => IsIso.inv_hom_id_assoc _ g, fun g => IsIso.hom_inv_id_assoc _ g⟩
  exact (funext key) ▸ (e _).bijective.comp (hb.comp (e _).symm.bijective)

/-- The image of the map to an extension, followed by the comparison, is the map to the
extension. -/
theorem map_extendFromOpenUnit_imageExtend (P : SheafOfModules.{u} A) :
    T.embeddingImage.map (show P ⟶ (openDirectImage ((Opens.map f).obj V)).obj P from
        (extendFromOpenUnit ((Opens.map f).obj V) A).app P) ≫ T.imageExtend V P =
      (show T.embeddingImage.obj P ⟶ (openDirectImage V).obj (T.embeddingImage.obj P) from
        (extendFromOpenUnit V R).app (T.embeddingImage.obj P)) :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun ⟨W⟩ => ModuleCat.hom_ext <|
    LinearMap.ext fun x => (T.imageExtendEquiv V W P).injective <| by
      refine (imageExtendEquiv_app P W _).trans ?_
      exact (PresheafOfModules.naturality_apply
        (T.sheafTensorOnSheaves.map ((extendFromOpenUnit ((Opens.map f).obj V) A).app P)).val
        ((Opens.map f).map (homOfLE (inf_le_right : V ⊓ W ≤ W))).op x).symm

/-- The image of a module supported in the preimage is supported in the open. -/
theorem isIso_sectionsSupportedInι_embeddingImage (hf : Topology.IsClosedEmbedding f)
    (N : SheafOfModules.{u} A) :
    IsIso (sectionsSupportedInι
      (T.embeddingImage.obj (sectionsSupportedIn N ((Opens.map f).obj V))) V) := by
  let U := (Opens.map f).obj V
  let L := T.sheafTensorOnSheaves.obj (sectionsSupportedIn N U)
  refine isIso_of_stalkAb _ fun y => ?_
  by_cases hy : y ∈ V
  · exact isIso_stalkAb_sectionsSupportedInι _ hy
  refine (isZero_stalkAb_sectionsSupportedIn _ hy).isIso ?_ _
  refine @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun a b => ?_⟩
  suffices H : ∀ t : (stalkAb R y).obj (T.embeddingImage.obj (sectionsSupportedIn N U)), t = 0 from
    (H a).trans (H b).symm
  intro t
  obtain ⟨O, hO, s, rfl⟩ := exists_stalkGerm_eq t
  suffices H : ∃ (O' : Opens Y) (i : O' ≤ O), y ∈ O' ∧
      resHom L ((Opens.map f).map (homOfLE i)).le
        (show L.val.obj (op ((Opens.map f).obj O)) from s) = 0 by
    obtain ⟨O', i, hyO', e⟩ := H
    refine (TopCat.Presheaf.germ_res_apply
      (T.embeddingImage.obj (sectionsSupportedIn N U)).val.presheaf (homOfLE i) y hyO'
        s).symm.trans ?_
    exact (congrArg _ e).trans (map_zero _)
  by_cases hyf : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := hyf
    let s' : L.val.obj (op ((Opens.map f).obj O)) := s
    have hz : IsZero ((stalkAb (inverseImageRing f R.obj) x).obj L) := by
      have hN : IsZero ((stalkAb A x).obj (sectionsSupportedIn N U)) :=
        isZero_stalkAb_sectionsSupportedIn N hy
      have h0 : Function.Bijective
          ((stalkAb A x).map (0 : sectionsSupportedIn N U ⟶ sectionsSupportedIn N U)) :=
        (ConcreteCategory.isIso_iff_bijective _).1 (hN.isIso hN _)
      have h1 := (ConcreteCategory.isIso_iff_bijective _).2
        (isStalkLocalAlong_sheafTensor T 0 x h0)
      have e : (stalkAb (inverseImageRing f R.obj) x).map
          ((SheafOfModules.forget A ⋙ T.sheafTensor).map
            (0 : sectionsSupportedIn N U ⟶ sectionsSupportedIn N U)) = 0 :=
        (congrArg (stalkAb (inverseImageRing f R.obj) x).map
          (T.sheafTensorOnSheaves.map_zero _ _)).trans (Functor.map_zero _ _ _)
      rw [e] at h1
      refine (IsZero.iff_id_eq_zero _).2 ?_
      exact (cancel_epi (0 : (stalkAb (inverseImageRing f R.obj) x).obj L ⟶
        (stalkAb (inverseImageRing f R.obj) x).obj L)).1 (zero_comp.trans zero_comp.symm)
    have e0 : stalkGerm L ((Opens.map f).obj O) x hO s' = 0 :=
      (AddCommGrpCat.subsingleton_of_isZero hz).elim _ _
    obtain ⟨W, hxW, i, _, e⟩ := TopCat.Presheaf.germ_eq (U := (Opens.map f).obj O)
      (V := (Opens.map f).obj O) L.val.presheaf x hO hO s' 0
      (e0.trans (map_zero _).symm)
    obtain ⟨O₁, hO₁, hOW⟩ := hf.isInducing.isOpen_iff.1 W.isOpen
    refine ⟨O ⊓ ⟨O₁, hO₁⟩, inf_le_left, ⟨hO, (Set.ext_iff.1 hOW x).2 hxW⟩, ?_⟩
    have hle : (Opens.map f).obj (O ⊓ ⟨O₁, hO₁⟩) ≤ W := fun z hz => (Set.ext_iff.1 hOW z).1 hz.2
    refine ((resHom_resHom L hle i.le s').symm.trans ?_)
    exact (congrArg (resHom L hle) (e.trans (map_zero _))).trans (map_zero _)
  · refine ⟨O ⊓ ⟨(Set.range f)ᶜ, hf.isClosed_range.isOpen_compl⟩, inf_le_left, ⟨hO, hyf⟩, ?_⟩
    exact TopCat.Presheaf.section_ext ⟨L.val.presheaf, L.isSheaf⟩ _ _ _
      fun x hx => absurd (Set.mem_range_self x) hx.2

variable {T}

/-- **Maps into an extension from the preimage are maps of images into an extension from the
open**, for a universal `ε`. -/
theorem bijective_map_imageExtend (hf : Topology.IsClosedEmbedding f) {P : SheafOfModules.{u} A}
    {M : SheafOfModules.{u} R} (ε : T.embeddingImage.obj P ⟶ M)
    (hε : ∀ N, Function.Bijective fun u : N ⟶ P => T.embeddingImage.map u ≫ ε)
    (N : SheafOfModules.{u} A) :
    Function.Bijective fun u : N ⟶ (openDirectImage ((Opens.map f).obj V)).obj P =>
      T.embeddingImage.map u ≫ T.imageExtend V P ≫ (openDirectImage V).map ε := by
  have hN₀ : IsIso (sectionsSupportedInι (sectionsSupportedIn N ((Opens.map f).obj V))
      ((Opens.map f).obj V)) := by
    refine isIso_of_stalkAb _ fun x => ?_
    by_cases hx : x ∈ (Opens.map f).obj V
    · exact isIso_stalkAb_sectionsSupportedInι _ hx
    · exact (isZero_stalkAb_sectionsSupportedIn _ hx).isIso
        (isZero_stalkAb_sectionsSupportedIn N hx) _
  have hG₀ := T.isIso_sectionsSupportedInι_embeddingImage V hf N
  exact CategoryTheory.bijective_map_comp_of_unit (sectionsSupportedInι N ((Opens.map f).obj V))
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (T.map_extendFromOpenUnit_imageExtend V P))).trans
        ((extendFromOpenUnit V R).naturality ε).symm)
    (LanglandsStatement.bijective_comp_extendFromOpenUnit
        P) (LanglandsStatement.bijective_comp_extendFromOpenUnit M) (hε _)
    (T.bijective_comp_map_sectionsSupportedInι V N M)
    (bijective_sectionsSupportedInι_comp (le_refl ((Opens.map f).obj V)) N P)

end SatakePackage.ClassicalLanglands.RelativeBimodule

end
