import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Bridges
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Extension.Restrict
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Universal cocones extended from an open subsurface

A universal cocone on an open subsurface followed by a reflection, when its values identify the
isotopies identified in the surface, extends to a universal cocone on the surface as soon as the
reflection is inverted by every functor which gives a cocone identifying those isotopies.

## Main results

* `Canon.DiscCocone.isUniversal_extend`: the extended cocone is universal.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon

universe w v u vE uE uM uD

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} {U : Set M} {hU : IsOpen U}

namespace DiscCocone

/-- Isomorphic cocones identify the same isotopies. -/
theorem RespectsInclusion.of_iso {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
    {τ τ' : DiscCocone k A E (o.restrict hU)} (hτ : τ.RespectsInclusion hU)
    (e : ∀ r, τ.value r ≅ τ'.value r) : τ'.RespectsInclusion hU := fun r x y f g h => by
  rw [← NatIso.naturality_1 (e r) f, ← NatIso.naturality_1 (e r) g, hτ r f g h]

variable [∀ r, (DiscEmbeddings.openFunctor (o := o) hU r).Full]
  [∀ r, (DiscEmbeddings.openFunctor (o := o) hU r).EssSurj]

/-- A universal cocone on an open subsurface followed by a reflection extends to a universal cocone
on the surface. -/
theorem isUniversal_extend {D D' : PresentableLinearCategory.{w, v, uD} k}
    {σ : DiscCocone k A D' (o.restrict hU)} (hσ : σ.IsUniversal) (R : D'.carrier ⥤ D.carrier)
    [R.Additive] [R.Linear k] [PreservesColimitsOfSize.{v, v} R] (ι : D.carrier ⥤ D'.carrier)
    [ι.Additive] [ι.Linear k] [PreservesColimitsOfSize.{v, v} ι] [ι.Full] [ι.Faithful]
    (adj : R ⊣ ι) (hR : (σ.postcomp R).RespectsInclusion hU)
    (hinv : ∀ (E : PresentableLinearCategory.{w, v, uD} k) (Φ : D'.carrier ⥤ E.carrier)
      [Φ.Additive] [Φ.Linear k] [PreservesColimitsOfSize.{v, v} Φ],
      (σ.postcomp Φ).RespectsInclusion hU → ∀ P, IsIso (Φ.map (adj.unit.app P))) :
    (extend hR).IsUniversal := fun E => by
  let W : ObjectProperty.FullSubcategory (fun F : D.carrier ⥤ E.carrier =>
      ∃ _ : F.Additive, F.Linear k ∧ PreservesColimitsOfSize.{v, v} F) ⥤
        ObjectProperty.FullSubcategory (fun F : D'.carrier ⥤ E.carrier =>
      ∃ _ : F.Additive, F.Linear k ∧ PreservesColimitsOfSize.{v, v} F) :=
    ObjectProperty.lift _
      (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ E.carrier).obj R)
      fun Φ => by
        obtain ⟨_, _, _⟩ := Φ.2
        exact ⟨inferInstanceAs (R ⋙ Φ.1).Additive, inferInstanceAs ((R ⋙ Φ.1).Linear k),
          inferInstanceAs (PreservesColimitsOfSize.{v, v} (R ⋙ Φ.1))⟩
  have : R.EssSurj := ⟨fun Q => ⟨ι.obj Q, ⟨asIso (adj.counit.app Q)⟩⟩⟩
  have : W.Faithful := ⟨fun {Φ Ψ} a b h => ObjectProperty.hom_ext _
    (R.natTrans_ext_of_essSurj fun P => congrArg (fun t => t.hom.app P) h)⟩
  have : W.Full := ⟨fun {Φ Ψ} η => by
    let θ : Φ.1 ⟶ Ψ.1 := (Functor.leftUnitor _).inv ≫
      Functor.whiskerRight (asIso adj.counit).inv Φ.1 ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft ι η.hom ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (asIso adj.counit).hom Ψ.1 ≫ (Functor.leftUnitor _).hom
    refine ⟨⟨θ⟩, ObjectProperty.hom_ext _ (NatTrans.ext (funext fun P => ?_))⟩
    change θ.app (R.obj P) = η.hom.app P
    have hu : inv (adj.counit.app (R.obj P)) = R.map (adj.unit.app P) :=
      IsIso.inv_eq_of_inv_hom_id (adj.left_triangle_components P)
    simp only [θ, NatTrans.comp_app, Functor.leftUnitor_inv_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
      Functor.leftUnitor_hom_app, asIso_inv, asIso_hom, NatIso.isIso_inv_app, hu,
      Category.id_comp]
    repeat' first | erw [Category.id_comp] | erw [Category.comp_id]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (η.hom.naturality (adj.unit.app P))).trans ((Category.assoc _ _ _).trans ?_))
    refine (congrArg (_ ≫ ·) ((Ψ.1.map_comp _ _).symm.trans
      ((congrArg Ψ.1.map (adj.left_triangle_components P)).trans (Ψ.1.map_id _)))).trans ?_
    exact Category.comp_id _⟩
  have := hσ E
  let i : W ⋙ σ.postcompTransformations E ≅
      (extend hR).postcompTransformations E ⋙ restrictOpenFunctor hU :=
    NatIso.ofComponents (fun Φ => Iso.symm (DiscCocone.Hom.toIso
      { iso := fun r => Functor.isoWhiskerRight (extendIso hR r)
          ((Functor.whiskeringRight _ _ _).obj Φ.1)
        relabel_comm := fun g => by
          ext x X
          exact ((Φ.1.map_comp _ _).symm.trans (congrArg Φ.1.map
            (congr_app (congr_app ((extendRestrictIso hR).hom.relabel_comm g) x) X))).trans
              (Φ.1.map_comp _ _)
        fuse_comm := fun r => by
          ext x X
          exact ((Φ.1.map_comp _ _).symm.trans (congrArg Φ.1.map
            (congr_app (congr_app ((extendRestrictIso hR).hom.fuse_comm r) x) X))).trans
              (Φ.1.map_comp _ _)
        unit_comm := fun r => by
          ext x X
          exact ((Φ.1.map_comp _ _).symm.trans (congrArg Φ.1.map
            (congr_app (congr_app ((extendRestrictIso hR).hom.unit_comm r) x) X))).trans
              (Φ.1.map_comp _ _) }))
      fun η => DiscCocone.Transformation.ext (funext fun r => by
        ext x X
        exact (η.hom.naturality _).symm)
  have : ((extend hR).postcompTransformations E ⋙ restrictOpenFunctor hU).Full :=
    Functor.Full.of_iso i
  have : ((extend hR).postcompTransformations E ⋙ restrictOpenFunctor hU).Faithful :=
    Functor.Faithful.of_iso i
  have : ((extend hR).postcompTransformations E).Full :=
    Functor.Full.of_comp_faithful _ (restrictOpenFunctor hU)
  have : ((extend hR).postcompTransformations E).Faithful :=
    Functor.Faithful.of_comp _ (restrictOpenFunctor hU)
  have : ((extend hR).postcompTransformations E).EssSurj := ⟨fun τ => by
    obtain ⟨Φ, ⟨eΦ⟩⟩ := Functor.EssSurj.mem_essImage
      (F := σ.postcompTransformations E) ((restrictOpenFunctor hU).obj τ)
    obtain ⟨_, _, _⟩ := Φ.2
    have hΦ : (σ.postcomp Φ.1).RespectsInclusion hU :=
      (respectsInclusion_restrictOpen hU τ.cocone).of_iso
        fun r => ((DiscCoconeCat.homOfIso eΦ).iso r).symm
    have : IsIso (Functor.whiskerRight adj.unit Φ.1) := by
      have : ∀ P, IsIso ((Functor.whiskerRight adj.unit Φ.1).app P) := hinv E Φ.1 hΦ
      exact NatIso.isIso_of_isIso_app _
    let Ψ : ObjectProperty.FullSubcategory (fun F : D.carrier ⥤ E.carrier =>
        ∃ _ : F.Additive, F.Linear k ∧ PreservesColimitsOfSize.{v, v} F) :=
      ⟨ι ⋙ Φ.1, inferInstance, inferInstance, inferInstance⟩
    let j : W.obj Ψ ≅ Φ :=
      ObjectProperty.isoMk _ ((Functor.associator _ _ _).symm ≪≫
        (asIso (Functor.whiskerRight adj.unit Φ.1)).symm ≪≫ Functor.leftUnitor _)
    exact ⟨Ψ, ⟨(restrictOpenFunctor hU).preimageIso
      ((i.app Ψ).symm ≪≫ (σ.postcompTransformations E).mapIso j ≪≫ eΦ)⟩⟩⟩
  exact { }

end DiscCocone

end Canon

end
