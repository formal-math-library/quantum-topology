/-
Equivalences of braided fusion categories containing the representations of a group.
-/
import Canon.TensorCat.Gauging.ContainingRep
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.Gauging.BicategoryIso
import Canon.CategoryTheory.Bicategory.Basic

/-!
# Equivalences in the bicategory of braided fusion categories containing `Rep(G)`

A 1-morphism whose underlying functor is an equivalence of categories is an equivalence of the
bicategory: the inverse functor is a braided tensor functor, the isomorphism of the embeddings is
inverted through the unit, and the unit and the counit are compatible with them.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat.BraidedFusionContainingRep

variable {k : Type w} [Field k] {G : Type w} [Group G]
  {X Y : BraidedFusionContainingRep.{w, v, u} k G}

set_option backward.isDefEq.respectTransparency false in
/-- A 1-morphism from an equivalence of categories is an equivalence of the bicategory. -/
theorem isEquivalence_of_equivalence (e : X.carrier ≌ Y.carrier) [e.functor.Braided]
    (he : IsTensorFunctor k e.functor) (θ : X.embedding ⋙ e.functor ≅ Y.embedding)
    (hθ : NatTrans.IsMonoidal θ.hom) :
    ∃ g : Y ⟶ X,
      Nonempty (𝟙 X ≅ (⟨e.functor, he, θ, hθ⟩ : Hom X Y) ≫ g) ∧
      Nonempty (g ≫ (⟨e.functor, he, θ, hθ⟩ : Hom X Y) ≅ 𝟙 Y) := by
  let _ := e.inverseMonoidal
  have : e.IsMonoidal := isMonoidal_inverseMonoidal e
  let _ := inverseBraided e
  have := he.additive
  have := he.linear
  have : NatTrans.IsMonoidal e.unitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.toAdjunction.unit)
  have : NatTrans.IsMonoidal e.counitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.toAdjunction.counit)
  let j : Y.embedding ⋙ e.inverse ≅ X.embedding :=
    Functor.isoWhiskerRight θ.symm e.inverse ≪≫ Functor.associator _ e.functor e.inverse ≪≫
      Functor.isoWhiskerLeft X.embedding e.unitIso.symm ≪≫ X.embedding.rightUnitor
  have hj : NatTrans.IsMonoidal j.hom := by
    dsimp only [j, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Iso.symm_hom]
    infer_instance
  have hg : IsTensorFunctor k e.inverse := IsTensorFunctor.of_isEquivalence e.inverse
  refine ⟨({ functor := e.inverse
             braided := inverseBraided e
             isTensorFunctor := hg
             compIso := j
             compIso_monoidal := hj } : Hom Y X),
    ⟨isoMk e.unitIso (inferInstanceAs (NatTrans.IsMonoidal e.unitIso.hom)) fun V => ?_⟩,
    ⟨isoMk e.counitIso (inferInstanceAs (NatTrans.IsMonoidal e.counitIso.hom)) fun V => ?_⟩⟩
  · change e.unit.app (X.embedding.obj V) ≫ e.inverse.map (θ.hom.app V) ≫
      e.inverse.map (θ.inv.app V) ≫ 𝟙 (e.inverse.obj (e.functor.obj (X.embedding.obj V))) ≫
        e.unitInv.app (X.embedding.obj V) ≫ 𝟙 (X.embedding.obj V) = 𝟙 (X.embedding.obj V)
    erw [Category.id_comp, Category.comp_id, ← e.inverse.map_comp_assoc, Iso.hom_inv_id_app,
      e.inverse.map_id, Category.id_comp]
    exact e.unitIso.hom_inv_id_app _
  · change e.counit.app (Y.embedding.obj V) ≫ 𝟙 _ = e.functor.map (j.hom.app V) ≫ θ.hom.app V
    have hn := e.counit.naturality (θ.inv.app V)
    simp only [Functor.comp_map, Functor.id_map] at hn
    simp [j, ← e.counit_app_functor]

/-- A 1-morphism whose underlying functor is an equivalence of categories is an equivalence of the
bicategory of braided fusion categories containing `Rep(G)`. -/
theorem isEquivalence_of_isEquivalence_functor (f : X ⟶ Y) [f.functor.IsEquivalence] :
    Bicategory.IsEquivalence f :=
  let _ : f.functor.asEquivalence.functor.Braided := f.braided
  isEquivalence_of_equivalence f.functor.asEquivalence f.isTensorFunctor f.compIso
    f.compIso_monoidal

/-- A braided tensor equivalence with a monoidal isomorphism of the embeddings makes two braided
fusion categories containing `Rep(G)` equivalent, in either order. -/
theorem equivalent_of_isEquivalence (F : X.carrier ⥤ Y.carrier) [F.Braided] [F.IsEquivalence]
    (hF : IsTensorFunctor k F) (θ : X.embedding ⋙ F ≅ Y.embedding)
    [hθ : NatTrans.IsMonoidal θ.hom] :
    Bicategory.Equivalent _ X Y ∧ Bicategory.Equivalent _ Y X := by
  let f : X ⟶ Y := ⟨F, hF, θ, hθ⟩
  have : f.functor.IsEquivalence := inferInstanceAs F.IsEquivalence
  obtain ⟨g, hu, hc⟩ := isEquivalence_of_isEquivalence_functor f
  exact ⟨⟨f, g, hu, hc⟩, ⟨g, f, hc.map Iso.symm, hu.map Iso.symm⟩⟩

end TensorCat.BraidedFusionContainingRep
