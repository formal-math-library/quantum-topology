/-
Lagrangian subcategories are carried along braided equivalences and reversal of the braiding.
-/
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.RevBraided
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.TensorCat.Lagrangian

/-!
# Transport of Lagrangian subcategories

* `TensorCat.IsLagrangianSubcategory.inverseImage`: the inverse image of a Lagrangian
  subcategory under a linear braided equivalence is Lagrangian.
* `TensorCat.exists_isLagrangianSubcategory_of_isBraidedEquivalent`: a category braided
  equivalent to one with a Lagrangian subcategory has one.
* `TensorCat.exists_isLagrangianSubcategory_of_revBraided`: reversing the braiding does not
  affect the existence of a Lagrangian subcategory, as the braiding of `Rep(G)` is symmetric.
-/

noncomputable section

universe w v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal

namespace TensorCat

variable {k : Type w} [Field k]

section Equivalence

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A] {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B]

/-- The inverse image of a Lagrangian subcategory under a linear braided equivalence is a
Lagrangian subcategory. -/
theorem IsLagrangianSubcategory.inverseImage {E : ObjectProperty B}
    (h : IsLagrangianSubcategory k E) (F : A ⥤ B) [F.Braided] [F.IsEquivalence] [F.Additive]
    [F.Linear k] : IsLagrangianSubcategory k (E.inverseImage F) := by
  have hiso : ∀ {X Y : B}, (X ≅ Y) → E X → E Y := fun {X Y} e hX => by
    rw [← h.centralizer_eq] at hX ⊢
    exact centralizer_of_iso e hX
  have := h.isMonoidal
  have hmon : (E.inverseImage F).IsMonoidal :=
    { prop_unit := hiso (Functor.Monoidal.εIso F) E.prop_unit
      prop_tensor := fun X Y hX hY =>
        hiso (Functor.Monoidal.μIso F X Y) (E.prop_tensor hX hY) }
  refine ⟨hmon, ⟨fun r hX => h.isStableUnderRetracts.of_retract (r.map F) hX⟩, ?_, ?_, ?_⟩
  · intro X Y b hb hX hY
    refine h.prop_biprod (F.mapBinaryBicone b) (isBinaryBilimitOfTotal _ ?_) hX hY
    have ht := congrArg F.map (IsBilimit.binary_total hb)
    simp only [F.map_add, F.map_comp, F.map_id] at ht
    exact ht
  · obtain ⟨G, _, _, e, _, _⟩ := h.isTannakian
    let P := E.inverseImage F
    let Φ : P.FullSubcategory ⥤ E.FullSubcategory :=
      E.lift (P.ι ⋙ F) fun X => X.property
    let _ : Φ.Monoidal := SubcategoryLift.monoidal E (P.ι ⋙ F) fun X => X.property
    let _ : Φ.Braided :=
      { braided := fun X Y => E.ι.map_injective (by
          change μ (P.ι ⋙ F) X Y ≫ (P.ι ⋙ F).map (β_ X Y).hom =
            (β_ ((P.ι ⋙ F).obj X) ((P.ι ⋙ F).obj Y)).hom ≫ μ (P.ι ⋙ F) Y X
          exact Functor.Braided.braided X Y) }
    have : Φ.Additive := SubcategoryLift.additive E (P.ι ⋙ F) fun X => X.property
    have : Φ.Linear k := SubcategoryLift.linear (k := k) E (P.ι ⋙ F) fun X => X.property
    have : Φ.Faithful := ⟨fun hfg => P.ι.map_injective (F.map_injective (congrArg (·.hom) hfg))⟩
    have : Φ.Full :=
      ⟨fun f => ⟨ObjectProperty.homMk (F.preimage f.hom), E.hom_ext (F.map_preimage _)⟩⟩
    have : Φ.EssSurj :=
      ⟨fun Y => ⟨⟨F.objPreimage Y.obj, hiso (F.objObjPreimageIso Y.obj).symm Y.property⟩,
        ⟨E.isoMk (F.objObjPreimageIso Y.obj)⟩⟩⟩
    have : Φ.IsEquivalence := { }
    exact ⟨G, inferInstance, inferInstance, Φ.asEquivalence.trans e,
      (inferInstance : (Φ ⋙ e.functor).Braided), (inferInstance : (Φ ⋙ e.functor).Linear k)⟩
  · funext X
    refine propext ⟨fun hX => ?_, fun hX Y hY => ?_⟩
    · change E (F.obj X)
      rw [← h.centralizer_eq]
      intro Y hY
      exact (Centralize.map F (hX (F.objPreimage Y)
        (hiso (F.objObjPreimageIso Y).symm hY))).of_iso_right (F.objObjPreimageIso Y)
    · have hX' : centralizer E (F.obj X) := by rw [h.centralizer_eq]; exact hX
      exact Centralize.of_map F (hX' (F.obj Y) hY)

/-- A category that is braided equivalent to one with a Lagrangian subcategory has a Lagrangian
subcategory. -/
theorem exists_isLagrangianSubcategory_of_isBraidedEquivalent (h : IsBraidedEquivalent k A B)
    (hB : ∃ E : ObjectProperty B, IsLagrangianSubcategory k E) :
    ∃ E : ObjectProperty A, IsLagrangianSubcategory k E := by
  obtain ⟨F, _, ⟨_, _, -⟩, _⟩ := h
  obtain ⟨E, hE⟩ := hB
  exact ⟨_, hE.inverseImage F⟩

end Equivalence

section Reverse

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

/-- A Lagrangian subcategory for the reversed braiding is Lagrangian for the braiding. -/
theorem exists_isLagrangianSubcategory_of_revBraided
    (h : ∃ E : ObjectProperty (RevBraided D), IsLagrangianSubcategory k E) :
    ∃ E : ObjectProperty D, IsLagrangianSubcategory k E := by
  obtain ⟨E, hE⟩ := h
  let E' : ObjectProperty D := E
  have hm : E'.IsMonoidal :=
    { prop_unit := hE.isMonoidal.prop_unit
      prop_tensor := hE.isMonoidal.prop_tensor }
  refine ⟨E', hm, ⟨fun r hX => hE.isStableUnderRetracts.of_retract
    (show Retract (C := RevBraided D) _ _ from r) hX⟩,
    fun b hb => hE.prop_biprod (C := RevBraided D) b hb, ?_, ?_⟩
  · have := hE.isMonoidal
    obtain ⟨G, _, _, e, he, hl⟩ := hE.isTannakian
    let F : E'.FullSubcategory ⥤ FDRep k G := e.functor
    let iF : F.Monoidal := he.toMonoidal
    let _ : F.Braided :=
      { iF with
        braided := fun X Y => by
          have h1 := he.braided Y X
          change μ F Y X ≫ F.map (β_ X Y).inv = (β_ (F.obj Y) (F.obj X)).hom ≫ μ F X Y at h1
          refine (cancel_epi (β_ (F.obj Y) (F.obj X)).hom).1 ?_
          rw [SymmetricCategory.symmetry_assoc, ← reassoc_of% h1, ← F.map_comp,
            Iso.inv_hom_id, F.map_id]
          exact Category.comp_id _ }
    exact ⟨G, inferInstance, inferInstance, e, ‹F.Braided›, hl⟩
  · exact (RevBraided.centralizer_eq (M := D) E').symm.trans hE.centralizer_eq

end Reverse

end TensorCat
