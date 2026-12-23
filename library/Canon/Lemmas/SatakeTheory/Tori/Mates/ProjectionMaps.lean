import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionFormulaTransfer
import Canon.Lemmas.DerivedGeometry.ProperPushforward.PairingBoxes
import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Projection maps and a second adjunction

Let `F` and `F'` be strong monoidal left adjoints that can be composed.  Projection maps of the
composite factor through those of `F` and of `F'`, so the projection formula for `F` at the values
of the right adjoint of `F'` follows from that of the other two.  It holds at every object that is a
retract of such a value.

## Main results

* `SatakeTheory.projectionMapRight_comp`: composite adjunctions;
* `SatakeTheory.isIso_projectionMapRight_of_iso`: isomorphic functors;
* `SatakeTheory.isIso_projectionMapRight_of_isSplitMono`: retracts of values.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory

variable {C : Type u₁} {D : Type u₂} {E : Type u₃} [Category.{v₁} C] [Category.{v₂} D]
  [Category.{v₃} E] [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] {F : C ⥤ D}
  [F.Monoidal] {G : D ⥤ C} (adj : F ⊣ G) {F' : D ⥤ E} [F'.Monoidal] {G' : E ⥤ D} (adj' : F' ⊣ G')

/-- The projection map of a composite adjunction. -/
theorem projectionMapRight_comp (Y : E) (X : C) : (adj.comp adj').projectionMapRight Y X =
    adj.projectionMapRight (G'.obj Y) X ≫ G.map (adj'.projectionMapRight Y (F.obj X)) := by
  apply ((adj.comp adj').homEquiv _ _).symm.injective
  refine (Equiv.symm_apply_apply _ _).trans ?_
  rw [Adjunction.homEquiv_counit, Adjunction.comp_counit_app, Adjunction.comp_counit_app]
  simp only [Functor.comp_map, Functor.comp_obj]
  have h₁ : F.map (adj.projectionMapRight (G'.obj Y) X) ≫ adj.counit.app _ =
      δ F (G.obj (G'.obj Y)) X ≫ adj.counit.app (G'.obj Y) ▷ F.obj X :=
    (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  have h₂ : F'.map (adj'.projectionMapRight Y (F.obj X)) ≫ adj'.counit.app _ =
      δ F' (G'.obj Y) (F.obj X) ≫ adj'.counit.app Y ▷ F'.obj (F.obj X) :=
    (adj'.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  rw [F.map_comp, F'.map_comp, Category.assoc, ← F'.map_comp_assoc (F.map (G.map _)) _,
    adj.counit_naturality, F'.map_comp_assoc, h₂, ← F'.map_comp_assoc, h₁,
    F'.map_comp_assoc, MonoidalCategory.comp_whiskerRight]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact δ_natural_left_assoc F' _ _ _

/-- **Projection maps of monoidally isomorphic functors** are invertible together, whichever right
adjoints are used. -/
theorem isIso_projectionMapRight_of_iso {F₁ : C ⥤ D} [F₁.Monoidal] (e : F₁ ≅ F)
    [NatTrans.IsMonoidal e.hom] {G₁ : D ⥤ C} (adj₁ : F₁ ⊣ G₁) (Y : D) (X : C)
    [IsIso (adj.projectionMapRight Y X)] : IsIso (adj₁.projectionMapRight Y X) := by
  have hb : ∀ (A : D) (B : D) (i : A ≅ B) (V : C), Function.Bijective fun x : V ⟶ G.obj A =>
      F₁.map x ≫ e.hom.app _ ≫ adj.counit.app A ≫ i.hom := fun A B i V => by
    have h : (fun x : V ⟶ G.obj A => F₁.map x ≫ e.hom.app _ ≫ adj.counit.app A ≫ i.hom) =
        i.homToEquiv ∘ (e.app V).symm.homFromEquiv ∘ (adj.homEquiv V A).symm :=
      funext fun x => by simp [adj.homEquiv_counit]
    exact h ▸ i.homToEquiv.bijective.comp ((e.app V).symm.homFromEquiv.bijective.comp
      (adj.homEquiv V A).symm.bijective)
  have h₁ : F.map (adj.projectionMapRight Y X) ≫ adj.counit.app _ =
      δ F (G.obj Y) X ≫ adj.counit.app Y ▷ F.obj X :=
    (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  have hδ : e.hom.app (G.obj Y ⊗ X) ≫ δ F (G.obj Y) X =
      δ F₁ (G.obj Y) X ≫ (e.hom.app (G.obj Y) ⊗ₘ e.hom.app X) := by
    rw [← cancel_epi (μ F₁ (G.obj Y) X), Functor.Monoidal.μ_δ_assoc,
      NatTrans.IsMonoidal.tensor_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  refine adj₁.isIso_projectionMapRight_of_universal_counit _ _ (hb Y Y (Iso.refl Y))
    (hb _ _ (whiskerLeftIso Y (e.app X).symm)) (adj.projectionMapRight Y X) ?_
  rw [e.hom.naturality_assoc, reassoc_of% h₁, reassoc_of% hδ, tensorHom_def', Category.assoc,
    ← comp_whiskerRight_assoc, whiskerLeftIso_hom, ← whisker_exchange,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp

variable {H : C ⥤ E} [H.Monoidal] {R : E ⥤ C} (adjH : H ⊣ R) (e : F ⋙ F' ≅ H)
  [NatTrans.IsMonoidal e.hom]

include adjH e in
/-- **The projection formula at values of a second right adjoint** follows from that of the second
adjunction and of the composite. -/
theorem isIso_projectionMapRight_obj (Y : E) (X : C) [IsIso (adjH.projectionMapRight Y X)]
    [IsIso (adj'.projectionMapRight Y (F.obj X))] :
    IsIso (adj.projectionMapRight (G'.obj Y) X) := by
  have h := isIso_projectionMapRight_of_iso adjH e (adj.comp adj') Y X
  rw [projectionMapRight_comp] at h
  exact IsIso.of_isIso_comp_right _ (G.map (adj'.projectionMapRight Y (F.obj X)))

/-- The projection maps with a fixed second factor. -/
def projectionAt (X : C) : G ⋙ tensorRight X ⟶ tensorRight (F.obj X) ⋙ G where
  app V := adj.projectionMapRight V X
  naturality _ _ f := ProperPushforward.projectionMapRight_naturality_left adj f X

include adjH e in
/-- The projection formula at an object that splits off its tensor product with a value of a second
right adjoint. -/
theorem isIso_projectionMapRight_of_isSplitMono {A : D} (i : 𝟙_ D ≅ A) {Y : E} (u : A ⟶ G'.obj Y)
    (V : D) [IsSplitMono (u ▷ V)] (X : C) [IsIso (adj'.projectionMapRight Y V)]
    [IsIso (adjH.projectionMapRight (Y ⊗ F'.obj V) X)]
    [IsIso (adj'.projectionMapRight (Y ⊗ F'.obj V) (F.obj X))] :
    IsIso (adj.projectionMapRight V X) := by
  let r : Retract V (G'.obj (Y ⊗ F'.obj V)) :=
    { i := (λ_ V).inv ≫ i.hom ▷ V ≫ u ▷ V ≫ adj'.projectionMapRight Y V
      r := inv (adj'.projectionMapRight Y V) ≫ retraction (u ▷ V) ≫ i.inv ▷ V ≫ (λ_ V).hom
      retract := by simp }
  exact MorphismProperty.of_retract (P := MorphismProperty.isomorphisms C)
    ((projectionAt adj X).retractArrowApp r)
    (isIso_projectionMapRight_obj adj adj' adjH e (Y ⊗ F'.obj V) X)

/-- A morphism that splits after tensoring with `V` splits after tensoring with its shifts. -/
theorem isSplitMono_whiskerRight_shift [HasShift D ℤ] {A B : D} (u : A ⟶ B) (V : D)
    [(tensorLeft V).CommShift ℤ] [IsSplitMono (u ▷ V)] (n : ℤ) : IsSplitMono (u ▷ V⟦n⟧) := by
  let i : V ⊗ (𝟙_ D)⟦n⟧ ≅ V⟦n⟧ :=
    ((tensorLeft V).commShiftIso n).app (𝟙_ D) ≪≫ (shiftFunctor D n).mapIso (ρ_ V)
  have : IsSplitMono ((u ▷ V) ▷ (𝟙_ D)⟦n⟧) :=
    inferInstanceAs (IsSplitMono ((tensorRight ((𝟙_ D)⟦n⟧)).map (u ▷ V)))
  have h : u ▷ V⟦n⟧ = A ◁ i.inv ≫ u ▷ (V ⊗ (𝟙_ D)⟦n⟧) ≫ B ◁ i.hom := by
    rw [← whisker_exchange, ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp
  rw [h, whiskerRight_tensor]
  infer_instance

end SatakeTheory
