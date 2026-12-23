import Canon.Lemmas.FurtherNotions.PositiveDelooping
import Canon.Lemmas.StatementNotions.Supercohomology.WittObjects
import Canon.Lemmas.StatementNotions.Supercohomology.WittPoints

/-!
# The super Witt classes of linear 3-categories

The linear 3-categories in the Witt space have a class in the super Witt group, and two of them are
joined by equivalences if and only if their classes are equal.

## Main definitions

* `HigherFusion.WittObject.superClassAt`: the super Witt class at an object.

## Main results

* `StatementNotions.zigzag_of_superClassAt_eq`, `StatementNotions.superClassAt_eq_of_zigzag`: the
  classes are those of the components.
* `StatementNotions.exists_wordObjects`: signed words act on a linear 3-category of every class.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion WittContext
open TensorCat.SuperBraidedFusionCat (SuperClass)
open FurtherNotions.MugerFibre
open ShortProofs.HigherFusion.WittVertices

/-- The super Witt class of the endomorphisms of the unit at an object. -/
noncomputable def HigherFusion.WittObject.superClassAt (X : WittObject.{0, 0} ℂ) (i : X.index) :
    SuperClass ℂ :=
  (endUnit (restrict fun _ : Fin 1 => i)).superClass

namespace StatementNotions

open WittObject

/-- Linear 3-categories with the same super Witt class are joined by equivalences. -/
theorem zigzag_of_superClassAt_eq {X Y : WittObject.{0, 0} ℂ} {i : X.index} {j : Y.index}
    (h : X.superClassAt i = Y.superClassAt j) : Zigzag X Y := by
  have h₁ : component (restrict fun _ : Fin 1 => i) = component (restrict fun _ : Fin 1 => j) :=
    superClassOfComponent_bijective.injective h
  let d (A : WittContext.{0, 0} ℂ 0) :
      SSet.π₀ (Superspace.diagonal.obj (chosenObjects ⋙
        FurtherProofs.MultifusionClassification.InvolutiveCat.superspace)).X :=
    SSet.π₀.mk (ComposableArrows.mk₀ ((WittObject.chooseAll ℂ 0).obj A) :)
  have e₁ (A) : SSet.mapπ₀ chosenToWitt.hom (d A) = component A :=
    congrArg SSet.π₀.mk (ComposableArrows.ext₀ rfl)
  have e₂ (A) : SSet.mapπ₀ chosenToObjects.hom (d A) =
      parityAction.classOf ((WittObject.chooseAll ℂ 0).obj A).base :=
    congrArg SSet.π₀.mk (ComposableArrows.ext₀ rfl)
  have h₂ := isEquivariantWeakEquivalence_chosenToWitt.bijective_mapπ₀.1
    ((e₁ _).trans (h₁.trans (e₁ _).symm))
  have h₃ := IdInvolution.classOf_eq_iff.1 ((e₂ _).symm.trans ((congrArg _ h₂).trans (e₂ _)))
  let c := (chooseAllAdjunction (k := ℂ) 0).counit
  exact ((Zigzag.of_inv (c.app ⟨X, fun _ => i⟩).1).trans h₃).trans
    (.of_hom (c.app ⟨Y, fun _ => j⟩).1)

/-- Equivalent linear 3-categories have the same super Witt class at all objects. -/
theorem superClassAt_eq_of_zigzag {X Y : WittObject.{0, 0} ℂ} (h : Zigzag X Y) (i : X.index)
    (j : Y.index) : X.superClassAt i = Y.superClassAt j := by
  have h₁ (X : WittObject.{0, 0} ℂ) (i j : X.index) : X.superClassAt i = X.superClassAt j :=
    superClass_endUnit_reindex (restrict ![i, j]) (fun _ => 0) fun _ => 1
  have h₂ {X Y : WittObject.{0, 0} ℂ} (f : X ⟶ Y) (i : X.index) :
      X.superClassAt i = Y.superClassAt (f.onIndex i) :=
    SVectNondegenerate.superClass_eq_of_hom (endUnitMap (restrictHom f rfl))
  induction h with
  | refl => exact h₁ X i j
  | @tail Z Y _ h e =>
    obtain ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ := h
    · obtain ⟨k⟩ := Z.nonempty
      exact (e k).trans ((h₂ f k).trans (h₁ _ _ _))
    · exact (e _).trans (h₂ f j).symm

/-- The class of a vertex with its only object. -/
theorem superClassAt_chooseAll (V : WittContext.{0, 0} ℂ 0) (i : Fin 1) :
    ((WittObject.chooseAll ℂ 0).obj V).base.superClassAt i = (endUnit V).superClass := by
  have h : (fun _ : Fin 1 => i) = id := Subsingleton.elim _ _
  exact congrArg (fun a => (endUnit (restrict (X := ((WittObject.chooseAll ℂ 0).obj V).base)
    a)).superClass) h

/-- Signed words act on a linear 3-category of every super Witt class. -/
theorem exists_wordObjects (x : SuperClass ℂ) : ∃ F : SignedWords.{1} ⥤ WittObject.{0, 0} ℂ,
    (∀ X, F.map (SignedWords.signs.app X) = parityAction.app (F.obj X)) ∧
      ∃ i, (F.obj .star).superClassAt i = x := by
  obtain ⟨F, hF, hp⟩ := exists_wordFunctor x
  let G : WittContext.{0, 0} ℂ 0 ⥤ WittObject.{0, 0} ℂ :=
    WittObject.chooseAll ℂ 0 ⋙ Chosen.forget _ _
  let L := positiveDelooping ℂ
  refine ⟨F ⋙ L ⋙ G, fun X => ?_, (0 : Fin 1), ?_⟩
  · exact (congrArg (L ⋙ G).map (hp X)).trans (congrArg G.map
      (positiveDelooping_map_parity _))
  · exact (superClassAt_chooseAll _ 0).trans ((SVectNondegenerate.superClass_eq_of_hom
      (toPositiveUnit (F.obj .star))).symm.trans hF)

end StatementNotions
