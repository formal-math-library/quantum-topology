import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.SuperObject
import Canon.Lemmas.StatementNotions.Supercohomology.SuperCorners
import Canon.Lemmas.StatementNotions.Supercohomology.Translations

/-!
# The Witt space as the superspace of a category

The Witt space over super vector spaces is the classifying space of the category of linear
3-categories that each of their objects generates, with an identification of `sVect` with their
Müger centre.  The parity is an involution of the identity functor of this category, and its
superspace is the Witt space as a superspace.

## Main definitions

* `HigherFusion.WittObject.parityAction`: the parity as an involution.
* `StatementNotions.wittObjects`: the superspace of these linear 3-categories.

## Main results

* `StatementNotions.areEquivalent_wittObjects`: the components of the Witt space.
-/

universe w u

open CategoryTheory Simplicial Opposite HigherCat HigherFusion TensorCat
open FurtherNotions.MugerFibre
open FurtherProofs.MultifusionClassification (InvolutiveCat)

namespace HigherFusion.WittObject

variable {k : Type w} [Field k]

/-- Precomposition of the central functor with the parity of super vector spaces. -/
def parityAction : IdInvolution (WittObject.{w, u} k) where
  app X := ⟨id, (CentralCat.twist (parity k)).app X.toCentralCat, fun i =>
    inferInstanceAs (𝟭 (X.toCentralCat.toGrayCat.EndUnit i)).IsEquivalence⟩
  naturality f := Hom.ext rfl (heq_of_eq ((CentralCat.twist (parity k)).naturality f.toHom))
  square X := Hom.ext rfl (heq_of_eq ((CentralCat.twist (parity k)).square X.toCentralCat))

end HigherFusion.WittObject

open FurtherProofs FurtherProofs.FiniteSets WittContext

namespace StatementNotions

/-- The linear 3-categories with chosen objects, as a simplicial category with an involution. -/
noncomputable def chosenObjects : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{1} where
  obj n :=
    { carrier := Chosen (WittObject.objects.{0, 0} ℂ) (Fin (n.unop.len + 1))
      involution :=
        { app X := ⟨WittObject.parityAction.app X.base, fun _ => rfl⟩
          naturality f := Chosen.hom_ext (WittObject.parityAction.naturality f.1)
          square X := Chosen.hom_ext (WittObject.parityAction.square X.base) } }
  map φ := ⟨Chosen.reindex φ.unop.toOrderHom, fun _ => rfl⟩

/-- The restriction to the chosen objects. -/
noncomputable def toContexts : chosenObjects ⟶ ofSimplex.op ⋙ contexts where
  app n := ⟨WittObject.restrictChosen ℂ n.unop.len, fun X => by
    obtain ⟨X, a⟩ := X
    rfl⟩
  naturality m n φ := Subtype.ext (CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => by
    obtain ⟨Y, b⟩ := Y
    obtain ⟨f, hf⟩ := f
    change X.base ⟶ Y at f
    obtain rfl : f.onIndex ∘ X.element = b := funext hf
    rfl)

/-- The superspace of the linear 3-categories that each of their objects generates, with an
identification of super vector spaces with their Müger centre. -/
noncomputable abbrev wittObjects : Superspace.{1} :=
  (WittObject.parityAction.{0, 0} (k := ℂ)).superspace

/-- The restriction to the chosen objects, on superspaces. -/
noncomputable def chosenToWitt :
    Superspace.diagonal.obj (chosenObjects ⋙ InvolutiveCat.superspace) ⟶ witt ℂ :=
  Superspace.diagonal.map (Functor.whiskerRight toContexts InvolutiveCat.superspace)

theorem isEquivariantWeakEquivalence_chosenToWitt :
    IsEquivariantWeakEquivalence chosenToWitt :=
  Superspace.isEquivariantWeakEquivalence_diagonal_map _ fun n =>
    isWeakEquivalence_nerveMap_of_rightAdjoint (WittObject.chooseAllAdjunction n.unop.len)

/-- The chosen objects are forgotten. -/
noncomputable def chosenToObjects :
    Superspace.diagonal.obj (chosenObjects ⋙ InvolutiveCat.superspace) ⟶ wittObjects where
  hom := diagTo (forgetChosen (WittObject.objects ℂ))
  isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun n => Superspace.hom_smulApp
    (IdInvolution.superspaceMap (θ := (chosenObjects.obj n).involution)
      (η := WittObject.parityAction) (Chosen.forget _ _) fun _ => rfl)

theorem isEquivariantWeakEquivalence_chosenToObjects :
    IsEquivariantWeakEquivalence chosenToObjects :=
  isWeakEquivalence_forgetChosen fun X => X.nonempty

/-- **The components of the Witt space** are those of the superspace of linear 3-categories. -/
theorem areEquivalent_wittObjects (V : WittContext.{0, 0} ℂ 0) :
    ((witt ℂ).component (component V)).AreEquivalent
      (wittObjects.component
        (WittObject.parityAction.classOf ((WittObject.chooseAll ℂ 0).obj V).base)) := by
  let d : SSet.π₀ (Superspace.diagonal.obj (chosenObjects ⋙ InvolutiveCat.superspace)).X :=
    SSet.π₀.mk (ComposableArrows.mk₀ ((WittObject.chooseAll ℂ 0).obj V) :)
  have h₁ := Superspace.isEquivariantWeakEquivalence_component
    isEquivariantWeakEquivalence_chosenToWitt d
  have h₂ := Superspace.isEquivariantWeakEquivalence_component
    isEquivariantWeakEquivalence_chosenToObjects d
  have e₁ : SSet.mapπ₀ chosenToWitt.hom d = component V :=
    congrArg SSet.π₀.mk (ComposableArrows.ext₀ rfl)
  have e₂ : SSet.mapπ₀ chosenToObjects.hom d =
      WittObject.parityAction.classOf ((WittObject.chooseAll ℂ 0).obj V).base :=
    congrArg SSet.π₀.mk (ComposableArrows.ext₀ rfl)
  rw [← e₁, ← e₂]
  exact .trans _ _ _ (.symm _ _ (.rel _ _ ⟨_, h₁⟩)) (.rel _ _ ⟨_, h₂⟩)

end StatementNotions
