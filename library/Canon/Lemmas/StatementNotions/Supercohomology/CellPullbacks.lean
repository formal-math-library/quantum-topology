import Canon.Lemmas.StatementNotions.Supercohomology.CellExtension
import Canon.Lemmas.StatementNotions.Supercohomology.SimplicialPseudofunctors
import Canon.Lemmas.StatementNotions.Supercohomology.Torsors

/-!
# Pullbacks of cells along pseudofunctors

Cells on the objects of a simplicial category, their maps and actions on them can be pulled back
along pseudofunctors.

## Main definitions

* `HigherFusion.SimplicialCells.pullback`: the pullback of cells.
* `HigherFusion.SimplicialCells.Map.pullback`: the pullback of a map of cells.
* `HigherFusion.SimplicialCells.ShiftAction.pullback`: the pullback of an action.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat
open FurtherProofs.MultifusionClassification (InvolutiveCat)

namespace HigherFusion

namespace SimplicialCells

open StatementNotions

variable {V W : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{u}} {l m n : SimplexCategoryᵒᵖ}

theorem inv_heq {A : Type u} [Category.{u} A] {X Y X' Y' : A} (hX : X = X') (hY : Y = Y')
    {e : X ≅ Y} {e' : X' ≅ Y'} (h : e.hom ≍ e'.hom) : e.inv ≍ e'.inv := by
  subst hX hY
  rw [Iso.ext (eq_of_heq h)]

/-- The pullback of cells along a pseudofunctor. -/
def pullback (C : SimplicialCells W) (Φ : EquivariantPseudofunctor V W) : SimplicialCells V where
  cells {n} X := C.cells ((Φ.functor n).obj X)
  push {n} {X Y} f := C.push ((Φ.functor n).map f)
  push_id c := (congrArg (C.push · c) ((Φ.functor _).map_id _)).trans (C.push_id c)
  push_comp f g c := (congrArg (C.push · c) ((Φ.functor _).map_comp f g)).trans (C.push_comp _ _ c)
  push_involution c := (congrArg (C.push · c) (Φ.map_involution _)).trans (C.push_involution c)
  pull φ X c := C.push ((Φ.restrict φ).inv.app X) (C.pull φ c)
  pull_push φ X Y f c := by
    rw [C.pull_push, ← C.push_comp, ← C.push_comp]
    exact congrArg (C.push · _) ((Φ.restrict φ).inv.naturality f)
  pull_id {n X} c := by
    have h : (Φ.functor n).obj ((V.map (𝟙 n)).1.obj X) = (Φ.functor n).obj X :=
      congrArg _ (Functor.congr_obj (congrArg Subtype.val (V.map_id n)) X)
    have h' : (W.map (𝟙 n)).1.obj ((Φ.functor n).obj X) = (Φ.functor n).obj X :=
      Functor.congr_obj (congrArg Subtype.val (W.map_id n)) _
    exact (C.push_heq h' h (inv_heq (e := (Φ.restrict (𝟙 n)).app X) (e' := Iso.refl _) h h'
      (Φ.restrict_id X)) (C.pull_id c)).trans (heq_of_eq (C.push_id c))
  pull_comp {l m n} φ ψ X c := by
    have h : (Φ.functor n).obj ((V.map (φ ≫ ψ)).1.obj X) =
        (Φ.functor n).obj ((V.map ψ).1.obj ((V.map φ).1.obj X)) :=
      congrArg _ (Functor.congr_obj (congrArg Subtype.val (V.map_comp φ ψ)) X)
    have h' : (W.map (φ ≫ ψ)).1.obj ((Φ.functor l).obj X) =
        (W.map ψ).1.obj ((W.map φ).1.obj ((Φ.functor l).obj X)) :=
      Functor.congr_obj (congrArg Subtype.val (W.map_comp φ ψ)) _
    rw [C.pull_push, ← C.push_comp]
    exact C.push_heq h' h (inv_heq (e := (Φ.restrict (φ ≫ ψ)).app X)
      (e' := (Φ.restrict ψ).app _ ≪≫ (W.map ψ).1.mapIso ((Φ.restrict φ).app X)) h h'
        (Φ.restrict_comp φ ψ X)) (C.pull_comp φ ψ c)

variable {C D : SimplicialCells W} (Φ : EquivariantPseudofunctor V W)

/-- The restriction of pulled back cells. -/
theorem push_restrict_pull (φ : m ⟶ n) {X : (V.obj m).carrier} (c : (C.pullback Φ).cells X) :
    C.push ((Φ.restrict φ).hom.app X) ((C.pullback Φ).pull φ c) = C.pull φ (X := _) c := by
  refine (C.push_comp _ _ _).symm.trans ?_
  refine (congrArg (C.push · _) ((Φ.restrict φ).inv_hom_id_app X)).trans (C.push_id _)

/-- The pullback of a map of cells along a pseudofunctor. -/
def Map.pullback (α : C.Map D) : (C.pullback Φ).Map (D.pullback Φ) where
  app c := α.app c
  push _ c := α.push _ c
  pull φ _ c := (α.push _ _).trans (congrArg (D.push _) (α.pull φ c))

/-- The pullback of an action along a pseudofunctor. -/
def ShiftAction.pullback (a : C.ShiftAction) : (C.pullback Φ).ShiftAction where
  act z c := a.act z c
  act_zero c := a.act_zero c
  act_add z z' c := a.act_add z z' c
  push_act _ z c := a.push_act _ z c
  pull_act φ _ z c := (congrArg (C.push _) (a.pull_act φ z c)).trans (a.push_act _ _ _)

theorem ShiftAction.IsTorsor.pullback {a : C.ShiftAction} (h : a.IsTorsor) :
    (a.pullback Φ).IsTorsor :=
  fun X => h ((Φ.functor _).obj X)

theorem Map.ExtendFromBoundary.pullback {π : C.Map D} (h : π.ExtendFromBoundary) :
    (π.pullback Φ).ExtendFromBoundary := by
  intro n X d c hc hd
  obtain ⟨c₀, h₀, h₁⟩ := h n ((Φ.functor _).obj X) d
    (fun φ h => C.push ((Φ.restrict φ).hom.app X) (c φ h)) (fun {l m} φ ψ h h' => by
      have e : (W.map (φ ≫ ψ)).1 = (W.map φ).1 ⋙ (W.map ψ).1 :=
        congrArg Subtype.val (W.map_comp φ ψ)
      have e' : (V.map (φ ≫ ψ)).1 = (V.map φ).1 ⋙ (V.map ψ).1 :=
        congrArg Subtype.val (V.map_comp φ ψ)
      refine (heq_of_eq ((C.pull_push ψ _ _).trans ((congrArg (C.push _)
        (push_restrict_pull Φ ψ (c φ h)).symm).trans (C.push_comp _ _ _).symm))).trans ?_
      exact C.push_heq (congrArg (Φ.functor _).obj (Functor.congr_obj e' X)).symm
        (Functor.congr_obj e _).symm (Φ.restrict_comp φ ψ X).symm (hc φ ψ h h')) fun φ h =>
      (π.push _ _).trans ((congrArg (D.push _) (hd φ h)).trans (push_restrict_pull Φ φ d))
  refine ⟨c₀, h₀, fun φ h => ?_⟩
  refine (congrArg (C.push _) (h₁ φ h)).trans ((C.push_comp _ _ _).symm.trans ?_)
  exact (congrArg (C.push · _) ((Φ.restrict φ).hom_inv_id_app X)).trans (C.push_id _)

end SimplicialCells

end HigherFusion
