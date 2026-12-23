import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.Squares
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.Basic
import Canon.Lemmas.Supplements.PresentableMorita.Duals.WordAlgebras
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.MiddleParts
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RigidLines

/-!
# The middle part of a diagram with rigid carriers

Let a diagram on pairs of simplices have rigid carriers at the end of its second direction. Then the
words of the last letter in its middle part act rigidly.

## Main results

* `Supplements.middleOver_eq`
* `Supplements.HasRigidCarriers.isRigid_middle`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat SSet
open Checks.MoritaMapping (interval middle)
open Canon (bindingShape)

noncomputable section

namespace Supplements

/-- The objects over `J`, with the identity of the interval as first coordinate. -/
def middleFunctor (J : Fin 1 → SimplexCategory) :
    (Over (DeltaN.of.{1} J))ᵒᵖ ⥤ (Over (DeltaN.of.{1} ((wideShape 1).obj J)))ᵒᵖ :=
  Functor.prod' ((Functor.const _).obj (op (Over.mk (𝟙 (DeltaN.of.{1} fun _ : Fin 1 => ⦋1⦌)))))
    (𝟭 _) ⋙ DeltaN.overCons.{1} ((wideShape 1).obj J)

/-- The middle part of the shapes comes from this functor. -/
theorem middleOver_eq (J : Fin 1 → SimplexCategory) :
    middleOver.{1} J = nerveMap (middleFunctor J) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

/-- The line at the end of the second direction, and the words of the last letter. -/
def middleLineIso {κ : Fin 2 → SimplexCategory} (t : κ ⟶ (wideShape 1).obj fun _ => ⦋1⦌)
    {ξ : ⦋1⦌ ⟶ κ 0} (h₀ : ξ ≫ t 0 = 𝟙 ⦋1⦌)
    (h₁ : ∀ b : SimplexCategory, b.const (κ 1) 0 ≫ t 1 = b.const ⦋1⦌ 1) :
    letterLine.{1} ξ ⋙ (Over.map ((DeltaN.lift.{1} 2).map t)).op ≅
      lastEndWords ⋙ middleFunctor fun _ => ⦋1⦌ :=
  NatIso.ofComponents (fun b => (Over.isoMk
    (f := ((lastEndWords ⋙ middleFunctor fun _ => ⦋1⦌).obj b).unop)
    (g := ((letterLine.{1} ξ ⋙ (Over.map ((DeltaN.lift.{1} 2).map t)).op).obj b).unop)
    { hom := fun i => match i with
        | 0 => 𝟙 ⦋1⦌
        | 1 => 𝟙 b.unop
      inv := fun i => match i with
        | 0 => 𝟙 ⦋1⦌
        | 1 => 𝟙 b.unop
      hom_inv_id := by
        funext i
        match i with
        | 0 => rfl
        | 1 => rfl
      inv_hom_id := by
        funext i
        match i with
        | 0 => rfl
        | 1 => rfl } (by
      funext i
      match i with
      | 0 => exact (Category.id_comp _).trans h₀
      | 1 => exact (Category.id_comp _).trans (h₁ b.unop))).op) fun {b b'} f =>
        Quiver.Hom.unop_inj (Over.OverMorphism.ext (by
          funext i
          match i with
          | 0 => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
          | 1 => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))

/-- **The last letter of the middle part acts rigidly**, if the end of the second direction has
rigid carriers. -/
theorem HasRigidCarriers.isRigid_middle {V W : SSet.{1}} {w : W ⟶ V} (hw : IsCoCartesianFibration w)
    {D : NDelta.over.{1} ((wideShape 1).obj fun _ => ⦋1⦌) ⟶ V} {κ : Fin 2 → SimplexCategory}
    {t : κ ⟶ (wideShape 1).obj fun _ => ⦋1⦌} (h : HasRigidCarriers w (NDelta.overMap t ≫ D))
    {ξ : ⦋1⦌ ⟶ κ 0} (h₀ : ξ ≫ t 0 = 𝟙 ⦋1⦌)
    (h₁ : ∀ b : SimplexCategory, b.const (κ 1) 0 ≫ t 1 = b.const ⦋1⦌ 1) :
    IsRigid (lastEndWords ⋙ liftDiagram w (middleOver _ ≫ D)) := by
  have h₂ := (isRigid_liftDiagram_restrict hw D (Over.map ((DeltaN.lift.{1} 2).map t)).op _).1 (h ξ)
  rw [middleOver_eq, isRigid_liftDiagram_restrict hw]
  refine (isRigid_iff (Functor.whiskerRight (middleLineIso t h₀ h₁).hom (liftDiagram w D))
    (fun _ => quasicategory_liftDiagram hw _ _) (fun _ => quasicategory_liftDiagram hw _ _)
    fun k => ?_).1 h₂
  have := quasicategory_liftDiagram hw D ((letterLine.{1} ξ ⋙
    (Over.map ((DeltaN.lift.{1} 2).map t)).op).obj k)
  have := quasicategory_liftDiagram hw D ((lastEndWords ⋙ middleFunctor fun _ => ⦋1⦌).obj k)
  exact isEquivalence_of_isIso ((liftDiagram w D).mapIso ((middleLineIso t h₀ h₁).app k)).hom

/-! ## The cells of algebras with two multiplications -/

/-- The shape of the 2-morphisms, as a shape over the interval. -/
theorem middleShape_eq : ((wideShape 1).obj fun _ => ⦋1⦌) =
    (initFunctor 2).obj ((cellIndexFunctor 2 3).obj (⦋1⦌, ⦋0⦌)) :=
  funext fun i => by fin_cases i <;> rfl

/-- The 1-morphism at the end of a 2-morphism. -/
def endFace : bindingShape 1 0 ⟶ (cellIndexFunctor 2 3).obj (⦋1⦌, ⦋0⦌) := fun i =>
  match i with
  | 0 => 𝟙 ⦋1⦌
  | 1 => SimplexCategory.δ (n := 0) 0
  | 2 => 𝟙 ⦋0⦌

/-- The same, for the shapes over the interval. -/
def endPart : (initFunctor 2).obj (bindingShape 1 0) ⟶ (wideShape 1).obj fun _ => ⦋1⦌ := fun i =>
  match i with
  | 0 => 𝟙 ⦋1⦌
  | 1 => SimplexCategory.δ (n := 0) 0

/-- Equal shapes have equal coordinates. -/
theorem eqToHom_shape_apply {n : ℕ} {K K' : Fin n → SimplexCategory} (e : K = K') (i : Fin n) :
    (eqToHom e : K ⟶ K') i = eqToHom (congrFun e i) := by
  subst e
  rfl

/-- They agree. -/
theorem endPart_comp : endPart ≫ eqToHom middleShape_eq = (initFunctor 2).map endFace := by
  funext i
  refine (congrArg (endPart i ≫ ·) (eqToHom_shape_apply middleShape_eq i)).trans ?_
  match i with
  | 0 => rfl
  | 1 => rfl

/-- The middle part of the diagram of a 2-morphism. -/
def middleLine {V : SSet.{1}} (D : NDelta.over.{1} ((initFunctor 2).obj
    ((cellIndexFunctor 2 3).obj (⦋1⦌, ⦋0⦌))) ⟶ V) : NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ V :=
  middleOver _ ≫ NDelta.overMap (eqToHom middleShape_eq) ≫ D

/-- **The last letter of the middle part acts rigidly**, if the 1-morphism at the end has rigid
carriers. -/
theorem HasRigidCarriers.isRigid_middleLine {V W : SSet.{1}} {w : W ⟶ V}
    (hw : IsCoCartesianFibration w) {D : NDelta.over.{1} ((initFunctor 2).obj
      ((cellIndexFunctor 2 3).obj (⦋1⦌, ⦋0⦌))) ⟶ V}
    (h : HasRigidCarriers w (NDelta.overMap ((initFunctor 2).map endFace) ≫ D)) :
    IsRigid (lastEndWords ⋙ liftDiagram w (middleLine D)) := by
  refine HasRigidCarriers.isRigid_middle hw (t := endPart) (ξ := 𝟙 ⦋1⦌) ?_ (Category.id_comp _)
    fun b => ?_
  · rw [← Category.assoc, ← NDelta.overMap_comp, endPart_comp]
    exact h
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- The middle part of an algebra is an algebra. -/
theorem isCoCartesianEdge_middleLine {V B : SSet.{1}} {q : V ⟶ B} {D : NDelta.over.{1}
    ((initFunctor 2).obj ((cellIndexFunctor 2 3).obj (⦋1⦌, ⦋0⦌))) ⟶ V}
    (h : ∀ e, NDelta.IsInertEdge ((NDelta.overProj _).app _ e) → IsCoCartesianEdge q (D.app _ e))
    (e : (NDelta.over.{1} fun _ : Fin 1 => ⦋1⦌) _⦋1⦌)
    (he : NDelta.IsInertEdge ((NDelta.overProj _).app _ e)) :
    IsCoCartesianEdge q ((middleLine D).app _ e) := by
  refine h _ ((isInertEdge_intervalPair_iff _ ((lift (SSet.const middle) (𝟙 _)).app _ e)).2
    ⟨?_, he⟩)
  have e₁ : (SSet.const middle : (NDelta.over.{1} fun _ : Fin 1 => ⦋1⦌) ⟶ interval).app (op ⦋1⦌) e =
      interval.{1}.σ 0 middle :=
    congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => interval.{1}.map r.op middle) (Subsingleton.elim _ _)
  change NDelta.IsInertEdge ((NDelta.overProj _).app _ ((SSet.const middle : _ ⟶ interval).app _ e))
  rw [e₁, σ_naturality_apply]
  exact isInertEdge_degenerate _ _

end Supplements

end
