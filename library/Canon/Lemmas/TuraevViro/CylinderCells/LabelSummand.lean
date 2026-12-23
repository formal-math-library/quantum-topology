/-
The terms of the operator of a combinatorial cobordism on the summands of the state space.
-/
import Canon.Lemmas.StringNet.StateSpace
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.LabelHom

/-!
# The terms of the operator of a cobordism

The operator of a combinatorial cobordism is a sum over the labels of its edges. The term of a
labelling sends the summand of the labels on the first surface to that of the labels on the second,
and the other summands to zero.

## Main results

* `TuraevViro.CombinatorialCobordism.labelOperator_labelIncl`: the value on the summand.
* `TuraevViro.CombinatorialCobordism.labelOperator_labelIncl_of_ne`: the other summands.
* `TuraevViro.CombinatorialCobordism.operatorOf_apply`: the operator as a sum over the labels.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat StringNet
open scoped TensorProduct DirectSum

namespace TuraevViro.CombinatorialCobordism

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {W : CombinatorialCobordism N₁ N₂} {o : W.manifold.EdgeOrientation} {b : W.manifold.FirstSides}
  {o₁ : Orientation N₁} {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}}
  {o₂ : Orientation N₂} {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}}
  (hW : W.Restricts o b o₁ b₁ o₂ b₂)
  (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The term of a labelling on the summand of its labels on the first surface. -/
theorem labelOperator_labelIncl {l : W.manifold.toCellGluing.MEdge → SimpleClass C}
    {l₁ : E₁ → SimpleClass C} {l₂ : E₂ → SimpleClass C}
    (h₁ : (fun e => l (W.source.edge e).1) = l₁) (h₂ : (fun e => l (W.target.edge e).1) = l₂)
    (x : ⨂[k] f : F₁, (𝟙_ C ⟶ boundaryWord N₁ o₁ b₁.1 (fun e => (l₁ e).out) f)) :
    labelOperator hW k l (labelIncl k C N₁ o₁ b₁.1 l₁ x) =
      labelIncl k C N₂ o₂ b₂.1 l₂
        (labelHom hW k (congrArg (fun l e => (l e).out) h₁) (congrArg (fun l e => (l e).out) h₂)
          (W.manifold.labelledInvariant k o b fun e => (l e).out) x) := by
  classical
  subst h₁ h₂
  exact congrArg (fun y => labelIncl k C N₂ o₂ b₂.1 (fun e => l (W.target.edge e).1)
    (labelHom hW k rfl rfl (W.manifold.labelledInvariant k o b fun e => (l e).out) y))
      (labelProj_labelIncl_self _ x)

/-- The term of a labelling vanishes on the other summands. -/
theorem labelOperator_labelIncl_of_ne {l : W.manifold.toCellGluing.MEdge → SimpleClass C}
    {l₁ : E₁ → SimpleClass C} (h₁ : (fun e => l (W.source.edge e).1) ≠ l₁)
    (x : ⨂[k] f : F₁, (𝟙_ C ⟶ boundaryWord N₁ o₁ b₁.1 (fun e => (l₁ e).out) f)) :
    labelOperator hW k l (labelIncl k C N₁ o₁ b₁.1 l₁ x) = 0 := by
  refine (congrArg (fun y => labelIncl k C N₂ o₂ b₂.1 (fun e => l (W.target.edge e).1)
    (labelHom hW k rfl rfl (W.manifold.labelledInvariant k o b fun e => (l e).out) y))
      (labelProj_labelIncl_of_ne h₁.symm x)).trans ?_
  exact (congrArg _ (map_zero _)).trans (map_zero _)

/-- The value of the operator as a sum over the labels. -/
theorem operatorOf_apply
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
    (x : surfaceStateSpace k C N₁ o₁ b₁) : operatorOf hW k r Dg x =
      Dg.1⁻¹ ^ W.manifold.twiceVertexNumber •
        ∑ᶠ l, (∏ᶠ e, W.manifold.edgeWeight k r.1 l e) • labelOperator hW k l x := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  exact congrArg (Dg.1⁻¹ ^ W.manifold.twiceVertexNumber • ·) (map_finsum
    (f := fun l : W.manifold.toCellGluing.MEdge → SimpleClass C =>
      (∏ᶠ e, W.manifold.edgeWeight k r.1 l e) • labelOperator hW k l)
    (LinearMap.applyₗ (M₂ := surfaceStateSpace k C N₂ o₂ b₂) x) (Set.toFinite _))

end TuraevViro.CombinatorialCobordism
