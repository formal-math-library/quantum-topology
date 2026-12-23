/-
The state sum of a decomposed cylinder over the empty surface.
-/
import Canon.Lemmas.Triangulation.Realization
import Canon.Lemmas.TuraevViro.CylinderCells.CylinderSumMoves

/-!
# The cylinder over the empty surface

A polytope decomposition of the cylinder over the empty surface arises by moves from a cobordism
without cells, so its state sum is the operator of the cylinder.

## Main results

* `TuraevViro.DecomposedCylinder.IsPolytopeDecomposition.isCylinderSum_of_isEmpty`
-/

universe w s v u

namespace TuraevViro.DecomposedCylinder

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat BordismPresentation.StringNet
open scoped Manifold

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsAlgClosed k] [CharZero k] [IsSpherical C] [IsFusion k C]
  {r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i}}
  {Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}}
  {S : Type s} [TopologicalSpace S] [IsEmpty S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {X : DecomposedCylinder σ}

/-- **The state sum over the empty surface.** -/
theorem IsPolytopeDecomposition.isCylinderSum_of_isEmpty (hX : X.IsPolytopeDecomposition) :
    IsCylinderSum r Dg X.source X.target X.cobordism := by
  obtain ⟨Y, T, v, -, hY⟩ := hX
  have hD : IsEmpty Y.D := ⟨fun x => isEmptyElim (Y.source.point (Y.M.vert x))⟩
  have hD' : IsEmpty Y.D' := ⟨fun x => isEmptyElim (Y.target.point (Y.M'.vert x))⟩
  have hW : IsEmpty (Σ p, Y.cobordism.manifold.Dart p) :=
    ⟨fun d => isEmptyElim (T.toHomeomorph (T.complex.vertex (v d 0))).1⟩
  have : IsEmpty (Σ p, (CombinatorialCobordism.ofIsEmpty Y.M Y.M').manifold.Dart p) :=
    ⟨fun d => d.1.elim⟩
  have hR : Y.cobordism.IsRenaming (.ofIsEmpty Y.M Y.M') :=
    ⟨.equivOfIsEmpty _ _, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  have h : IsCylinderSum r Dg Y.source Y.target (.ofIsEmpty Y.M Y.M') :=
    (IsCylinderCut.ofIsEmpty Y.source Y.target inferInstance).exists_isOperator
  exact (isCylinderSum_iff_of_eqvGen hY).1 ((Erases.rename hR).isCylinderSum_iff.2 h)

end TuraevViro.DecomposedCylinder
