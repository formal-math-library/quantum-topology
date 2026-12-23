/-
The operators of the polytope decompositions of a cylinder.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.EmptySurface
import Canon.Lemmas.TuraevViro.CylinderCells.Proofs.CommonSubdivision
import Canon.Lemmas.TuraevViro.CylinderCells.Proofs.OfHasCylinder
import Canon.Lemmas.TuraevViro.CylinderCells.Proofs.PrismCylinder

/-!
# The state sum of a cylinder does not depend on its polytope decomposition

Theorem 3.4 of Balsam and Kirillov for the cylinder over a closed oriented surface.

A triangulation of the cylinder and the prism over a triangulation of the surface have a common
subdivision, and the way from one to the other consists of moves M1, M2 and M3.  The prism becomes
the product over the surface by such moves, and all of them keep the state sum.

## Main results

* `TuraevViro.DecomposedCylinder.IsPolytopeDecomposition.isOperator_iff`
* `TuraevViro.DecomposedCylinder.IsPolytopeDecomposition.isOperator_cylinderStateSum`,
  `isOperator_eraseEdgeStateSum`, `isOperator_addEdgeStateSum`, `isOperator_eraseVertexStateSum` and
  `isOperator_addVertexStateSum`: ends that are equal or differ by one edge or one vertex.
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
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- **The state sum of a cylinder does not depend on its polytope decomposition**: for every one it
is the operator of the cylinder between the decompositions of the ends. -/
theorem IsPolytopeDecomposition.isOperator_iff {X : DecomposedCylinder σ}
    (hX : X.IsPolytopeDecomposition) {o : StringNet.Orientation X.M}
    {o' : StringNet.Orientation X.M'}
    {f : StringNet.stateSpace k C X.M o X.base →ₗ[k] StringNet.stateSpace k C X.M' o' X.base'} :
    X.cobordism.IsOperator k r Dg f ↔ IsCylinderOperator k r Dg X.source o X.target o' f := by
  refine IsCylinderSum.isOperator_iff ?_
  obtain _ | _ := isEmpty_or_nonempty S
  · exact hX.isCylinderSum_of_isEmpty
  obtain ⟨Y, T, v, hY, hYX⟩ := hX
  obtain ⟨Q, hQ, hT⟩ := hY.exists_hasCylinder
  have hq (X Y : DecomposedCylinder σ) (h : X.Erases Y) := h.isCylinderSum_iff (r := r) (Dg := Dg)
  exact (isCylinderSum_iff_of_eqvGen hYX).1 (hY.of_hasCylinder_closeUp hq isLowerSet_endFaces
    empty_mem_endFaces (hT _ hq (hasCylinder_prism hQ isLowerSet_endFaces empty_mem_endFaces
      fun _ => mem_endFaces_prismTriangulation_iff)))

section Moves

variable {D V E F D' V' E' F' : Type} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition σ M base}
  {Δ' : CellDecomposition σ M' base'} {o : StringNet.Orientation M} {o' : StringNet.Orientation M'}

/-- **The product decomposition may be replaced by any other one.** -/
theorem IsPolytopeDecomposition.isOperator_cylinderStateSum {W : CombinatorialCobordism M M}
    (hW : IsPolytopeDecomposition ⟨Δ, Δ, W⟩) :
    W.IsOperator k r Dg (StringNet.cylinderStateSum (C := C) k M o base r) :=
  hW.isOperator_iff.2 (.product Δ o)

variable {ι : D' → D} {d : D} (ho : ∀ x, o'.1 x = o.1 (ι x)) (hΔ : Extends Δ' Δ ι)
include hΔ

section Edge

variable (h : M.IsEdgeErasure M' ι d) (hd : base.1 (M.face d) = d)
  (hd' : base.1 (M.face (M.flip d)) = M.flip d)
  (hb : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d ∨
    base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f))

/-- The second end has one edge less. -/
theorem IsPolytopeDecomposition.isOperator_eraseEdgeStateSum {W : CombinatorialCobordism M M'}
    (hW : IsPolytopeDecomposition ⟨Δ, Δ', W⟩) :
    W.IsOperator k r Dg (StringNet.eraseEdgeStateSum (C := C) k h ho hd hd' hb base'.2 r) :=
  hW.isOperator_iff.2 (.eraseEdge h ho hd hd' hb hΔ)

/-- The second end has one edge more. -/
theorem IsPolytopeDecomposition.isOperator_addEdgeStateSum {W : CombinatorialCobordism M' M}
    (hW : IsPolytopeDecomposition ⟨Δ', Δ, W⟩) :
    W.IsOperator k r Dg (StringNet.addEdgeStateSum (C := C) k h ho hd hd' hb base'.2 r) :=
  hW.isOperator_iff.2 (.addEdge h ho hd hd' hb hΔ)

end Edge

variable (h : M.IsVertexErasure M' ι d)
  (hb : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f))

/-- The second end has one vertex less. -/
theorem IsPolytopeDecomposition.isOperator_eraseVertexStateSum {W : CombinatorialCobordism M M'}
    (hW : IsPolytopeDecomposition ⟨Δ, Δ', W⟩) :
    W.IsOperator k r Dg (StringNet.eraseVertexStateSum (C := C) k h ho hb base'.2 r Dg) :=
  hW.isOperator_iff.2 (.eraseVertex h ho hb hΔ)

/-- The second end has one vertex more. -/
theorem IsPolytopeDecomposition.isOperator_addVertexStateSum {W : CombinatorialCobordism M' M}
    (hW : IsPolytopeDecomposition ⟨Δ', Δ, W⟩) :
    W.IsOperator k r Dg (StringNet.addVertexStateSum (C := C) k h ho hb base'.2 r Dg) :=
  hW.isOperator_iff.2 (.addVertex h ho hb hΔ)

end Moves

end TuraevViro.DecomposedCylinder
