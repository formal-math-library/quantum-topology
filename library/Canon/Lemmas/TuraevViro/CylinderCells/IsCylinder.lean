/-
The operators of the cell decompositions of a cylinder.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Ground.Reorient
import Canon.Lemmas.StringNet.EdgeErasureLift
import Canon.Lemmas.StringNet.VertexErasureLift
import Canon.Lemmas.TuraevViro.CylinderCells.ChoiceFree
import Canon.Lemmas.TuraevViro.CylinderCells.CutOperator
import Canon.Lemmas.TuraevViro.CylinderCells.CylinderCut
import Canon.Lemmas.TuraevViro.CylinderCells.EdgeErasure.Operator
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.Operator
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.VertexStateSum

/-!
# The state sum of a cylinder does not depend on its cell decomposition

For every cell decomposition of the cylinder over a closed oriented surface that extends two
decompositions of the surface, the operator of the state sum is the operator of the cylinder.

## Main results

* `TuraevViro.IsCylinderCut.isOperator_iff`: the state sum of every decomposition.
-/

universe w s v u

namespace TuraevViro

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat BordismPresentation.StringNet CombinatorialMapB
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
  {D V E F D' V' E' F' : Type} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Δ : CellDecomposition σ M base}
  {Δ' : CellDecomposition σ M' base'}

/-- There is exactly one operator of the cylinder. -/
theorem existsUnique_isCylinderOperator (Δ : CellDecomposition σ M base)
    (Δ' : CellDecomposition σ M' base') (o : StringNet.Orientation M)
    (o' : StringNet.Orientation M') : ∃! f, IsCylinderOperator k r Dg Δ o Δ' o' f := by
  have : IsSphericalFusion k C := {}
  obtain ⟨π, B, -, -, -, -, -, -, h⟩ :=
    BordismPresentation.StringNets.groundSpace_cellDecomposition r Dg Δ o
  exact (h M' o' base' Δ').1

/-- When the state sum of a cobordism is the operator of the cylinder for some orientations of the
edges on the ends, it is for all. -/
theorem isOperator_of_exists {W : CombinatorialCobordism M M'}
    (h : ∃ o o' f, IsCylinderOperator k r Dg Δ o Δ' o' f ∧ W.IsOperator k r Dg f)
    {o : StringNet.Orientation M} {o' : StringNet.Orientation M'}
    {f : StringNet.stateSpace k C M o base →ₗ[k] StringNet.stateSpace k C M' o' base'}
    (hf : IsCylinderOperator k r Dg Δ o Δ' o' f) : W.IsOperator k r Dg f := by
  have : IsSphericalFusion k C := {}
  obtain ⟨o₀, o₀', f₀, h₀, hW⟩ := h
  have h₁ := (BordismPresentation.StringNets.isCylinderOperator_stateReorient_iff o o').2 h₀
  have h₂ := (CombinatorialCobordism.isOperator_stateReorient_iff o o').2 hW
  exact (congrArg (W.IsOperator k r Dg)
    ((existsUnique_isCylinderOperator Δ Δ' o o').unique h₁ hf)).mp h₂

/-- The moves inside do not change the operator of a cobordism. -/
theorem CombinatorialCobordism.IsErasure.isOperator_iff {W W' : CombinatorialCobordism M M'}
    (h : W.IsErasure W') {o : StringNet.Orientation M} {o' : StringNet.Orientation M'}
    {f : StringNet.stateSpace k C M o base →ₗ[k] StringNet.stateSpace k C M' o' base'} :
    W.IsOperator k r Dg f ↔ W'.IsOperator k r Dg f := by
  cases h with
  | vertex h hι he he' => exact isOperator_iff_of_isSubdivision h hι he he' k r Dg
  | edge h hι => exact isOperator_iff_of_isEdgeErasure hι h
  | face h hι => exact isOperator_iff_of_isFaceErasure hι h

/-- The state sum of a cell decomposition of the cylinder is an operator of the cylinder. -/
theorem IsCylinderCut.exists_isOperator {W : CombinatorialCobordism M M'}
    (hW : IsCylinderCut Δ Δ' W) :
    ∃ o o' f, IsCylinderOperator k r Dg Δ o Δ' o' f ∧ W.IsOperator k r Dg f := by
  induction hW with
  | @product D V E F _ M base Δ =>
    obtain ⟨⟨o⟩, -⟩ := StringNet.nonempty_orientation_and_firstSides M
    have : Finite F := Finite.of_surjective _ M.face_surjective
    exact ⟨o, o, _, .product Δ o, isOperator_product M o base k r Dg⟩
  | @glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Δ Δ₁ Δ₂ _ _ _ _ ih ih' =>
    obtain ⟨o, o₁, f, hf, hfW⟩ := ih
    obtain ⟨o₁', o₂, g, hg, hgW⟩ := ih'
    obtain ⟨g', hg', -⟩ := existsUnique_isCylinderOperator (k := k) (C := C) (r := r) (Dg := Dg)
      Δ₁ Δ₂ o₁ o₂
    exact ⟨o, o₂, g' ∘ₗ f, .glue hf hg', hfW.trans (isOperator_of_exists ⟨_, _, _, hg, hgW⟩ hg')⟩
  | @eraseVertex _ _ _ F _ _ _ F' _ _ M M' _ _ _ _ _ _ h _ he hb hι =>
    have : Finite F := Finite.of_surjective _ M.face_surjective
    have : Finite F' := Finite.of_surjective _ M'.face_surjective
    obtain ⟨⟨o'⟩, -⟩ := StringNet.nonempty_orientation_and_firstSides M'
    have ho := StringNet.liftOrientation_apply h o'
    exact ⟨_, o', _, .eraseVertex h ho hb hι, isOperator_eraseVertexStateSum k r Dg h ho hb he⟩
  | @addVertex _ _ _ F _ _ _ F' _ _ M M' _ _ _ _ _ _ h _ he hb hι =>
    have : Finite F := Finite.of_surjective _ M.face_surjective
    have : Finite F' := Finite.of_surjective _ M'.face_surjective
    obtain ⟨⟨o'⟩, -⟩ := StringNet.nonempty_orientation_and_firstSides M'
    have ho := StringNet.liftOrientation_apply h o'
    exact ⟨o', _, _, .addVertex h ho hb hι, isOperator_addVertexStateSum k r Dg h ho hb he⟩
  | @eraseEdge _ _ _ _ _ _ _ F' _ _ M M' _ _ _ _ _ _ h hd hd' hb hι =>
    have : Finite F' := Finite.of_surjective _ M'.face_surjective
    obtain ⟨⟨o⟩, -⟩ := StringNet.nonempty_orientation_and_firstSides M
    exact ⟨o, StringNet.restrictOrientation h o, _, .eraseEdge h (fun _ => rfl) hd hd' hb hι,
      CombinatorialCobordism.isOperator_eraseEdgeStateSum hd hd' h (fun _ => rfl) hb⟩
  | @addEdge _ _ _ _ _ _ _ F' _ _ M M' _ _ _ _ _ _ h hd hd' hb hι =>
    have : Finite F' := Finite.of_surjective _ M'.face_surjective
    obtain ⟨⟨o⟩, -⟩ := StringNet.nonempty_orientation_and_firstSides M
    exact ⟨StringNet.restrictOrientation h o, o, _, .addEdge h (fun _ => rfl) hd hd' hb hι,
      CombinatorialCobordism.isOperator_addEdgeStateSum hd hd' h (fun _ => rfl) hb⟩
  | @ofIsEmpty _ _ E F _ _ E' F' _ _ _ _ M M' base base' Δ Δ' hS =>
    obtain ⟨⟨o⟩, -⟩ := StringNet.nonempty_orientation_and_firstSides M
    obtain ⟨⟨o'⟩, -⟩ := StringNet.nonempty_orientation_and_firstSides M'
    have : IsEmpty F := Function.isEmpty (Function.surjInv M.face_surjective)
    have : IsEmpty E' := Function.isEmpty (Function.surjInv M'.edge_surjective)
    have : IsEmpty F' := Function.isEmpty (Function.surjInv M'.face_surjective)
    obtain ⟨f, hf⟩ := BordismPresentation.StringNets.exists_labelIncl_eq_of_isEmpty k (C := C) M o
      base M' o' base'
    exact ⟨o, o', f, .empty Δ o Δ' o' f hS hf,
      CombinatorialCobordism.isOperator_ofIsEmpty k r Dg f hf⟩
  | move _ h ih =>
    obtain ⟨o, o', f, hf, hW⟩ := ih
    exact ⟨o, o', f, hf, h.elim (fun h => h.isOperator_iff.1 hW) fun h => h.isOperator_iff.2 hW⟩

/-- **The state sum of the cylinder does not depend on its cell decomposition**: for every one that
extends the decompositions `Δ` and `Δ'` of the surface it is the operator of the cylinder. -/
theorem IsCylinderCut.isOperator_iff {W : CombinatorialCobordism M M'} (hW : IsCylinderCut Δ Δ' W)
    {o : StringNet.Orientation M} {o' : StringNet.Orientation M'}
    {f : StringNet.stateSpace k C M o base →ₗ[k] StringNet.stateSpace k C M' o' base'} :
    W.IsOperator k r Dg f ↔ IsCylinderOperator k r Dg Δ o Δ' o' f := by
  refine ⟨fun h => ?_, isOperator_of_exists hW.exists_isOperator⟩
  obtain ⟨g, hg, -⟩ := existsUnique_isCylinderOperator (k := k) (C := C) (r := r) (Dg := Dg)
    Δ Δ' o o'
  rwa [h.unique (isOperator_of_exists hW.exists_isOperator hg)]

end TuraevViro
