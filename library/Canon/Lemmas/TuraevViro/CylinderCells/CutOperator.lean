/-
Edges drawn on the ends of a combinatorial cobordism.
-/
import Canon.Lemmas.StringNet.EdgeMoveCylinder
import Canon.Lemmas.TuraevViro.CylinderCells.CutSourceSum
import Canon.Lemmas.TuraevViro.CylinderCells.CutTargetSum
import Canon.Lemmas.TuraevViro.CylinderCells.Product.Identity

/-!
# The operator when an edge is drawn on an end of a cobordism

When an edge is drawn on one of the two surfaces of a combinatorial cobordism, its operator is
composed with the operator that adds the edge or erases it.

## Main results

* `TuraevViro.CombinatorialCobordism.IsOperator.cutTarget`, `IsOperator.cutSource`: an edge on the
  second or the first surface.
* `TuraevViro.CombinatorialCobordism.isOperator_addEdgeStateSum`, `isOperator_eraseEdgeStateSum`: an
  edge on an end of a cylinder.
-/

universe w v u

namespace TuraevViro.CombinatorialCobordism

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StringNet CombinatorialMapB

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D' V' E' F' : Type} [Finite D₁] [Finite D₂] [Finite D']
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {N' : CombinatorialMapB D' V' E' F'} {W : CombinatorialCobordism N₁ N₂}
  {o₁ : Orientation N₁} {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}}
  {o₂ : Orientation N₂} {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}}
  {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i}}
  {Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}}
  {o' : Orientation N'} {b' : {s : F' → D' // ∀ f, N'.face (s f) = f}} {d : D'}
  (hd : b'.1 (N'.face d) = d) (hd' : b'.1 (N'.face (N'.flip d)) = N'.flip d)

/-- **An edge drawn on the second surface** of a cobordism. -/
theorem IsOperator.cutTarget
    {f : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂}
    (hf : W.IsOperator k r Dg f) {ι : D₂ → D'} (h : N'.IsEdgeErasure N₂ ι d)
    (ho : ∀ x, o₂.1 x = o'.1 (ι x)) (hbase : ∀ f, ι (b₂.1 f) = (N'.rot⁻¹ * N'.flip) d ∨
      b'.1 (N'.face (ι (b₂.1 f))) = ι (b₂.1 f)) :
    (W.cutTarget h).IsOperator k r Dg (b₂ := b')
      (weightedAddEdge k h ho hd hd' hbase b₂.2 r.1 ∘ₗ f) := by
  obtain ⟨o, b, hW, rfl⟩ := hf
  obtain ⟨q, s, H, hC⟩ := exists_restricts_cutTarget hW h ho hd hd' hbase
  exact ⟨q, s, hC, (operatorOf_cutTarget hW k r Dg h ho hd hd' hbase H hC).symm⟩

/-- **An edge drawn on the first surface** of a cobordism. -/
theorem IsOperator.cutSource
    {f : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂}
    (hf : W.IsOperator k r Dg f) {ι : D₁ → D'} (h : N'.IsEdgeErasure N₁ ι d)
    (ho : ∀ x, o₁.1 x = o'.1 (ι x)) (hbase : ∀ f, ι (b₁.1 f) = (N'.rot⁻¹ * N'.flip) d ∨
      b'.1 (N'.face (ι (b₁.1 f))) = ι (b₁.1 f)) :
    (W.cutSource h).IsOperator k r Dg (b₁ := b')
      (f ∘ₗ weightedEraseEdge k h ho hd hd' hbase b₁.2 r.1) := by
  obtain ⟨o, b, hW, rfl⟩ := hf
  obtain ⟨q, s, H, hC⟩ := exists_restricts_cutSource hW h ho hd hd' hbase
  exact ⟨q, s, hC, (operatorOf_cutSource hW k r Dg h ho hd hd' hbase H hC).symm⟩

section Cylinder

variable [Finite F₁] {ι : D₁ → D'} (h : N'.IsEdgeErasure N₁ ι d)
  (ho : ∀ x, o₁.1 x = o'.1 (ι x)) (hbase : ∀ f, ι (b₁.1 f) = (N'.rot⁻¹ * N'.flip) d ∨
    b'.1 (N'.face (ι (b₁.1 f))) = ι (b₁.1 f))

/-- **An edge drawn on the second end of a cylinder**: the operator is the state sum of the cylinder
to the surface with the edge. -/
theorem isOperator_addEdgeStateSum :
    ((CombinatorialCobordism.product N₁).cutTarget h).IsOperator k r Dg
      (addEdgeStateSum k h ho hd hd' hbase b₁.2 r :
        surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N' o' b') :=
  (isOperator_product N₁ o₁ b₁ k r Dg).cutTarget hd hd' h ho hbase

/-- **An edge drawn on the first end of a cylinder**: the operator is the state sum of the cylinder
to the surface without the edge. -/
theorem isOperator_eraseEdgeStateSum :
    ((CombinatorialCobordism.product N₁).cutSource h).IsOperator k r Dg
      (eraseEdgeStateSum k h ho hd hd' hbase b₁.2 r :
        surfaceStateSpace k C N' o' b' →ₗ[k] surfaceStateSpace k C N₁ o₁ b₁) :=
  (congrArg (IsOperator k r Dg _) (weightedEraseEdge_comp_weightedCylinderSum k h ho b'.2 hd hd'
    hbase b₁.2 r.1 fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i))).mpr
      ((isOperator_product N₁ o₁ b₁ k r Dg).cutSource hd hd' h ho hbase)

end Cylinder

end TuraevViro.CombinatorialCobordism
