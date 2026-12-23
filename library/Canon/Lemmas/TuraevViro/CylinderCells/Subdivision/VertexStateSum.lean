/-
The state sums of the cylinders between two cell decompositions of a surface that differ by a vertex
of valency two.
-/
import Canon.Lemmas.StringNet.VertexMoveFixed
import Canon.Lemmas.StringNet.VertexMoveStateSum
import Canon.Lemmas.TuraevViro.CylinderCells.Product.Identity
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.EndOperator

/-!
# The state sum of a product with a vertex of valency two on one end

When a vertex of valency two is drawn on one end of the product of a surface with an interval, the
operator of this cobordism is the state sum of the cylinder from one decomposition of the surface
to the other.

## Main results

* `TuraevViro.isOperator_addVertexStateSum`: a new vertex on the second surface.
* `TuraevViro.isOperator_eraseVertexStateSum`: a new vertex on the first surface.
-/

universe w v u

namespace TuraevViro

open CategoryTheory MonoidalCategory TensorCat StringNet Bundle CombinatorialCobordism

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (TensorCat.SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : TensorCat.SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
  {D V E F D' V' E' F' : Type} [Finite D] [Finite D'] [Finite F] [Finite F']
  {N : CombinatorialMapB D V E F} {N' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation N} {o' : Orientation N'} {b : {s : F → D // ∀ f, N.face (s f) = f}}
  {b' : {s : F' → D' // ∀ f, N'.face (s f) = f}} (h : N.IsVertexErasure N' ι d)
  (ho : ∀ x, o'.1 x = o.1 (ι x)) (hb : ∀ f, b.1 (N.face (ι (b'.1 f))) = ι (b'.1 f)) {e : E'}
  (he : ∀ x, N'.edge x = e ↔ N.flip (ι x) ∉ Set.range ι)

/-- The product with a new vertex on the second surface has the state sum of the cylinder to the
decomposition with one more vertex. -/
theorem isOperator_addVertexStateSum :
    ((product N').subdivideTarget h.isSubdivision he).IsOperator k r Dg
      (addVertexStateSum k h ho hb b'.2 r Dg :
        surfaceStateSpace k C N' o' b' →ₗ[k] surfaceStateSpace k C N o b) := by
  have h' : addVertexStateSum k h ho hb b'.2 r Dg =
      weightedAddVertex k h ho hb b'.2 r.1 Dg.1 ∘ₗ weightedCylinderSum k N' o' b'.1 r.1 :=
    weightedCylinderSum_comp_weightedAddVertex_comp_weightedCylinderSum k h ho hb b'.2 b.2 r.1
      (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) Dg.1
      (sq_eq_finsum_scalarDim_sq k Dg.2)
  rw [h']
  exact (isOperator_product N' o' b' k r Dg).subdivideTarget h ho hb he

/-- The product with a new vertex on the first surface has the state sum of the cylinder to the
decomposition with this vertex erased. -/
theorem isOperator_eraseVertexStateSum :
    ((product N').subdivideSource h.isSubdivision he).IsOperator k r Dg
      (eraseVertexStateSum k h ho hb b'.2 r Dg :
        surfaceStateSpace k C N o b →ₗ[k] surfaceStateSpace k C N' o' b') := by
  rw [eraseVertexStateSum_eq_weightedEraseVertex_comp k h ho b.2 hb b'.2 r Dg,
    weightedEraseVertex_comp_weightedCylinderSum k h ho b.2 hb b'.2 r.1
      (fun i => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) Dg.1]
  exact (isOperator_product N' o' b' k r Dg).subdivideSource h ho hb he

end TuraevViro
