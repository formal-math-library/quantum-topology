import Canon.Lemmas.StringNet.LoopSlide
import Canon.Lemmas.StringNet.SphericalFusion
import Canon.StringNet.Loop
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The maps of the cells of a cylinder

Let `M` be a combinatorial map, the combinatorial form of a cell decomposition `Δ` of a closed
oriented surface, and let `C` be a pivotal fusion category. The state sum of the cylinder over
the surface, with the product decomposition, is built from two linear maps between tensor
products over the faces of spaces of vertex colours, defined here: the prisms over the faces
add a loop around every vertex, and the vertical 2-cells over the edges change the colours of
the strands by the canonical elements of the trace pairings.

## Main definitions

* `StringNet.loopsTensor`: the vertex colours of the graph with a loop around every vertex, as a
  linear map of the vertex colours of the graph.
* `StringNet.project`: the change of the colours of the strands of a coloured graph by the
  canonical element of the trace pairing on every strand.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat TensorNetwork StateSum
open scoped TensorProduct

section Sign

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The action of a pair of morphisms `β : X ⟶ Y` and `γ : Y ⟶ X` on a signed strand of colour
`X`: the morphism `β` for the sign `true`, and the dual `Xᘁ ⟶ Yᘁ` of `γ` for the sign
`false`. -/
def signedMap : ∀ (b : Bool) {X Y : C} (_ : X ⟶ Y) (_ : Y ⟶ X), signed b X ⟶ signed b Y
  | true, _, _, β, _ => β
  | false, _, _, _, γ => γᘁ

end Sign

section Loops

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The vertex colours of the graph with a loop coloured `a v` around every vertex `v`, as a
linear map of the vertex colours of the graph on the tensor product over the faces. -/
noncomputable def loopsTensor (a : V → C) (X : E → C) :
    (⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base X f)) →ₗ[k]
      ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base (loopColour o a X) f) :=
  PiTensorProduct.map fun f =>
    { toFun := cornerVertex o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f
      map_add' := cornerVertex_add o base a _ X f
      map_smul' := cornerVertex_smul o base a _ X f }

end Loops

section Project

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- A family of morphisms `X ⟶ Y` of a pivotal fusion category which has a dual family of
morphisms `Y ⟶ X` for the trace pairing `(β, γ) ↦ tr (β ≫ γ)`. -/
noncomputable def traceBasis (X Y : C) : Fin (Module.finrank k (X ⟶ Y)) → (X ⟶ Y) :=
  Classical.choose (exists_isDualPair_scalarTraceForm k ‹_› X Y)

/-- The family of morphisms `Y ⟶ X` dual to the family `StringNet.traceBasis` for the trace
pairing. -/
noncomputable def traceDualBasis (X Y : C) : Fin (Module.finrank k (X ⟶ Y)) → (Y ⟶ X) :=
  Classical.choose (Classical.choose_spec (exists_isDualPair_scalarTraceForm k ‹_› X Y))

/-- The change of the colours of the strands of a coloured graph from `X` to `Y` by the
canonical element of the trace pairing on every strand, as a linear map on the tensor product
over the faces of the spaces of vertex colours. It is the sum, over the choices for every edge
`e` of a member `β e : X e ⟶ Y e` of a family with a dual family for the trace pairing, with
dual member `γ e : Y e ⟶ X e`, of the composition of the vertex colours with `β e` at the end of
the strand across `e` where it leaves a face with the colour `X e`, and with the dual of `γ e`
at the end where it leaves a face with the dual colour. -/
noncomputable def project (X Y : E → C) :
    (⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base X f)) →ₗ[k]
      ⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base Y f) :=
  ∑ᶠ α : ∀ e, Fin (Module.finrank k (X e ⟶ Y e)),
    PiTensorProduct.map fun f => Linear.rightComp k (𝟙_ C)
      (listMap (fun d => signedMap (o.1 d)
          (traceBasis k (X (M.edge d)) (Y (M.edge d)) (α (M.edge d)))
          (traceDualBasis k (X (M.edge d)) (Y (M.edge d)) (α (M.edge d))))
        (walk M (base f)))

end Project

end StringNet
