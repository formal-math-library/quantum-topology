import Canon.Lemmas.TuraevViro.Extended.Contraction
import Canon.StringNet.Cylinder

/-!
# The cylinder over a closed surface as a state sum

The operator `StringNet.cylinderStateSum` adds a loop around every vertex and changes the colours of
the strands.  The Turaev–Viro state sum of the cylinder, with its product decomposition, is a sum
over labels of products of the vectors of the prisms, contracted along the vertical 2-cells, and the
vector of a prism is given by the values of the graph dual to its boundary.  The two agree.

## Main results

* `StringNet.cylinderStateSum_tprod_eq_stateSum`: the operator is the state sum of the prisms.
-/

universe w v u t

namespace StringNet

open CategoryTheory hiding SimpleClass
open MonoidalCategory PivotalCategoryB TensorCat TuraevViro.Cylinder
open scoped TensorProduct

/-- **The operator of the cylinder over a closed surface is the state sum of its prisms.**  For the
labels `l` at the bottom, `l'` at the top and `κ` on the vertical edges let `v l' κ e` be dual bases
of the spaces of the two sides of the vertical 2-cell over the edge `e`; they exist by
`TuraevViro.Cylinder.exists_dualBases_verticalGraph`.  The vector `z l' κ s f` of the prism over
`f` is the one whose pairings with the vectors `ψ` at the top are the values of the graph dual to
the boundary of the prism, with `φ f` at the bottom and the members `s` of the bases on its
vertical 2-cells.  Contracted along the vertical 2-cells and summed over the labels, with the
dimension of the label of an interior edge, a square root of it on the boundary and the inverse of
the global dimension for every vertex of the surface, these vectors give the operator. -/
theorem cylinderStateSum_tprod_eq_stateSum (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSphericalFusion k C] {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (o : Orientation M) (base : {b : F → D // ∀ f, M.face (b f) = f}) [Fintype E] [DecidableEq E]
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})
    (l : E → SimpleClass C) {ι : (E → SimpleClass C) → (V → SimpleClass C) → E → Type*}
    [∀ l' κ e, Fintype (ι l' κ e)]
    (v : ∀ l' κ e, ι l' κ e → ∀ d, VertexSpace
      (verticalEnds M o (fun e => (l e).out) (fun x => (κ x).out) (fun e => (l' e).out) d))
    (hv : ∀ l' κ d, o.1 d = true →
      (∀ x, ∑ i, reshetikhinTuraevWithArcs k
          (verticalGraph M o _ _ _ d x (v l' κ (M.edge d) i (M.flip d))) •
        v l' κ (M.edge d) i d = x) ∧
      ∀ y, ∑ i, reshetikhinTuraevWithArcs k
          (verticalGraph M o _ _ _ d (v l' κ (M.edge d) i d) y) •
        v l' κ (M.edge d) i (M.flip d) = y)
    (φ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 (fun e => (l e).out) f) :
    ∃ z : ∀ l' κ, (∀ e, ι l' κ e) →
        ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 (fun e => (l' e).out) f,
      (∀ l' κ s f x, x = z l' κ s f ↔ ∀ ψ,
        reshetikhinTuraevWithArcs k
            (faceGraph _ (x ≫ (TuraevViro.Cylinder.wordIso M o _ _).hom) ψ) =
          reshetikhinTuraevWithArcs k (dualGraph M o _ _ _ none (base.1 f)
            (φ f ≫ (TuraevViro.Cylinder.wordIso M o _ _).hom)
            (fun d => v l' κ (M.edge d) (s (M.edge d)) d) ψ)) ∧
      cylinderStateSum k M o base r (labelIncl k C M o base.1 l (⨂ₜ[k] f, φ f)) =
        (∑ᶠ i : SimpleClass C, scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
          ∑ᶠ l' : E → SimpleClass C, ∑ᶠ κ : V → SimpleClass C,
            ((∏ᶠ x, scalarDim k (κ x).out) * ∏ᶠ e, r.1 (l e) * r.1 (l' e)) •
              ∑ s, labelIncl k C M o base.1 l' (⨂ₜ[k] f, z l' κ s f) :=
  cylinderOperator_tprod_eq_stateSum k M o base (fun _ => none) ⟨r.1, r.2.1⟩ l v hv φ

end StringNet
