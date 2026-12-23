import Canon.Lemmas.StringNet.CylinderCells
import Canon.StringNet.ExtendedStateSpace

/-!
# The cells of the cylinder over an extended surface

An extended surface is a closed oriented surface with embedded discs, each with a marked point on
its boundary and coloured by an object of the Drinfeld centre of a pivotal fusion category `C`.
For a cell decomposition in which the embedded discs are 2-cells and the marked points are
vertices, the cylinder over the surface has a prism over every ordinary 2-cell, a tube over every
embedded disc, a vertical 2-cell over every edge and a vertical edge over every vertex. This file
defines the linear maps that the Turaev–Viro state sum assigns to these cells. A tube differs
from the prism over an ordinary 2-cell in one place: the dual edge across the longitude, which
is part of the loop around the marked point, crosses the arc coloured by the colour of the
tube, and the crossing is the half-braiding.

The crossing is the one of the string nets on the extended surface
(`StringNet.discCornerDress`, in `Canon/StringNet/ExtendedClosedSpace.lean`), for the dual
colour, whose strand from the marked point to the vertex is the leg of the vertex here: the
tube over an embedded disc acts on the vertex colour of the disc as the loop around the marked
point acts on the vertex of a string net.

## Main definitions

* `StringNet.discMap`, `StringNet.discDressWord`: a morphism acting on the sides of a 2-cell
  behind the leg to the marked point, and the vertex colour of a 2-cell dressed by strands
  between its legs, the first of which crosses the leg to the marked point.
* `StringNet.discCornerVertex`: the vertex colour of a 2-cell of an extended surface with a
  loop around every vertex; for an embedded disc the loop around the marked point crosses the
  leg of the disc.
* `StringNet.discLoopsTensor`: the prisms and the tubes, on the tensor product over the 2-cells.
* `StringNet.discProject`: the vertical 2-cells, the change of the colours of the strands.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open scoped TensorProduct

section Disc

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t}

/-- A morphism between the words of the sides of a 2-cell, acting behind the leg to the
marked point when the 2-cell is an embedded disc. -/
def discMap : ∀ (y : Option (Center C)) {W W' : C} (_ : W ⟶ W'), discWord y W ⟶ discWord y W'
  | none, _, _, g => g
  | some y, _, _, g => y.1 ◁ g

/-- The vertex colour of a 2-cell dressed by strands between consecutive legs, as in
`StringNet.dressWord`. For an embedded disc coloured by `y`, whose vertex has the leg to the
marked point as its first leg, the strand `P i` that enters on the left crosses that leg by the
inverse of the half-braiding of `y` before it is threaded through the other legs; it is joined
around the vertex to the strand that leaves on the right. -/
noncomputable def discDressWord {A P S : ι → C} (s : ι → ι) (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i))
    (n : ℕ) (i : ι) {Q : C} (cl : 𝟙_ C ⟶ P i ⊗ Q) (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C) :
    ∀ (y : Option (Center C)) (_ : 𝟙_ C ⟶ discWord y (listObj A (List.iterate s i n))),
      𝟙_ C ⟶ discWord y (listObj (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s i n))
  | none, ψ => dressWord s κ n i cl ev ψ
  | some y, ψ =>
    cl ≫ ((ρ_ (P i)).inv ≫ P i ◁ ψ ≫ (α_ (P i) y.1 (listObj A (List.iterate s i n))).inv ≫
        (y.2.β (P i)).inv ▷ listObj A (List.iterate s i n) ≫
        (α_ y.1 (P i) (listObj A (List.iterate s i n))).hom ≫ y.1 ◁ thread s κ n i ≫
        (α_ y.1 (listObj (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s i n))
          (P (s^[n] i))).inv) ▷ Q ≫
      (α_ (y.1 ⊗ listObj (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s i n)) (P (s^[n] i)) Q).hom ≫
      (y.1 ⊗ listObj (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s i n)) ◁ ev ≫
      (ρ_ (y.1 ⊗ listObj (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s i n))).hom

end Disc

section Dress

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t} {A P S : ι → C}
  {s : ι → ι}

/-- A dressed vertex of a 2-cell of an extended surface is additive in the colour of the
vertex. -/
theorem discDressWord_add [Preadditive C] [MonoidalPreadditive C]
    (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)) (n : ℕ) (i : ι) {Q : C} (cl : 𝟙_ C ⟶ P i ⊗ Q)
    (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C) :
    ∀ (y : Option (Center C)) (ψ₁ ψ₂ : 𝟙_ C ⟶ discWord y (listObj A (List.iterate s i n))),
      discDressWord s κ n i cl ev y (ψ₁ + ψ₂) =
        discDressWord s κ n i cl ev y ψ₁ + discDressWord s κ n i cl ev y ψ₂
  | none, ψ₁, ψ₂ => dressWord_add s κ n i cl ev ψ₁ ψ₂
  | some y, ψ₁, ψ₂ => by
      simp only [discDressWord, MonoidalPreadditive.whiskerLeft_add,
        MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]

/-- A dressed vertex of a 2-cell of an extended surface is homogeneous in the colour of the
vertex. -/
theorem discDressWord_smul (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)) (n : ℕ) (i : ι) {Q : C} (cl : 𝟙_ C ⟶ P i ⊗ Q)
    (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C) :
    ∀ (y : Option (Center C)) (c : k) (ψ : 𝟙_ C ⟶ discWord y (listObj A (List.iterate s i n))),
      discDressWord s κ n i cl ev y (c • ψ) = c • discDressWord s κ n i cl ev y ψ
  | none, c, ψ => dressWord_smul s k κ n i cl ev c ψ
  | some y, c, ψ => by
      simp only [discDressWord, MonoidalLinear.whiskerLeft_smul,
        MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

end Dress

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  (base : F → D)

/-- The vertex colour of the 2-cell `f` of an extended surface after loops coloured `a v` have
been added around the vertices `v`: the vertex dressed by the strands of the loops
(`StringNet.discDressWord`), its legs with the loops next to them identified with the legs of
the graph with loops. For an ordinary 2-cell (`y = none`) it is the vertex of the graph with
loops, `StringNet.cornerVertex`. For an embedded disc coloured by `y`, whose vertex has the leg
`y` in front of the strands across the sides, read from the marked point, the loop around the
marked point passes between the vertex and the marked point, where the leg ends: its strand
crosses the leg by the half-braiding of `y`, is threaded through the other legs as for an
ordinary 2-cell, and is closed around the vertex. -/
noncomputable def discCornerVertex (a : V → C) (X : E → C) (f : F) (y : Option (Center C))
    (ψ : 𝟙_ C ⟶ discWord y (boundaryWord M o base X f)) :
    𝟙_ C ⟶ discWord y (boundaryWord M o base (loopColour o a X) f) :=
  discDressWord (A := leg M o X) (P := fun d => (a (M.vert d))ᘁ)
      (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip))
      (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _)
      (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)) (base f)
      (pivotalCoevaluation (a (M.vert (base f))))
      (eqToHom (congrArg (fun x => (a (M.vert x))ᘁ ⊗ a (M.vert (base f)))
          (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := base f))) ≫
        ε_ (a (M.vert (base f))) ((a (M.vert (base f)))ᘁ)) y ψ ≫
    discMap y (listMap (loopConv o a X) (walk M (base f)))

/-- For an ordinary 2-cell the vertex colour with loops is the vertex of the graph with
loops. -/
theorem discCornerVertex_none (a : V → C) (X : E → C) (f : F)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    discCornerVertex o base a X f none ψ =
      cornerVertex o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) X f ψ :=
  rfl

end Vertex

section Cells

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The vertex colour of a 2-cell with loops is additive in the vertex colour. -/
theorem discCornerVertex_add (a : V → C) (X : E → C) (f : F) (y : Option (Center C))
    (ψ₁ ψ₂ : 𝟙_ C ⟶ discWord y (boundaryWord M o base X f)) :
    discCornerVertex o base a X f y (ψ₁ + ψ₂) =
      discCornerVertex o base a X f y ψ₁ + discCornerVertex o base a X f y ψ₂ := by
  unfold discCornerVertex
  rw [discDressWord_add, Preadditive.add_comp]

/-- The vertex colour of a 2-cell with loops is homogeneous in the vertex colour. -/
theorem discCornerVertex_smul (a : V → C) (X : E → C) (f : F) (y : Option (Center C)) (c : k)
    (ψ : 𝟙_ C ⟶ discWord y (boundaryWord M o base X f)) :
    discCornerVertex o base a X f y (c • ψ) = c • discCornerVertex o base a X f y ψ := by
  unfold discCornerVertex
  rw [discDressWord_smul k, Linear.smul_comp]

/-- The cells of the cylinder over the 2-cells of an extended surface with the colours `Y`: the
vertex colours with a loop coloured `a v` around every vertex `v`, as a linear map of the
vertex colours on the tensor product over the 2-cells. The prism over an ordinary 2-cell and
the tube over an embedded disc both act by `StringNet.discCornerVertex`. -/
noncomputable def discLoopsTensor (Y : F → Option (Center C)) (a : V → C) (X : E → C) :
    (⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X f))) →ₗ[k]
      ⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base (loopColour o a X) f)) :=
  PiTensorProduct.map fun f =>
    { toFun := discCornerVertex o base a X f (Y f)
      map_add' := discCornerVertex_add M o base a X f (Y f)
      map_smul' := discCornerVertex_smul k M o base a X f (Y f) }

end Cells

section Project

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The vertical 2-cells of the cylinder over an extended surface with the colours `Y`: the
change of the colours of the strands from `X` to `X'` by the canonical element of the trace
pairing on every strand, as for `StringNet.project`, on the tensor product over the 2-cells of
the spaces of vertex colours; the leg of an embedded disc is not changed. -/
noncomputable def discProject (Y : F → Option (Center C)) (X X' : E → C) :
    (⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X f))) →ₗ[k]
      ⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X' f)) :=
  ∑ᶠ α : ∀ e, Fin (Module.finrank k (X e ⟶ X' e)),
    PiTensorProduct.map fun f => Linear.rightComp k (𝟙_ C)
      (discMap (Y f) (listMap (fun d => signedMap (o.1 d)
          (traceBasis k (X (M.edge d)) (X' (M.edge d)) (α (M.edge d)))
          (traceDualBasis k (X (M.edge d)) (X' (M.edge d)) (α (M.edge d))))
        (walk M (base f))))

end Project

end StringNet
