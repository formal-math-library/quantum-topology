/-
The relations that remove a small loop around a vertex.
-/
import Canon.StringNet.Loop

/-!
# The relations that remove a small loop around a vertex

In the string-net space of a closed surface a small loop around a vertex of the cell
decomposition, coloured by an object `A`, is the dimension of `A`. This file defines the
coloured graph with loops added around the vertices (`StringNet.graphWithLoops`) and the
subspace spanned by these relations (`StringNet.loopRelations`). For a spherical fusion category
it is the subspace of the relations that define the string-net space of the closed surface
(`StringNet.crossRelations_eq_loopRelations`).
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

variable {M} in
/-- The coloured graph obtained from a coloured graph dual to the cell decomposition by adding,
for every vertex `v`, a small loop around `v` coloured by the object `a v` and directed
counterclockwise. -/
noncomputable def graphWithLoops (a : V → C) (G : Graph C M o base) : Graph C M o base :=
  ⟨loopColour o a G.1, fun f =>
    cornerVertex o base a (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 f (G.2 f)⟩

/-- The relations that remove a small loop around a vertex at the price of the dimension of its
colour. -/
noncomputable def loopRelations : Submodule k (space k C M o base) :=
  Submodule.span k
    {x | ∃ (p : V) (A : C) (G : Graph C M o base),
      x = mk k M o base (graphWithLoops C o base (loopAt p A) G).1
            (graphWithLoops C o base (loopAt p A) G).2 -
        PivotalCategoryB.scalarDim k A • mk k M o base G.1 G.2}

end StringNet
