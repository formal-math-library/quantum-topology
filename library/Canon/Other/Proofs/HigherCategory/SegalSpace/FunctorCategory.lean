import Canon.Other.Proofs.HigherCategory.SegalSpace.Core
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace

/-!
# The higher category of symmetric monoidal functors

For diagrams `P` and `C` over Segal's category the maps out of the products of `P` with the shapes
`Δ^k` form an `n`-uple simplicial space. The `(∞, n)`-category of symmetric monoidal functors is
its core, the part that is essentially constant above each vanishing index.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon.GammaSpace

variable {n : ℕ}

/-- The shape `Δ^k` as a discrete diagram over Segal's category, constant there: at `(⟨m⟩, j)` the
maps of multi-indices from `j` to `k`. -/
def shape (k : MultiSimplex n) : GammaSpace.{0} n :=
  CategoryTheory.Prod.snd SegalGamma _ ⋙ yoneda.obj k ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The map of shapes given by a map of multi-indices. -/
def shapeMap {k k' : MultiSimplex n} (g : k ⟶ k') : shape k ⟶ shape k' :=
  Functor.whiskerLeft _ (Functor.whiskerRight (yoneda.map g) _)

/-- The identity gives the identity map of shapes. -/
lemma shapeMap_id (k : MultiSimplex n) : shapeMap (𝟙 k) = 𝟙 (shape k) := by
  refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun l ↦ ?_)
  ext f
  exact Category.comp_id f

/-- Maps of shapes compose. -/
lemma shapeMap_comp {k k' k'' : MultiSimplex n} (g : k ⟶ k') (h : k' ⟶ k'') :
    shapeMap (g ≫ h) = shapeMap g ≫ shapeMap h := by
  refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun l ↦ ?_)
  ext f
  exact (Category.assoc f g h).symm

/-- The `n`-uple simplicial space of maps out of products with shapes: at `k` the space of maps
`P × Δ^k ⟶ C` of diagrams over Segal's category. -/
noncomputable def homSpaces (P C : GammaSpace.{0} n) : MultiSimplicialSpace.{0} n where
  obj k := mapSpace (P ⊗ shape k.unop) C
  map g := mapSpace.precomp (P ◁ shapeMap g.unop) C
  map_id k := by
    rw [unop_id, shapeMap_id, whiskerLeft_id]
    ext l φ
    exact Category.id_comp _
  map_comp {k k' k''} g h := by
    rw [unop_comp, shapeMap_comp, whiskerLeft_comp]
    ext l φ
    exact (congrArg (· ≫ φ) (Functor.whiskerRight_comp _ _ _)).trans (Category.assoc _ _ _)

/-- The `(∞, n)`-category `Fun^⊗(P, C)` of symmetric monoidal functors from `P` to `C`: the core of
the spaces of maps `P × Δ^k ⟶ C` of diagrams over Segal's category, `Δ^k` being constant there.
So at a multi-index `k` it consists of the components of maps which, restricted to any shape with
a vanishing index, are degenerate in the later indices up to homotopy; at `0` these are all the
symmetric monoidal functors from `P` to `C`.



-/
noncomputable def functorCategory (P C : GammaSpace.{0} n) : MultiSimplicialSpace.{0} n :=
  (homSpaces P C).core

end Canon.GammaSpace
