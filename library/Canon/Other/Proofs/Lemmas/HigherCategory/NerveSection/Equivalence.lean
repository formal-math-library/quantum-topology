import Canon.Other.Proofs.HigherCategory.Quasicategory.Section
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Equivalence of sections

Two sections over the same map are equivalent when they are the ends of a section over the product
with the interval whose edges along the interval are equivalences.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}}

/-- A section is equivalent to the values `t` when some section over the product with the
interval restricts to it at `0` and to `t` at `1`, and all its edges along the interval are
equivalences. The values `t` then form a section, equivalent to the given one. -/
def NerveSection.IsEquivalentTo (s : NerveSection p F)
    (t : ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), (F.obj (NerveSection.chain p x).right).obj m) :
    Prop :=
  ∃ H : NerveSection (fst X Δ[1] ≫ p) F,
    (∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m),
      H.app (m := m) (x, SSet.stdSimplex.const 1 0 m) = s.app x) ∧
    (∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m),
      H.app (m := m) (x, SSet.stdSimplex.const 1 1 m) = t x) ∧
    ∀ x : X _⦋0⦌, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H.app (m := op ⦋1⦌)
      (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))

end Canon
