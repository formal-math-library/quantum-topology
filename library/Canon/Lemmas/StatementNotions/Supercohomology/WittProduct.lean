import Canon.Lemmas.StatementNotions.Supercohomology.IndexedEmbeddings
import Canon.Lemmas.StatementNotions.Supercohomology.IndexedUnit
import Canon.Lemmas.StatementNotions.Supercohomology.ProductClasses
import Canon.Lemmas.StatementNotions.Supercohomology.WittEmbeddings
import Canon.Lemmas.StatementNotions.Supercohomology.WittLift
import Canon.Lemmas.StatementNotions.Supercohomology.WittObjects
import Canon.Lemmas.StatementNotions.Supercohomology.WittSources

/-!
# Products in the Witt space

The relative tensor product over super vector spaces of two linear 3-categories of the Witt space,
completed by summands of 1-morphisms, is another one.

## Main definitions

* `HigherFusion.WittObject.product`: the product, as a functor.

## Main results

* `HigherFusion.WittObject.product_map_parity`: the parities of both factors act by the parity.
-/

universe w u v₁ u₁

open CategoryTheory TensorCat FurtherNotions.MugerFibre FurtherProofs
open FurtherProofs.MultifusionClassification
open HigherFusion.CentralCat (weakEquivalences)

noncomputable section

namespace HigherFusion.WittObject

section

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A]
  {C : A ⥤ IndexedCat.{w, u} k (SuperVec k).1} (hC : ∀ a, IsWitt (C.obj a))
  (hC' : ∀ {a b} (f : a ⟶ b), weakEquivalences (C.map f).toHom)

theorem lift_map_parity {a : A} {f : a ⟶ a}
    (h : C.map f = (IndexedCat.twist (parity k)).app (C.obj a)) :
    (lift hC hC').map f = parityAction.app ((lift hC hC').obj a) :=
  toIndexed.map_injective h

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

variable (k) in
/-- The underlying linear Gray category of the product. -/
def productIndexed : WittObject.{u, u} k × WittObject.{u, u} k ⥤
    IndexedCat.{u, u} k (SuperVec k).1 :=
  toIndexed.prod toIndexed ⋙ IndexedCat.over ⋙ IndexedCat.arrowSummands

theorem isWitt_productIndexed (X : WittObject.{u, u} k × WittObject.{u, u} k) :
    IsWitt ((productIndexed k).obj X) :=
  have hX := X.1.isMoritaSimplex.reindex (Prod.fst : X.1.index × X.2.index → X.1.index)
  have hY := X.2.isMoritaSimplex.reindex (Prod.snd : X.1.index × X.2.index → X.2.index)
  { nonempty := ⟨X.1.nonempty.some, X.2.nonempty.some⟩
    isMoritaSimplex := isMoritaSimplex_arrowSummands_over hX hY
    isNondegenerateOver := fun i => isNondegenerateOver_arrowSummands_over hX hY i
      (X.1.isNondegenerateOver i.1) (X.2.isNondegenerateOver i.2) }

omit [CharZero k] in
theorem weakEquivalences_productIndexed {X Y : WittObject.{u, u} k × WittObject.{u, u} k}
    (f : X ⟶ Y) : weakEquivalences ((productIndexed k).map f).toHom :=
  IndexedCat.weakEquivalences_arrowSummands_map
    (IndexedCat.isDenseEmbedding_over_map (isDenseEmbedding f.1) (isDenseEmbedding f.2))

/-- **The product in the Witt space**: the relative tensor product over super vector spaces,
completed by summands of 1-morphisms. -/
def product : WittObject.{u, u} k × WittObject.{u, u} k ⥤ WittObject.{u, u} k :=
  lift isWitt_productIndexed weakEquivalences_productIndexed

/-- The parities of both factors act by the parity. -/
theorem product_map_parity (X : WittObject.{u, u} k × WittObject.{u, u} k) :
    product.map ((parityAction.prod parityAction).app X) = parityAction.app (product.obj X) :=
  lift_map_parity isWitt_productIndexed weakEquivalences_productIndexed
    ((congrArg IndexedCat.arrowSummands.map (IndexedCat.over_map_parity (toIndexed.obj X.1)
      (toIndexed.obj X.2))).trans (IndexedCat.arrowSummands_map_twist (parity k) _))

end HigherFusion.WittObject
