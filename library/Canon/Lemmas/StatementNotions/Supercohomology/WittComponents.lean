import Canon.Lemmas.StatementNotions.Supercohomology.ProductWittClasses
import Canon.Lemmas.StatementNotions.Supercohomology.WittAssociativity
import Canon.Lemmas.StatementNotions.Supercohomology.WittUnit

/-!
# The components of the Witt space are copies of each other

The product of the linear 3-categories in the Witt space with a fixed one is a weak equivalence, as
the super Witt classes have inverses.  It carries the component of super vector spaces to any other
component.

## Main results

* `StatementNotions.isWeakEquivalence_product`: products with a linear 3-category.
* `StatementNotions.areEquivalent_wittCover_component`: the components are copies of the cover.
-/

open CategoryTheory Simplicial HigherCat HigherFusion WittContext
open FurtherNotions.MugerFibre

namespace StatementNotions

open WittObject

theorem superClassAt_superObject (i : superObject.index) : superObject.superClassAt i = 1 :=
  mul_eq_left.1 ((superClassAt_product i i).symm.trans (superClassAt_eq_of_zigzag
    (zigzag_obj_of_zigzag ((evaluation _ _).obj superObject) zigzag_product_superObject) (i, i) i))

/-- The product with a linear 3-category is a weak equivalence if its class has an inverse. -/
theorem isWeakEquivalence_product {V V' : WittObject.{0, 0} ℂ} {j : V.index} {j' : V'.index}
    (h : V.superClassAt j * V'.superClassAt j' = 1) :
    IsWeakEquivalence (nerveMap (CategoryTheory.Prod.sectL _ V ⋙ product)) := by
  obtain ⟨i⟩ := superObject.nonempty
  refine IdInvolution.isWeakEquivalence_translation zigzag_product_assoc zigzag_product_superObject
    (zigzag_of_superClassAt_eq (i := (j, j')) (j := i) ?_)
      (zigzag_of_superClassAt_eq (i := (j', j)) (j := i) ?_)
  · rw [superClassAt_product, h, superClassAt_superObject]
  · rw [superClassAt_product, mul_comm, h, superClassAt_superObject]

/-- **The components of the Witt space are copies of its connective cover.** -/
theorem areEquivalent_wittCover_component (c : SSet.π₀ (witt ℂ).X) :
    wittCover.AreEquivalent ((witt ℂ).component c) := by
  obtain ⟨V, rfl⟩ : ∃ V, component V = c := by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    exact ⟨x.obj 0, congrArg SSet.π₀.mk (ComposableArrows.ext₀ rfl)⟩
  let X := ((WittObject.chooseAll ℂ 0).obj V).base
  obtain ⟨i⟩ := superObject.nonempty
  obtain ⟨l⟩ := X.nonempty
  obtain ⟨F, hF, j, hj⟩ := exists_wordObjects (X.superClassAt l)
  obtain ⟨F', -, j', hj'⟩ := exists_wordObjects (X.superClassAt l)⁻¹
  have e : parityAction.classOf (product.obj (superObject, F.obj .star)) =
      parityAction.classOf X :=
    IdInvolution.classOf_eq_iff.2 (zigzag_of_superClassAt_eq (i := (i, j)) (j := l) (by
      rw [superClassAt_product, hj, superClassAt_superObject, one_mul]))
  have h := IdInvolution.areEquivalent_component_translation product_map_parity hF
    (isWeakEquivalence_product (j := j) (j' := j') (by rw [hj, hj', mul_inv_cancel])) superObject
  rw [e] at h
  exact ((areEquivalent_wittObjects _).trans _ _ _ h).trans _ _ _
    (.symm _ _ (areEquivalent_wittObjects V))

end StatementNotions
