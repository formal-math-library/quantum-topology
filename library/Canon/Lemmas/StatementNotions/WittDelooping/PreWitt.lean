import Canon.Lemmas.StatementNotions.Supercohomology.WittComponents

/-!
# The Witt space before the completion

The product over super vector spaces of two linear 3-categories of the Witt space belongs to this
space after it is completed by the summands of its 1-morphisms.  Before the completion the product
has an associator.  The linear Gray categories that belong to the Witt space after the completion
are closed under the product, and with dense embeddings as morphisms their classifying space is the
Witt space.

## Main definitions

* `HigherFusion.PreWittObject k`: linear Gray categories whose completion belongs to the Witt space.
* `HigherFusion.PreWittObject.product`: the product over super vector spaces.
* `HigherFusion.PreWittObject.parityAction`: the action of the parity of super vector spaces.

## Main results

* `HigherFusion.PreWittObject.areEquivalent_witt`: the classifying space is the Witt space.
* `HigherFusion.PreWittObject.isWeakEquivalence_product`: products with an object are weak
  equivalences.
-/

universe w u v₁ u₁

open CategoryTheory HigherCat TensorCat StatementNotions
open scoped CategoryTheory.Prod
open FurtherProofs.MultifusionClassification

noncomputable section

namespace HigherFusion

/-- An associator that is natural in all factors, as a natural transformation in the first one. -/
def assocFirst {C : Type u₁} [Category.{v₁} C] {P : C × C ⥤ C}
    (a : ∀ X Y Z, P.obj (P.obj (X, Y), Z) ⟶ P.obj (X, P.obj (Y, Z)))
    (ha : ∀ {X X' Y Y' Z Z'} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z'),
      P.map (P.map (f ×ₘ g) ×ₘ h) ≫ a X' Y' Z' = a X Y Z ≫ P.map (f ×ₘ P.map (g ×ₘ h)))
    (V W : C) : Prod.sectL C V ⋙ P ⋙ Prod.sectL C W ⋙ P ⟶ Prod.sectL C (P.obj (V, W)) ⋙ P where
  app T := a T V W
  naturality _ _ f := (ha f (𝟙 V) (𝟙 W)).trans
    (congrArg (fun g => a _ V W ≫ P.map (f ×ₘ g)) (P.map_id (V, W)))

open WittObject (IsWitt IsDense)

/-- Linear Gray categories with duals, on any set of objects, with a central functor from `sVect`,
whose completion by the summands of 1-morphisms belongs to the Witt space. -/
structure PreWittObject (k : Type w) [Field k] where
  /-- The linear Gray category and its central functor. -/
  toIndexed : IndexedCat.{w, u} k (SuperVec k).1
  /-- Its 1-morphisms have duals. -/
  hasDuals : toIndexed.toCentralCat.toGrayCat.HasDuals
  /-- The completion belongs to the Witt space. -/
  isWitt : IsWitt (IndexedCat.arrowSummands.obj toIndexed)

namespace PreWittObject

section

variable {k : Type w} [Field k]

/-- The morphisms are the dense embeddings. -/
instance : Category (PreWittObject.{w, u} k) where
  Hom X Y := {f : X.toIndexed ⟶ Y.toIndexed // IsDense f}
  id X := ⟨𝟙 X.toIndexed, .id _⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The underlying linear Gray category and its central functor. -/
def forget : PreWittObject.{w, u} k ⥤ IndexedCat.{w, u} k (SuperVec k).1 where
  obj := toIndexed
  map f := f.1

instance : (forget.{w, u} (k := k)).Faithful := ⟨Subtype.ext⟩

/-- A functor whose values satisfy the conditions. -/
def lift {A : Type u₁} [Category.{v₁} A] (C : A ⥤ IndexedCat.{w, u} k (SuperVec k).1)
    (h : ∀ a, (C.obj a).toCentralCat.toGrayCat.HasDuals)
    (h' : ∀ a, IsWitt (IndexedCat.arrowSummands.obj (C.obj a)))
    (hC : ∀ {a b} (f : a ⟶ b), IsDense (C.map f)) : A ⥤ PreWittObject.{w, u} k where
  obj a := ⟨C.obj a, h a, h' a⟩
  map f := ⟨C.map f, hC f⟩
  map_id a := Subtype.ext (C.map_id a)
  map_comp f g := Subtype.ext (C.map_comp f g)

theorem weakEquivalences_map {X Y : PreWittObject.{w, u} k} (f : X ⟶ Y) :
    CentralCat.weakEquivalences ((forget ⋙ IndexedCat.arrowSummands).map f).toHom :=
  IndexedCat.weakEquivalences_arrowSummands_map f.2

/-- The completion by the summands of 1-morphisms. -/
def complete : PreWittObject.{w, u} k ⥤ WittObject.{w, u} k :=
  WittObject.lift (C := forget ⋙ IndexedCat.arrowSummands) isWitt weakEquivalences_map

theorem toIndexed_complete (X : PreWittObject.{w, u} k) :
    WittObject.toIndexed.obj (complete.obj X) = IndexedCat.arrowSummands.obj X.toIndexed := rfl

/-- Precomposition of the central functor with the parity of super vector spaces. -/
def parityAction : IdInvolution (PreWittObject.{w, u} k) where
  app X := ⟨(IndexedCat.twist (parity k)).app X.toIndexed, isDenseEmbedding_id _⟩
  naturality f := Subtype.ext ((IndexedCat.twist (parity k)).naturality f.1)
  square X := Subtype.ext ((IndexedCat.twist (parity k)).square X.toIndexed)

theorem complete_map_parity (X : PreWittObject.{w, u} k) :
    complete.map (parityAction.app X) = WittObject.parityAction.app (complete.obj X) :=
  WittObject.lift_map_parity isWitt weakEquivalences_map
    (IndexedCat.arrowSummands_map_twist (parity k) X.toIndexed)

end

section

variable {k : Type u} [Field k]

/-- The source of a dense embedding in such a linear Gray category is another one if it has
duals. -/
theorem isWitt_of_isDense {X Y : IndexedCat.{u, u} k (SuperVec k).1} {f : X ⟶ Y} (hf : IsDense f)
    (hY : IsWitt (IndexedCat.arrowSummands.obj Y)) (hX : Nonempty X.index)
    (hX' : X.toCentralCat.toGrayCat.HasDuals) : IsWitt (IndexedCat.arrowSummands.obj X) :=
  .of_isWeakEquivalence (IndexedCat.arrowSummands.map f)
    (hf.arrowFunctor_map.isWeakEquivalence fun _ _ => isIdempotentComplete_arrowFunctor) hY hX
      (hasDuals_arrowFunctor hX')

variable [IsAlgClosed k] [CharZero k]

variable (k) in
omit [CharZero k] in
/-- The underlying linear Gray category of the product. -/
def productIndexed : PreWittObject.{u, u} k × PreWittObject.{u, u} k ⥤
    IndexedCat.{u, u} k (SuperVec k).1 :=
  forget.prod forget ⋙ IndexedCat.over

/-- The completed product of two linear 3-categories of the Witt space belongs to this space. -/
theorem isWitt_over (X Y : WittObject.{u, u} k) : IsWitt (IndexedCat.arrowSummands.obj
    (IndexedCat.over.obj (WittObject.toIndexed.obj X, WittObject.toIndexed.obj Y))) := by
  have h := WittObject.isWitt_productIndexed (X, Y)
  unfold WittObject.productIndexed at h
  exact h

theorem isWitt_productIndexed (X : PreWittObject.{u, u} k × PreWittObject.{u, u} k) :
    IsWitt (IndexedCat.arrowSummands.obj ((productIndexed k).obj X)) := by
  have h := isWitt_over (complete.obj X.1) (complete.obj X.2)
  rw [toIndexed_complete, toIndexed_complete] at h
  exact isWitt_of_isDense (IndexedCat.isDenseEmbedding_over_map
      (IndexedCat.isDenseEmbedding_inclusion X.1.toIndexed)
      (IndexedCat.isDenseEmbedding_inclusion X.2.toIndexed)) h
    ⟨X.1.isWitt.nonempty.some, X.2.isWitt.nonempty.some⟩
    (WittObject.hasDuals_over X.1.hasDuals X.2.hasDuals)

/-- The product over super vector spaces. -/
def product : PreWittObject.{u, u} k × PreWittObject.{u, u} k ⥤ PreWittObject.{u, u} k :=
  lift (productIndexed k) (fun X => WittObject.hasDuals_over X.1.hasDuals X.2.hasDuals)
    isWitt_productIndexed fun f => IndexedCat.isDenseEmbedding_over_map f.1.2 f.2.2

/-- The parities of both factors act by the parity. -/
theorem product_map_parity (X : PreWittObject.{u, u} k × PreWittObject.{u, u} k) :
    product.map ((parityAction.prod parityAction).app X) = parityAction.app (product.obj X) :=
  Subtype.ext (IndexedCat.over_map_parity X.1.toIndexed X.2.toIndexed)

/-- The associator of products over super vector spaces. -/
def assoc (X Y Z : PreWittObject.{u, u} k) :
    product.obj (product.obj (X, Y), Z) ⟶ product.obj (X, product.obj (Y, Z)) :=
  ⟨IndexedCat.assocHom X.toIndexed Y.toIndexed Z.toIndexed, IndexedCat.isDenseEmbedding_assocTo
    X.toIndexed.toCentralCat Y.toIndexed.toCentralCat Z.toIndexed.toCentralCat⟩

theorem assoc_naturality {X X' Y Y' Z Z' : PreWittObject.{u, u} k} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') : product.map (product.map (f ×ₘ g) ×ₘ h) ≫ assoc X' Y' Z' =
      assoc X Y Z ≫ product.map (f ×ₘ product.map (g ×ₘ h)) :=
  Subtype.ext (IndexedCat.assocHom_naturality f.1 g.1 h.1)

end

/-- The completion of a linear 3-category of the Witt space belongs to the Witt space. -/
theorem isWitt_arrowSummands (X : WittObject.{0, 0} ℂ) :
    IsWitt (IndexedCat.arrowSummands.obj (WittObject.toIndexed.obj X)) :=
  isWitt_of_isDense (IndexedCat.isDenseEmbedding_leg (U := WittObject.toIndexed.obj superObject)
      (0 : Fin 1) isCompletedDelooping_superObject (WittObject.toIndexed.obj X))
    (WittObject.isWitt_productIndexed (X, superObject)) X.nonempty X.isMoritaSimplex.hasDuals

/-- The linear 3-categories of the Witt space. -/
def ofWitt : WittObject.{0, 0} ℂ ⥤ PreWittObject.{0, 0} ℂ where
  obj X := ⟨WittObject.toIndexed.obj X, X.isMoritaSimplex.hasDuals, isWitt_arrowSummands X⟩
  map f := ⟨WittObject.toIndexed.map f, WittObject.isDenseEmbedding f⟩

/-- The inclusion in the completion. -/
def toComplete : 𝟭 (PreWittObject.{0, 0} ℂ) ⟶ complete ⋙ ofWitt where
  app X := ⟨IndexedCat.arrowSummandsInclusion.app X.toIndexed,
    IndexedCat.isDenseEmbedding_inclusion X.toIndexed⟩
  naturality _ _ f := Subtype.ext (IndexedCat.arrowSummandsInclusion.naturality f.1)

/-- The linear 3-categories of the Witt space are equivalent to their completions. -/
def toCompletion : 𝟭 (WittObject.{0, 0} ℂ) ⟶ ofWitt ⋙ complete :=
  WittObject.toLift isWitt weakEquivalences_map
    (WittObject.toIndexed.whiskerLeft IndexedCat.arrowSummandsInclusion)
    fun X => isEquivalence_endMap ((IndexedCat.isDenseEmbedding_inclusion
      (WittObject.toIndexed.obj X)).isWeakEquivalence fun _ _ x y =>
        (X.isMoritaSimplex.isFiniteSemisimple x y).1.toIsIdempotentComplete)

/-- **The classifying space of the linear Gray categories before the completion** is the Witt
space. -/
theorem areEquivalent_witt :
    (parityAction.{0, 0} (k := ℂ)).superspace.AreEquivalent (witt ℂ) := by
  have h : IsEquivariantWeakEquivalence (IdInvolution.superspaceMap complete
      (complete_map_parity (k := ℂ))) :=
    isWeakEquivalence_nerveMap_of_zigzag complete ofWitt (.of_inv toComplete) (.of_inv toCompletion)
  exact (Relation.EqvGen.rel _ _ ⟨_, h⟩).trans _ _ _
    ((Relation.EqvGen.symm _ _ (.rel _ _ ⟨_, isEquivariantWeakEquivalence_chosenToObjects⟩)).trans
      _ _ _ (.rel _ _ ⟨_, isEquivariantWeakEquivalence_chosenToWitt⟩))

/-- The product of two linear 3-categories of the Witt space maps to its completion. -/
def toProduct (X Y : WittObject.{0, 0} ℂ) :
    product.obj (ofWitt.obj X, ofWitt.obj Y) ⟶ ofWitt.obj (WittObject.product.obj (X, Y)) :=
  ⟨IndexedCat.arrowSummandsInclusion.app _, IndexedCat.isDenseEmbedding_inclusion _⟩

/-- The morphism `x ↦ (x, 1)` to the product with super vector spaces. -/
def leg : 𝟭 (PreWittObject.{0, 0} ℂ) ⟶ Prod.sectL _ (ofWitt.obj superObject) ⋙ product where
  app X := ⟨(IndexedCat.leg (WittObject.toIndexed.obj superObject) (0 : Fin 1)).app X.toIndexed,
    IndexedCat.isDenseEmbedding_leg (U := WittObject.toIndexed.obj superObject) (0 : Fin 1)
      isCompletedDelooping_superObject X.toIndexed⟩
  naturality _ _ f := Subtype.ext
    ((IndexedCat.leg (WittObject.toIndexed.obj superObject) (0 : Fin 1)).naturality f.1)

/-- The products with an object are weak equivalences. -/
theorem isWeakEquivalence_product (V : PreWittObject.{0, 0} ℂ) :
    IsWeakEquivalence (nerveMap (Prod.sectL _ V ⋙ product)) := by
  obtain ⟨i⟩ := superObject.nonempty
  obtain ⟨j⟩ := (complete.obj V).nonempty
  obtain ⟨F, -, j', hj⟩ := exists_wordObjects ((complete.obj V).superClassAt j)⁻¹
  have h {X Y : WittObject.{0, 0} ℂ} {a b} (h : X.superClassAt a * Y.superClassAt b = 1) :
      Zigzag (product.obj (ofWitt.obj X, ofWitt.obj Y)) (ofWitt.obj superObject) :=
    (Zigzag.of_hom (toProduct X Y)).trans (zigzag_obj_of_zigzag ofWitt
      (zigzag_of_superClassAt_eq (i := (a, b)) (j := i) (by
        rw [WittObject.superClassAt_product, h, superClassAt_superObject])))
  refine IdInvolution.isWeakEquivalence_translation (V' := ofWitt.obj (F.obj .star))
    (fun V W => .of_hom (assocFirst assoc assoc_naturality V W)) (.of_inv leg) ?_ ?_
  · exact (Zigzag.of_hom (product.map (toComplete.app V ×ₘ 𝟙 _))).trans
      (h (by rw [hj, mul_inv_cancel]))
  · exact (Zigzag.of_hom (product.map (𝟙 _ ×ₘ toComplete.app V))).trans
      (h (by rw [hj, inv_mul_cancel]))

end PreWittObject

end HigherFusion
