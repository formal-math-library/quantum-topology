/-
Actions of families of embeddings of the unit interval, carried over to all intervals.
-/
import Canon.Lemmas.ChainFactorization.DGCategoryPullBack
import Canon.Lemmas.StatementNotions.AInfinityCategory.Intervals.Conjugation

/-!
# Actions on the unit interval, carried over to all intervals

Let `F` be a functor on intervals and their homeomorphisms, and let the chains on the families of
embeddings of the unit interval in itself act on `F [0, 1]`.  The affine homeomorphisms of the unit
interval to the others carry this over to an action of the chains on the families of embeddings
between any two intervals.

## Main definitions

* `PLBlob.extendedAction F e J J'`: the action.

## Main results

* `PLBlob.isCoherentAction_extendedAction`: it is associative up to coherent homotopy.
* `PLBlob.vertex_extendedAction`: the action of a single embedding.
* `PLBlob.ofUnitChains_extendedAction`: on the unit interval it is the action from which it comes.
-/

open CategoryTheory MonoidalCategory Set Simplicial
open ChainFactorization StatementNotions StatementNotions.ChainPairing StatementNotions.SimplicialMonoid

universe w

noncomputable section

namespace PLBlob

variable {K : Type w} [CommRing K]

/-- The affine homeomorphism of the unit interval to `J`, as an isomorphism. -/
def OneBall.paramIso (J : OneBall) : OneBall.unit ≅ J where
  hom := param J
  inv := ⟨(param J).1.symm, monotone_symm (param J)⟩
  hom_inv_id := hom_ext (param J).1.symm_apply_apply
  inv_hom_id := hom_ext (param J).1.apply_symm_apply

variable (K) in
/-- The chains on the families of embeddings of `J` in `J'`, carried over to the unit interval. -/
def intervalEmbeddings.toUnitChains (T : Set (Icc (0 : ℝ) 1)) (J J' : OneBall) :
    familyChains K T J J' ⟶ (embeddingChains K T).X :=
  SSet.chainComplexMap (toUnit T J J') (ModuleCat.of K K)

theorem vertexChain_toUnitChains {T : Set (Icc (0 : ℝ) 1)} {J J' : OneBall}
    (φ : (intervalEmbeddings T J J') _⦋0⦌) :
    unitHom (simplexChain K φ) ≫ intervalEmbeddings.toUnitChains K T J J' =
      vertexChain K ((intervalEmbeddings.toUnit T J J').app _ φ).down :=
  (unitHom_comp _ _).trans (congrArg unitHom (chainComplexMap_simplexChain K _ _))

variable (K) in
/-- The chains on the families of embeddings of the unit interval in itself. -/
def intervalEmbeddings.ofUnitChains (T : Set (Icc (0 : ℝ) 1)) :
    (embeddingChains K T).X ⟶ familyChains K T .unit .unit :=
  SSet.chainComplexMap (intervalEmbeddings.ofUnit T) (ModuleCat.of K K)

theorem vertexChain_ofUnitChains {T : Set (Icc (0 : ℝ) 1)} (φ : (embeddings T) _⦋0⦌) :
    vertexChain K φ ≫ intervalEmbeddings.ofUnitChains K T =
      unitHom (simplexChain K ((intervalEmbeddings.ofUnit T).app _ (ULift.up φ))) :=
  (unitHom_comp _ _).trans (congrArg unitHom (chainComplexMap_simplexChain K _ _))

variable {T : Set (Icc (0 : ℝ) 1)} (F : OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ)
  (e : (embeddingChains K T).X ⊗ F.obj .unit ⟶ F.obj .unit)

/-- An action `e` of the chains on the families of embeddings of the unit interval in itself,
carried over to the families of embeddings between any two intervals. -/
def extendedAction (J J' : OneBall) : familyChains K T J J' ⊗ F.obj J ⟶ F.obj J' :=
  (intervalEmbeddings.toUnitChains K T J J' ⊗ₘ F.map (OneBall.paramIso J).inv) ≫
    e ≫ F.map (OneBall.paramIso J').hom

variable {F e}

/-- The action on all intervals is associative up to coherent homotopy. -/
theorem isCoherentAction_extendedAction (h : IsCoherentAction e) :
    DGCategory.IsCoherentAction (B := fun J : FamilyInterval T => F.obj J.ball)
      fun J J' => extendedAction F e J'.ball J.ball :=
  have h := IsCoherentAction.pullBack (C := FamilyInterval T)
    (Φ := fun X Y => intervalEmbeddings.toUnitChains K T Y.ball X.ball)
    (intervalEmbeddings.eComp_toUnit T K) h (B := fun J => F.obj J.ball)
    fun J => F.mapIso (OneBall.paramIso J.ball)
  h

/-- The action of a single embedding. -/
theorem vertex_extendedAction {J J' : OneBall} (φ : (intervalEmbeddings T J J') _⦋0⦌)
    {g : F.obj .unit ⟶ F.obj .unit}
    (h : vertexChain K ((intervalEmbeddings.toUnit T J J').app _ φ).down ▷ _ ≫ e =
      (λ_ _).hom ≫ g) :
    unitHom (simplexChain K φ) ▷ _ ≫ extendedAction F e J J' =
      (λ_ _).hom ≫ F.map (OneBall.paramIso J).inv ≫ g ≫ F.map (OneBall.paramIso J').hom := by
  rw [extendedAction, MonoidalCategory.tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc,
    vertexChain_toUnitChains, ← whisker_exchange_assoc, reassoc_of% h, leftUnitor_naturality_assoc]

/-- On the unit interval the action is the one from which it comes. -/
theorem ofUnitChains_extendedAction :
    intervalEmbeddings.ofUnitChains K T ▷ _ ≫ extendedAction F e .unit .unit = e := by
  have hp : OneBall.paramIso .unit = Iso.refl _ := Iso.ext (OneBall.hom_ext OneBall.param_unit)
  have ht : intervalEmbeddings.ofUnitChains K T ≫
      intervalEmbeddings.toUnitChains K T .unit .unit = 𝟙 _ :=
    (((SSet.chainComplexFunctor _).obj (ModuleCat.of K K)).map_comp _ _).symm.trans <|
      (congrArg _ (intervalEmbeddings.ofUnit_toUnit T)).trans (CategoryTheory.Functor.map_id _ _)
  rw [extendedAction, hp, Iso.refl_inv, Iso.refl_hom, CategoryTheory.Functor.map_id,
    Category.comp_id, tensorHom_id, ← comp_whiskerRight_assoc, ht, id_whiskerRight,
    Category.id_comp]

end PLBlob

end
