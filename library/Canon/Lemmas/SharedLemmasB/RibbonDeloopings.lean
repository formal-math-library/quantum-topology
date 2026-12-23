/-
Strict and weak deloopings of a ribbon category.
-/
import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.DouglasReutter.Delooping
import Canon.Lemmas.HigherFusion.FusionTwo.DeloopingSwap
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.DeloopingComparison

/-!
# Two deloopings of a ribbon category

A ribbon category `C` has a delooping that is a monoidal bicategory, with the objects of `C` as
1-morphisms and the braiding as interchange, and deloopings that are semistrict pivotal
2-categories. The latter are biequivalent to the former, and the endomorphisms of the two unit
objects are equivalent, braided by interchange.

## Main results

* `exists_isBiequivalence`: the biequivalence.
* `exists_isEquivalence_unit`: the equivalence of the endomorphisms of the unit objects.
-/

noncomputable section

namespace SharedLemmasB.RibbonDeloopings

open CategoryTheory Bicategory SemistrictMonoidal MonoidalOpposite HigherFusion

universe w' w v u v₁ u₁

/-- The endomorphisms of the unit object of a Gray monoid, braided by the inverse interchange. -/
abbrev endBraided {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : GrayMonoid B) :
    BraidedCategory (EndMonoidal M.tensorUnit) :=
  @reverseBraiding _ _ _ M.endUnitInterchangeBraided

/-- The endomorphisms of the unit object of the monoidal bicategory of a braided category, braided
by interchange. -/
abbrev pointsBraided (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C] :
    BraidedCategory (DeloopingPoints.Pts C) :=
  UnitBraiding.endSwapBraided (interchangeDelooping C).tensorUnit deloopTheta

variable {k : Type w'} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] {M : SemistrictMonoidal B} {P : M.PlanarPivotal}

/-- A semistrict delooping of a ribbon category is biequivalent to the one-object bicategory of the
category, by the pseudofunctor of a functor to the endomorphisms of its unit object that takes the
braiding to the interchange. -/
theorem exists_isBiequivalence {θ : 𝟭 C ≅ 𝟭 C} {S : Pivotal P}
    (h : DouglasReutter.IsRibbonDelooping k θ S) :
    let _ := endBraided M.toGrayMonoid
    ∃ (F : C ⥤ EndMonoidal M.toGrayMonoid.tensorUnit) (_ : F.Braided),
      F.IsEquivalence ∧ (Reduction.pointFunctor F).IsBiequivalence := by
  intro _
  obtain ⟨-, hB, -, -, -, -, -, F, hF, hE, -⟩ := h
  have : (unmopFunctor (EndMonoidal M.toGrayMonoid.tensorUnit)).IsEquivalence :=
    (unmopEquiv _).isEquivalence_functor
  refine ⟨F ⋙ unmopFunctor _, inferInstance, inferInstance, fun b => ⟨⟨⟩, ?_⟩,
    fun _ _ => inferInstanceAs (F ⋙ unmopFunctor _).IsEquivalence⟩
  obtain rfl : M.toGrayMonoid.tensorUnit = b := Subsingleton.elim _ _
  exact ⟨Bicategory.Equivalence.id _⟩

/-- The endomorphisms of the unit object of a semistrict delooping of a ribbon category and those of
the unit object of its monoidal bicategory are equivalent braided categories. -/
theorem exists_isEquivalence_unit {θ : 𝟭 C ≅ 𝟭 C} {S : Pivotal P}
    (h : DouglasReutter.IsRibbonDelooping k θ S) :
    let _ := endBraided M.toGrayMonoid
    let _ := pointsBraided C
    ∃ (F : DeloopingPoints.Pts C ⥤ EndMonoidal M.toGrayMonoid.tensorUnit) (_ : F.Braided),
      F.IsEquivalence := by
  intro _ _
  obtain ⟨F, hF, hE, -⟩ := exists_isBiequivalence h
  let T : DeloopingPoints.Pts C ⥤ C := DeloopingPoints.toBase
  let _ : T.Monoidal := DeloopingPoints.toBaseMonoidal
  let _ : T.Braided :=
    { braided := fun X Y => (Category.id_comp _).trans
        ((endSwap_deloop deloopTheta X Y).trans (Category.comp_id _).symm) }
  have : T.IsEquivalence := DeloopingPoints.baseEquiv.isEquivalence_functor
  exact ⟨T ⋙ F, inferInstance, inferInstance⟩

end SharedLemmasB.RibbonDeloopings
