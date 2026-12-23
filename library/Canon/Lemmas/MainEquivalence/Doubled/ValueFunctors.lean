import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.NoetherianGenerators
import Canon.Lemmas.StatementNotions.WebsterWilliamson.KoszulTower

/-!
# Values of a left adjoint

Let `e : C ⥤ D` be an exact functor with an exact right adjoint that preserves coproducts, and `O` a
compact object.  The maps from `e O` to the shifts of `e N` are the values at `N` of a homological
functor that preserves coproducts.

## Main results

* `CategoryTheory.Triangulated.exists_valueFunctor`: the functor.
-/

universe w v v' u u'

open CategoryTheory Limits Opposite Pretriangulated SatakeTheory.CoarseFunctor.Vanishing

open Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

section Shift

variable [HasShift C ℤ] [HasShift D ℤ] {e : C ⥤ D} [e.CommShift ℤ] {r : D ⥤ C} (adj : e ⊣ r)

/-- Maps to a shift, through an adjunction. -/
def shiftAdjunctionEquiv (O : C) (i : ℤ) (M : D) : (e.obj O ⟶ M⟦i⟧) ≃ (O⟦-i⟧ ⟶ r.obj M) :=
  (((shiftEquiv' D (-i) i (neg_add_cancel i)).toAdjunction.homEquiv (e.obj O) M).symm.trans
    ((e.commShiftIso (-i)).app O).symm.homFromEquiv).trans (adj.homEquiv (O⟦-i⟧) M)

theorem shiftAdjunctionEquiv_comp {O : C} {i : ℤ} {M M' : D} (f : e.obj O ⟶ M⟦i⟧) (φ : M ⟶ M') :
    shiftAdjunctionEquiv adj O i M' (f ≫ φ⟦i⟧' ) = shiftAdjunctionEquiv adj O i M f ≫ r.map φ := by
  refine Eq.trans (congrArg (adj.homEquiv _ _) ?_) (adj.homEquiv_naturality_right _ φ)
  exact (congrArg (((e.commShiftIso (-i)).app O).symm.inv ≫ ·) ((shiftEquiv' D (-i) i
    (neg_add_cancel i)).toAdjunction.homEquiv_naturality_right_symm f φ)).trans
      (Category.assoc _ _ _).symm

end Shift

variable [Preadditive C] (k : Type*) [Field k] [Linear k C] {O : C}
  (hO : factorsFiniteSums.{w} C O)

include hO

/-- The morphisms from a compact object preserve coproducts. -/
theorem preservesCoproducts_linearCoyoneda (J : Type w) [Small.{v} J] [HasCoproductsOfShape J C] :
    PreservesColimitsOfShape (Discrete J) ((linearCoyoneda k C).obj (op O)) := by
  have (Y : J → C) := preservesColimit_preadditiveCoyonedaObj (hO Y)
  have : PreservesColimitsOfShape (Discrete J) (preadditiveCoyonedaObj O) :=
    preservesColimitsOfShape_of_discrete _
  have : PreservesColimitsOfShape (Discrete J)
      ((linearCoyoneda k C).obj (op O) ⋙ forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v}) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete J)
      (preadditiveCoyonedaObj O ⋙ forget₂ (ModuleCat (End O)ᵐᵒᵖ) AddCommGrpCat.{v}))
  exact preservesColimitsOfShape_of_reflects_of_preserves _
    (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})

variable [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **The functor of values**: the maps from the image of a compact object under a left adjoint. -/
theorem exists_valueFunctor [UnivLE.{w, v}] [HasCoproducts.{w} C] {e : C ⥤ D} [e.CommShift ℤ]
    [e.IsTriangulated] {r : D ⥤ C} [r.CommShift ℤ] [r.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) r] (adj : e ⊣ r) (i : ℤ) :
    ∃ (V : C ⥤ ModuleCat.{v} k) (E : ∀ N, (e.obj O ⟶ (e.obj N)⟦i⟧) ≃ V.obj N), V.IsHomological ∧
      (∀ J : Type w, PreservesColimitsOfShape (Discrete J) V) ∧
      ∀ {N N'} (f : e.obj O ⟶ (e.obj N)⟦i⟧) (φ : N ⟶ N'),
        E N' (f ≫ (e.map φ)⟦i⟧' ) = V.map φ (E N f) := by
  have (J : Type w) := preservesCoproducts_linearCoyoneda k
    (ObjectProperty.le_shift _ (-i) _ hO) J
  have (J : Type w) : PreservesColimitsOfShape (Discrete J) e := adj.leftAdjoint_preservesColimits.1
  exact ⟨e ⋙ r ⋙ (linearCoyoneda k C).obj (op (O⟦-i⟧)),
    fun N => shiftAdjunctionEquiv adj O i (e.obj N), inferInstance, fun J => inferInstance,
    fun f φ => shiftAdjunctionEquiv_comp adj f (e.map φ)⟩

end CategoryTheory.Triangulated

end
