import Canon.Lemmas.SatakeTheory.Tori.Localisation.Reading

/-!
# Objects given by pulled back sheaves

A sheaf on a prestack gives an object of a family of sections from a map of the points over an
operation to the dg points of the prestack.  The object of a pulled back sheaf is given by the
composite with the map of prestacks.

## Main results

* `SatakeTheory.comp_ofSections`: restriction of sections along a map of spaces.
* `SatakeTheory.underlyingPullback_ofSections`: pullback of sheaves.
-/

universe u w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat

noncomputable section

namespace SatakeTheory

section Sections

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {X : O} {r : Fin (π.obj X).card}
  (hr : ∀ s, s = r) {B E W K K' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  (p : E ⟶ B ⊗ NFin.{w}) {a : K ⟶ B} {a' : K' ⟶ B} {c : K' ⟶ K}
  (R : sectionsAlong p a ⟶ sectionsAlong p a')
  (hR : R ≫ (underlying (coCartesianSectionsProj p (a' ▷ NFin.{w}))).ι ≫
      (coCartesianSections p (a' ▷ NFin.{w})).ι ≫ fst _ _ =
    (underlying (coCartesianSectionsProj p (a ▷ NFin.{w}))).ι ≫
      (coCartesianSections p (a ▷ NFin.{w})).ι ≫ fst _ _ ≫ (MonoidalClosed.pre c).app E)
  (j : pullback (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
    Δ[0] ⟶ nerve (Operation π)) ω ⟶ K') (hj : j ≫ a' = pullback.snd _ _ ≫ β)
  (hjc : (j ≫ c) ≫ a = pullback.snd _ _ ≫ β)

include hR in
/-- **Objects given by sections restricted along a map of spaces.** -/
theorem comp_ofSections : R ≫ correspondenceFamily.ofSections hr ω β p a' j hj =
    correspondenceFamily.ofSections hr ω β p a (j ≫ c) hjc := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine congrArg (Sigma.mk _) (Subtype.ext ?_)
  change partPoints.toSpace hr ω j _ ≫ K' ◁ SSet.yonedaEquiv.symm (R.app _ x) ≫
      sectionsEvaluation p a' =
    partPoints.toSpace hr ω (j ≫ c) _ ≫ K ◁ SSet.yonedaEquiv.symm x ≫ sectionsEvaluation p a
  rw [← SSet.yonedaEquiv_symm_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    LanglandsSpectral.sectionsEvaluation_restrict p R hR, MonoidalCategory.whisker_exchange_assoc,
    ← Category.assoc]
  refine congrArg (· ≫ K ◁ SSet.yonedaEquiv.symm x ≫ sectionsEvaluation p a) ?_
  exact (lift_whiskerRight _ _ _).trans (congrArg₂ lift (Category.assoc _ _ _) rfl)

end Sections

variable {k : Type u} [Field k] [CharZero k]

/-- **Objects given by sheaves pulled back** along a map of prestacks. -/
theorem underlyingPullback_ofSections {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
    {P : O} {r : Fin (π.obj P).card} (hr : ∀ s, s = r) {V : SSet.{u + 1}}
    {ω : V ⟶ nerve (Operation π)} {β : V ⟶ DGAlgebra k} {Y Z : Prestack k} (f : Y ⟶ Z)
    (j : pullback (SSet.const (nerveEquiv.symm (Operation.identity P r)) :
      Δ[0] ⟶ nerve (Operation π)) ω ⟶ Prestack.dgPoints Y)
    (hj : j ≫ Prestack.dgPoints.algebra Y = pullback.snd _ _ ≫ β)
    (hj' : (j ≫ Prestack.dgPointsMap f) ≫ Prestack.dgPoints.algebra Z = pullback.snd _ _ ≫ β) :
    Prestack.underlyingPullback f ≫ correspondenceFamily.ofSections hr ω β (moduleFamilyProj k)
        (Prestack.dgPoints.algebra Y) j hj =
      correspondenceFamily.ofSections hr ω β (moduleFamilyProj k) (Prestack.dgPoints.algebra Z)
        (j ≫ Prestack.dgPointsMap f) hj' :=
  comp_ofSections hr (moduleFamilyProj k) (Prestack.underlyingPullback f) rfl j hj hj'

end SatakeTheory

end
