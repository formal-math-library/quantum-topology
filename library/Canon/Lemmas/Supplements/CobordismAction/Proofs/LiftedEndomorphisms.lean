import Canon.Lemmas.Supplements.CobordismAction.EndomorphismFamilies
import Canon.Lemmas.Supplements.CobordismAction.LiftRestriction
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LargeLifts

/-!
# The 2-endomorphisms of lifted objects

The 2-endomorphisms of the objects of a small 3-uple simplicial space, lifted to a larger universe,
are those of the lifted objects.

## Main definition

* `Supplements.twoEndomorphismFamiliesUliftIso`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherBord HigherCat CobordismLurie CobordismLurie.AnyUniverse

universe u v w

noncomputable section

namespace Supplements

/-- 3-uple simplicial spaces in a larger universe. -/
abbrev liftUple : NUpleSimplicialSpace.{0} 3 ⥤ NUpleSimplicialSpace.{u} 3 :=
  (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0}

/-- The simplices of a lifted simplicial set. -/
def liftElements (X : SSet.{0}) : X.Elements ⥤ (liftSSet.{u} X).Elements where
  obj x := ⟨x.1, ULift.up x.2⟩
  map f := ⟨f.1, congrArg ULift.up f.2⟩

section Shapes

/-- The parameters of families in a larger universe are the lifted parameters. -/
def familyParamLift : familyParam.{u} ≅ familyParam.{0} ⋙ liftUple.{u} :=
  NatIso.ofComponents (fun c => NatIso.ofComponents (fun _ => (SSet.Ulift.simplexIso c.2).symm)
    fun _ => rfl) fun _ => rfl

/-- Families of cells of one kind in a larger universe are the lifted families. -/
def shapeLift (F : (Fin 3 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type) :
    (CategoryTheory.Prod.fst _ _ ⋙ F ⋙ discreteCells.{u}) ⊗ familyParam.{u} ≅
      ((CategoryTheory.Prod.fst _ _ ⋙ F ⋙ discreteCells.{0}) ⊗ familyParam.{0}) ⋙ liftUple.{u} :=
  NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ =>
    Equiv.toIso
      { toFun := fun z => ULift.up (ULift.up z.1.down, SSet.stdSimplex.objEquiv.symm
          (SSet.stdSimplex.objEquiv z.2))
        invFun := fun z => (ULift.up z.down.1.down, SSet.stdSimplex.objEquiv.symm
          (SSet.stdSimplex.objEquiv z.down.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }) fun _ => rfl) fun _ => rfl) fun _ => rfl

/-- The shapes in a larger universe are the lifted shapes. -/
def familyShapeLift : familyShape.{u} ≅ familyShape.{0} ⋙ liftUple.{u} :=
  shapeLift yoneda

/-- The looped parts of the shapes in a larger universe are the lifted looped parts. -/
def loopedFamilyShapeLift : loopedFamilyShape.{u} ≅ loopedFamilyShape.{0} ⋙ liftUple.{u} :=
  shapeLift loopedCell

/-- The looped parts of the lifted shapes lie in them as the lifted looped parts. -/
theorem ι_familyShapeLift : loopedFamilyShape.ι.{u} ≫ familyShapeLift.hom =
    loopedFamilyShapeLift.hom ≫ Functor.whiskerRight loopedFamilyShape.ι.{0} liftUple :=
  rfl

/-- The parameters of the lifted shapes are the lifted parameters. -/
theorem param_familyParamLift : familyShape.param.{u} ≫ familyParamLift.hom =
    familyShapeLift.hom ≫ Functor.whiskerRight familyShape.param.{0} liftUple :=
  rfl

end Shapes

section Iso

variable {K : Type} [SmallCategory K] {E D : K ⥤ SSet.{u}} (p : E ⟶ D)
  {S A B S' A' B' : K ⥤ SSet.{u}} {i : S ⟶ A} {i' : S' ⟶ A'} {r : A ⟶ B} {r' : A' ⟶ B'}
  (s : S' ⟶ S) (a : A' ⟶ A) (b : B' ⟶ B)

/-- Restriction of transformations along an isomorphism is an isomorphism. -/
theorem isIso_coherentNat_precomp [IsIso a] (E : K ⥤ SSet.{u}) :
    IsIso (coherentNat.precomp a E) :=
  ⟨coherentNat.precomp (inv a) E, by rw [← coherentNat.precomp_comp, IsIso.inv_hom_id,
    coherentNat.precomp_id], by rw [← coherentNat.precomp_comp, IsIso.hom_inv_id,
    coherentNat.precomp_id]⟩

/-- Restriction of lifts along isomorphisms of shapes is an isomorphism. -/
theorem isIso_liftSpace_restrict [IsIso s] [IsIso a] (h : i' ≫ a = s ≫ i) (h' : r' ≫ b = a ≫ r)
    {z : (coherentNat B E) _⦋0⦌} {z' : (coherentNat B' E) _⦋0⦌}
    (hz : (coherentNat.precomp b E).app _ z = z') :
    IsIso (liftSpace.restrict p s a b h h' hz) := by
  have := isIso_coherentNat_precomp s E
  have := isIso_coherentNat_precomp s D
  have := isIso_coherentNat_precomp a E
  have := isIso_coherentNat_precomp a D
  have : IsIso (liftData.restrict p s a h) := hoPullback.isIso_map _ _ _ _ _
  exact hoPullback.isIso_map _ _ _ _ _

end Iso

variable {E D : NUpleSimplicialSpace.{0} 3}

/-- The families of lifted objects are the lifted families. -/
theorem familyCells_lift (E : NUpleSimplicialSpace.{0} 3) :
    familyCells E ⋙ transformationVertices.ulift.{u} familyParam E ⋙
        CategoryOfElements.map (transformationVertices.precomp _ familyParamLift.hom) =
      (liftElements E.core).prod (𝟭 _) ⋙ familyCells (liftUple.{u}.obj E) :=
  rfl

/-- The lifts for the lifted shapes are the lifts for the shapes in the larger universe. -/
def liftsShapeIso {E D : NUpleSimplicialSpace.{u} 3} (p : E ⟶ D) :
    lifts p (Functor.whiskerRight loopedFamilyShape.ι.{0} liftUple)
        (Functor.whiskerRight familyShape.param.{0} liftUple) ≅
      CategoryOfElements.map (transformationVertices.precomp E familyParamLift.hom) ⋙
        lifts p loopedFamilyShape.ι familyShape.param :=
  let ρ := lifts.restrict p loopedFamilyShapeLift.hom familyShapeLift.hom familyParamLift.hom
    ι_familyShapeLift param_familyParamLift
  have : ∀ x, IsIso (ρ.app x) := fun x => isIso_liftSpace_restrict p
    (loopedFamilyShapeLift.hom.app _) (familyShapeLift.hom.app _) (familyParamLift.hom.app x.1.unop)
    (congr_app ι_familyShapeLift _) (congr_app param_familyParamLift _) rfl
  @asIso _ _ _ _ ρ (NatIso.isIso_of_isIso_app ρ)

/-- **The 2-endomorphisms of lifted objects are the lifted 2-endomorphisms.** -/
def twoEndomorphismFamiliesUliftIso (p : E ⟶ D) : twoEndomorphismFamilies p ⋙ liftUple.{u} ≅
    liftElements E.core ⋙ twoEndomorphismFamilies (liftUple.{u}.map p) :=
  Functor.curry.mapIso (Functor.isoWhiskerLeft (familyCells E)
    (liftsUliftIso.{u} (p := p) loopedFamilyShape.ι familyShape.param ≪≫
      Functor.isoWhiskerLeft (transformationVertices.ulift familyParam E)
        (liftsShapeIso (liftUple.map p))))

end Supplements

end
