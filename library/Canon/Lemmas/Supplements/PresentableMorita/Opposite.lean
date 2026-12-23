import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.Opposite
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.Lemmas.InfinityCat.Straightening.Point
import Canon.Lemmas.FurtherNotions.SelfModule.ChangeOfAlgebra

/-!
# Opposite infinity-categories

Passing to opposites is an equivalence of the infinity-category of infinity-categories with itself.
It reverses families of functors.  So it is defined on families over `⦋n⦌ᵒᵖ ⋆ ⦋n⦌`: as the spaces of
functors are Kan complexes, these are determined by either half.

## Main definition and results

* `Supplements.IsOpposite T`: the map `T` takes families of infinity-categories to their
  opposites.
* `Supplements.exists_isOpposite`: there is such a map.
* `Supplements.IsOpposite.isEquivalence`, `Supplements.IsOpposite.exists_value`: it is an
  equivalence, with opposite values.
* `Supplements.IsOpposite.areNaturallyEquivalent_ofNerve`: on strict families it is the strict
  opposite.
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace ComplementaryLemmas.TwistedMaps

open CoherentNerve

variable (C : Type w) [Category.{v} C] [SimplicialCategory C]

/-- Maps as constant families over `⦋n⦌ᵒᵖ ⋆ ⦋n⦌`. -/
def constant : C ⥤ TwistedMaps C where
  obj X := X
  map {X Y} f := (homEquiv' (C := TwistedMaps C) X Y).symm
    (constSimplex f (op (SimplexCategory.edgewise.obj ⦋0⦌)))
  map_id X := (Equiv.symm_apply_eq (homEquiv' (C := TwistedMaps C) X X)).2 <| by
    refine Eq.trans ?_ (homEquiv'_id (C := TwistedMaps C) X).symm
    refine (congrArg ((sHom X X).map _) (homEquiv'_id X)).trans ?_
    exact (NatTrans.naturality_apply (eId SSet X) _ PUnit.unit).symm
  map_comp {X Y Z} f g := (Equiv.symm_apply_eq (homEquiv' (C := TwistedMaps C) X Z)).2 <| by
    refine Eq.trans ?_ (homEquiv'_comp (C := TwistedMaps C) _ _).symm
    refine (sHomComp_constSimplex f g _).symm.trans ?_
    exact congrArg ((sHomComp (C := TwistedMaps C) X Y Z).app (op ⦋0⦌))
      (Prod.ext (Equiv.apply_symm_apply _ _).symm (Equiv.apply_symm_apply _ _).symm)

/-- The second halves of constant families are the maps. -/
theorem constant_comp_target : constant C ⋙ underlying (target C) = 𝟭 C := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  refine (underlying_map (target C) ((constant C).map f)).trans
    ((Equiv.symm_apply_eq (homEquiv' X Y)).2 ?_)
  refine (congrArg ((target C).map X Y |>.app _) (Equiv.apply_symm_apply _ _)).trans ?_
  exact (map_constSimplex f _).trans (constSimplex_zero f)

end ComplementaryLemmas.TwistedMaps

namespace InfinityCat.CatObj

/-- The opposite infinity-category. -/
protected def op (X : CatObj.{u}) : CatObj.{u} :=
  (⟨X.carrier.op, SSet.JoyalHorn.quasicategory_op⟩ : SSet.QCat.{u})

/-- The opposites of functors: a family over `Δⁿ` gives one over its opposite. -/
def opMaps (X Y : CatObj.{u}) :
    (mappingSpace X Y : SSet.{u}).op ⟶ (mappingSpace X.op Y.op : SSet.{u}) :=
  Subcomplex.lift (opFunctor.map (mappingSpace X Y).ι ≫ ComplementaryLemmas.opMaps _ _) (by
    rintro d _ ⟨x, rfl⟩ e
    exact isInvertibleEdge_of_edge_eq (NatTrans.naturality_apply (ComplementaryLemmas.opMaps _ _) e.op _)
      (((opObjEquiv x).2 (SimplexCategory.rev.map e)).opEdge.map (ComplementaryLemmas.opMaps _ _)))

/-- Functors of opposite infinity-categories are opposites of functors, in families. -/
instance isIso_opMaps (X Y : CatObj.{u}) : IsIso (opMaps X Y) := by
  have : ∀ d, IsIso ((opMaps X Y).app d) := fun d => (isIso_iff_bijective _).2
    ⟨fun x y h => ?_, fun z => ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · have h' := ((isIso_iff_bijective ((ComplementaryLemmas.opMaps X.carrier Y.carrier).app d)).1
      inferInstance).1 (congrArg Subtype.val h)
    exact opObjEquiv.injective (Subtype.ext (congrArg opObjEquiv h'))
  · obtain ⟨x, hx⟩ := ((isIso_iff_bijective ((ComplementaryLemmas.pairOpMaps (Pair.maximal X.carrier)
      (Pair.maximal Y.carrier)).app d)).1 inferInstance).2 ⟨z, fun _ _ _ => trivial⟩
    exact ⟨opObjEquiv.symm (opObjEquiv x).1, congrArg Subtype.val hx⟩

/-- The simplicial functor that takes an infinity-category to its opposite, and families over
`⦋n⦌ᵒᵖ ⋆ ⦋n⦌` to the opposites of their restrictions to `⦋n⦌ᵒᵖ`. -/
def opposite : EnrichedFunctor SSet.{u} (ComplementaryLemmas.TwistedMaps CatObj.{u}) CatObj.{u} where
  obj X := CatObj.op X
  map X Y := twistedDiagonal _ ≫ fst _ _ ≫ opMaps X Y
  map_id X := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine Subtype.ext (Functor.functorHom_ext fun c f => ?_)
    exact ConcreteCategory.hom_ext _ _ fun a => rfl
  map_comp X Y Z := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine Subtype.ext (Functor.functorHom_ext fun c f => ?_)
    exact ConcreteCategory.hom_ext _ _ fun a => rfl

/-- Restricting families over `⦋n⦌ᵒᵖ ⋆ ⦋n⦌` to `⦋n⦌` is a trivial fibration. -/
theorem trivialFibrations_target : trivialFibrations
    (CoherentNerve.mapOfEnriched (ComplementaryLemmas.TwistedMaps.target CatObj.{u})) :=
  CoherentNerve.rlp_monomorphisms_mapOfEnriched _ Function.surjective_id fun X Y =>
    @SSet.TwistedArrow.rlp_target _ (kanComplex_core_of_innerHorns (sHom X.carrier Y.carrier))

/-- Passing to opposites is a trivial fibration. -/
theorem trivialFibrations_opposite :
    trivialFibrations (CoherentNerve.mapOfEnriched opposite.{u}) :=
  CoherentNerve.rlp_monomorphisms_mapOfEnriched _
    (fun X => ⟨CatObj.op X, ObjectProperty.FullSubcategory.ext (ComplementaryLemmas.op_op X.carrier)⟩)
    fun X Y => by
      have hi : IsIso (opMaps X Y) := isIso_opMaps X Y
      have h := ((MorphismProperty.monomorphisms SSet.{u}).rlp.cancel_right_of_respectsIso
        (twistedDiagonal _ ≫ fst _ _) (opMaps X Y)).2 (@SSet.TwistedArrow.rlp_source _
          (kanComplex_core_of_innerHorns (sHom X.carrier Y.carrier)))
      rw [Category.assoc] at h
      exact h

/-- The opposites of functors. -/
def strictOpposite : CatObj.{u} ⥤ CatObj.{u} where
  obj := CatObj.op
  map f := SSet.opFunctor.map f

/-- The opposites of constant families are the opposites of functors. -/
theorem constant_comp_opposite :
    ComplementaryLemmas.TwistedMaps.constant CatObj.{u} ⋙ CoherentNerve.underlying opposite =
      strictOpposite := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  refine (CoherentNerve.underlying_map opposite _).trans
    ((Equiv.symm_apply_eq (homEquiv' _ _)).2 ?_)
  refine (congrArg ((opposite.map X Y).app _) (Equiv.apply_symm_apply _ _)).trans ?_
  refine (congrArg ((opMaps X Y).app (op ⦋0⦌)) (congrArg opObjEquiv.symm
    ((CoherentNerve.map_constSimplex f _).trans (CoherentNerve.constSimplex_zero f)))).trans ?_
  exact Subtype.ext (Functor.functorHom_ext fun c g => ConcreteCategory.hom_ext _ _ fun a => rfl)

end InfinityCat.CatObj

namespace Supplements

open InfinityCat ComplementaryLemmas CoherentNerve

/-- The map `T` takes families of infinity-categories to their opposites. -/
def IsOpposite (T : CatInfty.{u} ⟶ CatInfty.{u}) : Prop :=
  AreNaturallyEquivalent (mapOfEnriched (TwistedMaps.target CatObj.{u}) ≫ T)
    (mapOfEnriched CatObj.opposite.{u})

/-- **There is a map that takes infinity-categories to their opposites.** -/
theorem exists_isOpposite : ∃ T : CatInfty.{u} ⟶ CatInfty.{u}, IsOpposite T := by
  let hp := CatObj.trivialFibrations_target.{u}
  have h := (areNaturallyEquivalent_of_comp_eq hp
    (f := mapOfEnriched (TwistedMaps.target _) ≫ trivialFibrationSection hp) (g := 𝟙 _)
    (by rw [Category.assoc, trivialFibrationSection_comp, Category.comp_id,
      Category.id_comp])).comp_right (mapOfEnriched CatObj.opposite)
  rw [Category.assoc, Category.id_comp] at h
  exact ⟨_, h⟩

namespace IsOpposite

variable {T : CatInfty.{u} ⟶ CatInfty.{u}} (hT : IsOpposite T)

include hT

/-- Passing to opposites is an equivalence. -/
theorem isEquivalence : InfinityCat.IsEquivalence T := by
  have := Straightening.quasicategory_catInfty.{u}
  have : Quasicategory (SimplicialNerve CatObj.{u}) := this
  have h := FurtherNotions.isEquivalence_of_rlp CatObj.trivialFibrations_opposite.{u}
  exact (FurtherNotions.isEquivalence_of_rlp CatObj.trivialFibrations_target.{u}).of_comp_left
    (h.of_areNaturallyEquivalent hT.symm)

/-- The values are the opposites. -/
theorem exists_value (C : CatInfty.{u} _⦋0⦌) :
    ∃ e : (CatInfty.obj (T.app _ C)).obj ⟶ SSet.opFunctor.obj (CatInfty.obj C).obj,
      InfinityCat.IsEquivalence e := by
  obtain ⟨v, rfl⟩ : ∃ v, (mapOfEnriched (TwistedMaps.target CatObj.{u})).app _ v = C :=
    ⟨_, ConcreteCategory.congr_hom (NatTrans.congr_app
      (trivialFibrationSection_comp CatObj.trivialFibrations_target) _) C⟩
  obtain ⟨H, h₀, h₁, hH⟩ := hT
  exact ⟨(CatInfty.functor (MapEdge.component H h₀ h₁ v)).hom,
    CatTransfer.isEquivalence_functor (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH v))⟩

/-- On strict families the opposites are those of the functors. -/
theorem areNaturallyEquivalent_ofNerve :
    AreNaturallyEquivalent (ofNerve CatObj.{u} ≫ T)
      (nerveMap CatObj.strictOpposite ≫ ofNerve CatObj.{u}) := by
  let c := nerveMap (TwistedMaps.constant CatObj.{u}) ≫ ofNerve (TwistedMaps CatObj.{u})
  have hc {F : CatObj.{u} ⥤ CatObj.{u}} {G : EnrichedFunctor SSet (TwistedMaps CatObj.{u}) CatObj}
      (h : TwistedMaps.constant CatObj.{u} ⋙ CoherentNerve.underlying G = F) :
      c ≫ mapOfEnriched G = nerveMap F ≫ ofNerve CatObj.{u} := by
    subst h
    exact (Category.assoc _ _ _).trans (congrArg (nerveMap (TwistedMaps.constant CatObj.{u}) ≫ ·)
      (ofNerve_comp_mapOfEnriched G))
  exact (congrArg₂ AreNaturallyEquivalent ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ T) (hc (TwistedMaps.constant_comp_target CatObj.{u}))))
    (hc CatObj.constant_comp_opposite)).mp (hT.comp_left c)

end IsOpposite

end Supplements
