import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Lifting
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# Mapping spaces out of corepresentable diagrams, and restriction along monomorphisms

The mapping space out of the diagram corepresented by an index is the level at that index, and
restriction along a monomorphism of diagrams into an injectively fibrant one is a Kan fibration.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

/-- Anodyne extensions are monomorphisms. -/
theorem mono_of_anodyneExtensions {A B : SSet.{u}} {i : A ⟶ B} (hi : SSet.anodyneExtensions i) :
    Mono i := by
  suffices SSet.anodyneExtensions.{u} ≤ MorphismProperty.monomorphisms _ from this _ hi
  rw [SSet.anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape]
  refine MorphismProperty.retracts_le_iff.2 ?_
  refine le_trans (MorphismProperty.transfiniteCompositionsOfShape_monotone ℕ ?_)
    (MorphismProperty.transfiniteCompositionsOfShape_le _ _)
  rw [MorphismProperty.pushouts_le_iff, MorphismProperty.coproducts_le_iff]
  exact J_le_monomorphisms

namespace mapSpace

variable {J : Type} [SmallCategory J]

/-- The diagram corepresented by an index, with discrete levels, in a universe containing that of
the index category. -/
abbrev uliftCorep (j : J) : J ⥤ SSet.{u} :=
  coyoneda.obj (op j) ⋙ uliftFunctor.{u, 0} ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The map of corepresented diagrams given by a map of indices. -/
abbrev uliftCorepMap {j j' : J} (a : j ⟶ j') : uliftCorep.{u} j' ⟶ uliftCorep j :=
  Functor.whiskerRight (coyoneda.map a.op) _

/-- The level at an index as the mapping space out of the diagram it corepresents. -/
def evalUliftCorep (j : J) (Y : J ⥤ SSet.{u}) : mapSpace (uliftCorep j) Y ≅ Y.obj j where
  hom :=
    { app := fun l ↦ ↾fun α ↦ (α.app j).app l (⟨𝟙 j⟩, idSimplex l)
      naturality := fun l l' a ↦ by
        ext α
        refine Eq.trans ?_ (NatTrans.naturality_apply (α.app j) a _)
        exact congrArg (fun t ↦ (α.app j).app l' (⟨𝟙 j⟩, t))
          (SSet.stdSimplex.objEquiv.injective
            ((Category.id_comp a.unop).trans (Category.comp_id a.unop).symm)) }
  inv :=
    { app := fun l ↦ ↾fun y ↦
        { app := fun k ↦
            { app := fun m ↦ ↾fun x ↦
                (Y.map x.1.down).app m ((Y.obj j).map (SSet.stdSimplex.objEquiv x.2).op y)
              naturality := fun m m' b ↦ by
                ext ⟨⟨φ⟩, t⟩
                refine Eq.trans ?_ (NatTrans.naturality_apply (Y.map φ) b _)
                exact congrArg ((Y.map φ).app m')
                  ((Y.obj j).map_comp_apply (SSet.stdSimplex.objEquiv t).op b y) }
          naturality := fun k k' b ↦ by
            apply SSet.hom_ext
            intro m
            ext ⟨⟨φ⟩, t⟩
            exact ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_comp φ b) m) _ }
      naturality := fun l l' a ↦ by
        ext y
        refine NatTrans.ext (funext fun k ↦ ?_)
        apply SSet.hom_ext
        intro m
        ext ⟨⟨φ⟩, t⟩
        exact congrArg ((Y.map φ).app m) (Functor.map_comp_apply (Y.obj j) _ _ y).symm }
  hom_inv_id := by
    apply SSet.hom_ext
    intro l
    ext α
    refine NatTrans.ext (funext fun k ↦ ?_)
    apply SSet.hom_ext
    intro m
    ext ⟨⟨φ⟩, t⟩
    change (Y.map φ).app m ((Y.obj j).map (SSet.stdSimplex.objEquiv t).op
      ((α.app j).app l (⟨𝟙 j⟩, idSimplex l))) = (α.app k).app m (⟨φ⟩, t)
    refine (congrArg _ (NatTrans.naturality_apply (α.app j) (SSet.stdSimplex.objEquiv t).op
      ((⟨𝟙 j⟩, idSimplex l) : ((uliftCorep j).obj j).obj l × _)).symm).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality φ) m) _).symm.trans ?_
    exact congrArg (fun p ↦ (α.app k).app m p) (Prod.ext (ULift.ext _ _ (Category.id_comp φ))
      (SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv t))))
  inv_hom_id := by
    apply SSet.hom_ext
    intro l
    ext y
    change (Y.map (𝟙 j)).app l ((Y.obj j).map (𝟙 l.unop).op y) = y
    simp

/-- Restriction along a map of corepresented diagrams is the map of levels. -/
theorem precomp_uliftCorepMap {j j' : J} (a : j ⟶ j') (Y : J ⥤ SSet.{u}) :
    precomp (uliftCorepMap a) Y ≫ (evalUliftCorep j' Y).hom =
      (evalUliftCorep j Y).hom ≫ Y.map a := by
  apply SSet.hom_ext
  intro l
  ext α
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality a) l) _)
  exact congrArg (fun p ↦ (α.app j').app l (p, idSimplex l))
    (ULift.ext _ _ ((Category.comp_id a).trans (Category.id_comp a).symm))

section

variable {X Y : J ⥤ SSet.{0}}

/-- The diagram corepresented by an index, with discrete levels, in the universe of the index
category. -/
abbrev corep (j : J) : J ⥤ SSet.{0} :=
  coyoneda.obj (op j) ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The map of corepresented diagrams given by a map of indices. -/
abbrev corepMap {j j' : J} (a : j ⟶ j') : corep j' ⟶ corep j :=
  Functor.whiskerRight (coyoneda.map a.op) _

/-- At the universe of the index category nothing is lifted. -/
def corepIso (j : J) : corep j ≅ uliftCorep.{0} j :=
  Functor.isoWhiskerRight (NatIso.ofComponents (fun _ ↦ Equiv.ulift.symm.toIso) (fun _ ↦ rfl)) _ ≪≫
    Functor.associator _ _ _

/-- The level at an index as the mapping space out of the diagram it corepresents. -/
def evalCorep (j : J) (Y : J ⥤ SSet.{0}) : mapSpace (corep j) Y ≅ Y.obj j where
  hom :=
    { app := fun l ↦ ↾fun α ↦ (α.app j).app l (𝟙 j, idSimplex l)
      naturality := fun _ _ a ↦
        (precomp (corepIso j).inv Y ≫ (evalUliftCorep j Y).hom).naturality a }
  inv :=
    { app := fun l ↦ ↾fun y ↦
        { app := fun k ↦
            { app := fun m ↦ ↾fun x ↦
                (Y.map x.1).app m ((Y.obj j).map (SSet.stdSimplex.objEquiv x.2).op y)
              naturality := fun _ _ b ↦
                ((((evalUliftCorep j Y).inv ≫
                  precomp (corepIso j).hom Y).app l y).app k).naturality b }
          naturality := fun _ _ b ↦
            (((evalUliftCorep j Y).inv ≫ precomp (corepIso j).hom Y).app l y).naturality b }
      naturality := fun _ _ a ↦
        ((evalUliftCorep j Y).inv ≫ precomp (corepIso j).hom Y).naturality a }
  hom_inv_id := by
    change (precomp (corepIso j).inv Y ≫ (evalUliftCorep j Y).hom) ≫
      (evalUliftCorep j Y).inv ≫ precomp (corepIso j).hom Y = 𝟙 _
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← precomp_comp, Iso.hom_inv_id, precomp_id]
  inv_hom_id := by
    change ((evalUliftCorep j Y).inv ≫ precomp (corepIso j).hom Y) ≫
      precomp (corepIso j).inv Y ≫ (evalUliftCorep j Y).hom = 𝟙 _
    rw [Category.assoc, ← Category.assoc (precomp (corepIso j).hom Y), ← precomp_comp,
      Iso.inv_hom_id, precomp_id, Category.id_comp, Iso.inv_hom_id]

/-- Restriction along a map of corepresented diagrams is the map of levels. -/
theorem precomp_corepMap {j j' : J} (a : j ⟶ j') (Y : J ⥤ SSet.{0}) :
    precomp (corepMap a) Y ≫ (evalCorep j' Y).hom = (evalCorep j Y).hom ≫ Y.map a := by
  change precomp (corepMap a) Y ≫ precomp (corepIso j').inv Y ≫ (evalUliftCorep j' Y).hom =
    (precomp (corepIso j).inv Y ≫ (evalUliftCorep j Y).hom) ≫ Y.map a
  rw [Category.assoc, ← precomp_uliftCorepMap, ← Category.assoc, ← Category.assoc, ← precomp_comp,
    ← precomp_comp]
  rfl

end

/-- The pushout-product of a monomorphism of diagrams with a horn inclusion is a levelwise
anodyne extension. -/
theorem anodyneExtensions_box_app {X X' : J ⥤ SSet.{u}} (f : X ⟶ X') [Mono f] {K L : SSet.{u}}
    {i : K ⟶ L} (hi : SSet.modelCategoryQuillen.J i) (j : J) :
    SSet.anodyneExtensions ((box f i).app j) := by
  let a := Functor.whiskerLeft X ((tensoringRight SSet.{u}).map i)
  let b := Functor.whiskerRight f (tensorRight K)
  let sq : (curriedTensor SSet.{u}).PushoutObjObj (f.app j) i :=
    { pt := (boxObj f i).obj j
      inl := (pushout.inr a b).app j
      inr := (pushout.inl a b).app j
      isPushout := ((IsPushout.of_hasPushout a b).map ((evaluation J SSet.{u}).obj j)).flip
      ι := (box f i).app j
      inl_ι := by
        rw [← NatTrans.comp_app, box, pushout.inr_desc]
        rfl
      inr_ι := by
        rw [← NatTrans.comp_app, box, pushout.inl_desc]
        rfl }
  exact SSet.anodyneExtensions_pushoutObjObjι sq (by
    rw [SSet.anodyneExtensions_eq_llp_rlp]
    exact MorphismProperty.le_llp_rlp _ _ hi)

/-- Restriction along a monomorphism into an injectively fibrant diagram is a Kan fibration. -/
theorem fibration_precomp {X X' Z : J ⥤ SSet.{u}} (f : X ⟶ X') [Mono f]
    (hZ : IsInjectivelyFibrant Z) : Fibration (precomp f Z) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro K L i hi
  refine hasLiftingProperty_of_box f i fun u ↦
    hZ _ ?_ (fun j ↦ .of_anodyne (anodyneExtensions_box_app f hi j)) u
  have := fun j ↦ mono_of_anodyneExtensions (anodyneExtensions_box_app f hi j)
  exact NatTrans.mono_of_mono_app _

end mapSpace

end Canon
