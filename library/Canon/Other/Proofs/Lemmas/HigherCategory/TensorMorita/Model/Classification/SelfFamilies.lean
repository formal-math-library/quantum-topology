import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleSource
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.PinnedPower

/-!
# Simplices read as families along a direction

A simplex of a level, restricted along the simplices of its entry in a direction, is a family of
simplices of the line there, constant along the simplices and natural. When its vertices are
degenerate the family is pinned, which gives a natural map to the pinned powers.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits

universe u

namespace Canon.MultiSimplicialSpace

open SimplicialSpace

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {n : ℕ} (i : Fin n) (X : MultiSimplicialSpace.{u} n)

/-- The restrictions of the simplices of a level along the simplices of its entry in a direction,
as families of simplices of the line there. -/
def selfFamily (k : (MultiSimplex n)ᵒᵖ) :
    discreteSpace ((directionShape.{u} i).obj k.unop) ⊗
        (Functor.const SimplexCategoryᵒᵖ).obj (X.obj k) ⟶ ((directions i).obj X).obj k where
  app p :=
    { app := fun l ↦ ↾fun z : ((directionShape.{u} i).obj k.unop).obj p × (X.obj k).obj l ↦
        (X.map (directionVertex i k.unop (SSet.stdSimplex.objEquiv z.1)).op).app l z.2
      naturality := fun l l' g ↦ ConcreteCategory.hom_ext _ _
        fun z : ((directionShape.{u} i).obj k.unop).obj p × (X.obj k).obj l ↦
          NatTrans.naturality_apply
            (X.map (directionVertex i k.unop (SSet.stdSimplex.objEquiv z.1)).op) g z.2 }
  naturality p q g := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun z : ((directionShape.{u} i).obj k.unop).obj p × (X.obj k).obj l ↦ ?_
    change (X.map (directionVertex i k.unop (g.unop ≫ SSet.stdSimplex.objEquiv z.1)).op).app l z.2 =
      (X.map ((directionFunctor i k.unop).map g.unop).op).app l
        ((X.map (directionVertex i k.unop (SSet.stdSimplex.objEquiv z.1)).op).app l z.2)
    rw [directionVertex, Functor.map_comp, Category.assoc, op_comp, X.map_comp]
    rfl

/-- The restrictions along the simplices of the entry in a direction are natural. -/
theorem selfFamily_naturality {k k' : (MultiSimplex n)ᵒᵖ} (u : k ⟶ k') :
    discreteSpaceMap ((directionShape.{u} i).map u.unop) ▷ _ ≫ selfFamily i X k ≫
        ((directions i).obj X).map u =
      _ ◁ (Functor.const SimplexCategoryᵒᵖ).map (X.map u) ≫ selfFamily i X k' := by
  refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun z : ((directionShape.{u} i).obj k'.unop).obj p × (X.obj k).obj l ↦ ?_)
  change (X.map (((directionFunctors i).map u.unop).app p.unop).op).app l
      ((X.map (directionVertex i k.unop
        (SSet.stdSimplex.objEquiv z.1 ≫ u.unop i)).op).app l z.2) =
    (X.map (directionVertex i k'.unop (SSet.stdSimplex.objEquiv z.1)).op).app l
      ((X.map u).app l z.2)
  have key : ∀ {a b c : MultiSimplex n} (f : a ⟶ b) (g : b ⟶ c) (z : (X.obj (op c)).obj l),
      (X.map f.op).app l ((X.map g.op).app l z) = (X.map (f ≫ g).op).app l z := fun f g z ↦ by
    rw [op_comp, X.map_comp, NatTrans.comp_app]
    rfl
  change _ = (X.map _).app l ((X.map u.unop.op).app l z.2)
  refine (key _ _ _).trans (Eq.trans ?_ (key _ _ _).symm)
  exact congrArg (fun f ↦ (X.map (Quiver.Hom.op f)).app l z.2)
    (directionVertex_comp i u.unop (SSet.stdSimplex.objEquiv z.1)).symm

/-- The simplices of a level as families of simplices of the lines, naturally. -/
noncomputable def selfPower : X ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
    powerFamily (directionShape.{u} i) ((directions i).obj X) where
  app k := curry (selfFamily i X k)
  naturality k k' u := by
    change (Functor.const SimplexCategoryᵒᵖ).map (X.map u) ≫ curry (selfFamily i X k') =
      curry (selfFamily i X k) ≫
        (MonoidalClosed.pre (discreteSpaceMap ((directionShape.{u} i).map u.unop))).app _ ≫
          (ihom _).map (((directions i).obj X).map u)
    rw [curry_pre_app_assoc, ← curry_natural_left, ← curry_natural_right, Category.assoc,
      selfFamily_naturality]

/-- The families given by simplices with degenerate vertices, at the vertices of the entry. -/
def selfVertices (k : (MultiSimplex n)ᵒᵖ) :
    discreteSpace (vertexPart ((directionShape.{u} i).obj k.unop) : SSet.{u}) ⊗
        (Functor.const SimplexCategoryᵒᵖ).obj ((pinnedEnds i X).obj k) ⟶
      ((directions i).obj X).obj k :=
  (discreteSpaceMap (vertexPart ((directionShape.{u} i).obj k.unop)).ι ▷ _) ≫
    (_ ◁ (Functor.const SimplexCategoryᵒᵖ).map ((pinnedEndsι i X).app k)) ≫ selfFamily i X k

/-- At the vertices the families are degenerate from the line over the index vanishing above the
direction. -/
theorem exists_selfVertices_eq {k : (MultiSimplex n)ᵒᵖ} {p l : SimplexCategoryᵒᵖ}
    (a : (vertexPart ((directionShape.{u} i).obj k.unop) : SSet.{u}).obj p)
    (x : ((pinnedEnds i X).obj k).obj l) :
    ∃ y : (X.obj (op ((directionFunctor i (zeroAbove i k.unop)).obj ⦋0⦌))).obj l,
      ((selfVertices i X k).app p).app l (a, x) =
        ((((directions i).obj X).map (toZeroAbove i k.unop).op).app p).app l
          (((((directions i).obj X).obj (op (zeroAbove i k.unop))).degeneracy p.unop).app l y) := by
  obtain ⟨_, v, rfl⟩ := a
  obtain ⟨y, hy⟩ := (mem_pinnedLevel_iff i X x.1).1 x.2 (SSet.stdSimplex.objEquiv v)
  refine ⟨y, ?_⟩
  have key : ∀ {a b c : MultiSimplex n} (f : a ⟶ b) (g : b ⟶ c) (z : (X.obj (op c)).obj l),
      (X.map f.op).app l ((X.map g.op).app l z) = (X.map (f ≫ g).op).app l z := fun f g z ↦ by
    rw [op_comp, X.map_comp, NatTrans.comp_app]
    rfl
  change (X.map (directionVertex i k.unop (SimplexCategory.const p.unop ⦋0⦌ 0 ≫
      SSet.stdSimplex.objEquiv v)).op).app l x.1 =
    (X.map (((directionFunctors i).map (toZeroAbove i k.unop)).app p.unop).op).app l
      ((X.map ((directionFunctor i (zeroAbove i k.unop)).map
        (SimplexCategory.const p.unop ⦋0⦌ 0)).op).app l y)
  let c := SimplexCategory.const p.unop ⦋0⦌ 0
  have e₁ : directionVertex i k.unop (c ≫ SSet.stdSimplex.objEquiv v) =
      (directionFunctor i k.unop).map c ≫
        directionVertex i k.unop (SSet.stdSimplex.objEquiv v) :=
    (congrArg (· ≫ _) ((directionFunctor i k.unop).map_comp _ _)).trans (Category.assoc _ _ _)
  refine Eq.trans ?_ (key _ _ _).symm
  refine ((congrArg (fun f ↦ (X.map (Quiver.Hom.op f)).app l x.1) e₁).trans (key _ _ _).symm).trans
    (Eq.trans ?_ (congrArg (fun f ↦ (X.map (Quiver.Hom.op f)).app l y)
      (((directionFunctors i).map (toZeroAbove i k.unop)).naturality c)))
  exact (congrArg ((X.map ((directionFunctor i k.unop).map c).op).app l) hy.symm).trans (key _ _ _)

/-- At the vertices the families come from the line over the index vanishing above the
direction. -/
theorem selfVertices_retraction (k : (MultiSimplex n)ᵒᵖ) :
    (selfVertices i X k ≫ ((directions i).obj X).map (fromZeroAbove i k.unop).op) ≫
        ((directions i).obj X).map (toZeroAbove i k.unop).op = selfVertices i X k := by
  refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun z : (vertexPart ((directionShape.{u} i).obj k.unop) : SSet.{u}).obj p ×
      ((pinnedEnds i X).obj k).obj l ↦ ?_)
  obtain ⟨y, hy⟩ := exists_selfVertices_eq i X z.1 z.2
  change ((((directions i).obj X).map (toZeroAbove i k.unop).op).app p).app l
      (((((directions i).obj X).map (fromZeroAbove i k.unop).op).app p).app l
        (((selfVertices i X k).app p).app l (z.1, z.2))) = _
  rw [hy]
  exact (congrArg (((((directions i).obj X).map (toZeroAbove i k.unop).op).app p).app l)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (map_toZeroAbove_fromZeroAbove i X k) p) l) _)).trans hy.symm

theorem selfVertices_mem (k : (MultiSimplex n)ᵒᵖ) (p : SimplexCategoryᵒᵖ)
    (z : ((discreteSpace (vertexPart ((directionShape.{u} i).obj k.unop) : SSet.{u}) ⊗
      (Functor.const SimplexCategoryᵒᵖ).obj ((pinnedEnds i X).obj k)).obj p) _⦋0⦌) :
    SSet.π₀.mk (((selfVertices i X k ≫
      ((directions i).obj X).map (fromZeroAbove i k.unop).op).app p).app (op ⦋0⦌) z) ∈
      (((directions i).obj X).obj (op (zeroAbove i k.unop))).invertibleSimplices p.unop := by
  obtain ⟨a, x⟩ : (vertexPart ((directionShape.{u} i).obj k.unop) : SSet.{u}).obj p ×
    ((pinnedEnds i X).obj k) _⦋0⦌ := z
  obtain ⟨y, hy⟩ := exists_selfVertices_eq i X a x
  change SSet.π₀.mk (((((directions i).obj X).map (fromZeroAbove i k.unop).op).app p).app (op ⦋0⦌)
    (((selfVertices i X k).app p).app (op ⦋0⦌) (a, x))) ∈ _
  rw [hy]
  refine Eq.mp ?_ (π₀_mk_degeneracy_mem (((directions i).obj X).obj (op (zeroAbove i k.unop)))
    p.unop y)
  exact congrArg (fun w ↦ SSet.π₀.mk w ∈ _) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (NatTrans.congr_app (map_toZeroAbove_fromZeroAbove i X k) p) (op ⦋0⦌)) _).symm

/-- The families at the vertices, in the invertible parts over the indices vanishing above the
direction. -/
def selfObjects (k : (MultiSimplex n)ᵒᵖ) :
    discreteSpace (vertexPart ((directionShape.{u} i).obj k.unop) : SSet.{u}) ⊗
        (Functor.const SimplexCategoryᵒᵖ).obj ((pinnedEnds i X).obj k) ⟶
      (((directions i).obj X).obj (op (zeroAbove i k.unop))).invertiblePart :=
  invertiblePartLift _ (selfVertices_mem i X k)

@[reassoc]
theorem selfObjects_ι (k : (MultiSimplex n)ᵒᵖ) :
    selfObjects i X k ≫ objectsLineι i X k = selfVertices i X k := by
  rw [selfObjects, objectsLineι, invertiblePartLift_ι_assoc, selfVertices_retraction]

theorem selfPower_pre (k : (MultiSimplex n)ᵒᵖ) :
    ((Functor.const SimplexCategoryᵒᵖ).map ((pinnedEndsι i X).app k) ≫
      curry (selfFamily i X k)) ≫
        (MonoidalClosed.pre (discreteSpaceMap
            (vertexPart ((directionShape.{u} i).obj k.unop)).ι)).app
          (((directions i).obj X).obj k) =
      curry (selfObjects i X k) ≫ (ihom _).map (objectsLineι i X k) := by
  refine uncurry_injective ?_
  rw [uncurry_pre_app, uncurry_natural_left, uncurry_natural_right, uncurry_curry, uncurry_curry,
    selfObjects_ι]
  rfl

/-- The simplices with degenerate vertices as pinned families at an index. -/
noncomputable def pinnedSelfApp (k : (MultiSimplex n)ᵒᵖ) :
    (Functor.const SimplexCategoryᵒᵖ).obj ((pinnedEnds i X).obj k) ⟶ (pinnedPower i X).obj k :=
  (isPullback_pinnedPower i X k).lift _ _ (selfPower_pre i X k)

@[reassoc]
theorem pinnedSelfApp_toPower (k : (MultiSimplex n)ᵒᵖ) :
    pinnedSelfApp i X k ≫ pinnedPowerToPower i X k =
      (Functor.const SimplexCategoryᵒᵖ).map ((pinnedEndsι i X).app k) ≫ (selfPower i X).app k :=
  (isPullback_pinnedPower i X k).lift_fst _ _ _

instance mono_pinnedPowerToPower (k : (MultiSimplex n)ᵒᵖ) : Mono (pinnedPowerToPower i X k) :=
  have := mono_objectsLineι i X k
  MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms _)
    (isPullback_pinnedPower i X k).flip (inferInstanceAs (Mono ((ihom _).map (objectsLineι i X k))))

/-- The simplices with degenerate vertices as pinned families, constant along the simplices. -/
noncomputable def pinnedSelf :
    pinnedEnds i X ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ pinnedPower i X where
  app k := pinnedSelfApp i X k
  naturality k k' u := by
    refine (cancel_mono (pinnedPowerToPower i X k')).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pinnedSelfApp_toPower i X k')).trans ?_)
    refine ((Functor.whiskerRight (pinnedEndsι i X) _ ≫ selfPower i X).naturality u).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (pinnedPower_map_toPower i X u).symm)
    exact Eq.trans (congrArg (· ≫ _) (pinnedSelfApp_toPower i X k).symm) (Category.assoc _ _ _)

variable {X} {Y : MultiSimplicialSpace.{u} n} (F : X ⟶ Y)

@[reassoc]
theorem invertiblePartMap_objectsLineι (k : (MultiSimplex n)ᵒᵖ) :
    invertiblePartMap (((directions i).map F).app (op (zeroAbove i k.unop))) ≫ objectsLineι i Y k =
      objectsLineι i X k ≫ ((directions i).map F).app k := by
  rw [objectsLineι, objectsLineι, invertiblePartMap_ι_assoc, Category.assoc,
    ((directions i).map F).naturality]

/-- The map of invertible parts over the indices vanishing above a direction given by a map. -/
def objectsLinesMap : objectsLines i X ⟶ objectsLines i Y where
  app k := invertiblePartMap (((directions i).map F).app (op (zeroAbove i k.unop)))
  naturality k k' u := by
    refine (cancel_mono (objectsLineι i Y k')).1 ?_
    refine ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (invertiblePartMap_objectsLineι i F k'))).trans ?_
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (objectsLineMap_ι i Y u).symm).trans
      (Category.assoc _ _ _).symm)
    change objectsLineMap i X u ≫ _ = _
    rw [objectsLineMap_ι_assoc, ((directions i).map F).naturality]
    exact (invertiblePartMap_objectsLineι_assoc i F k _).symm

@[reassoc]
theorem objectsLinesMap_ι :
    objectsLinesMap i F ≫ objectsLinesι i Y = objectsLinesι i X ≫ (directions i).map F :=
  NatTrans.ext (funext (invertiblePartMap_objectsLineι i F))

/-- The map of powers given by a map of the diagrams powered. -/
noncomputable abbrev powerFamilyMap (S : MultiSimplex n ⥤ SSet.{u})
    {L L' : (MultiSimplex n)ᵒᵖ ⥤ SimplicialSpace.{u}} (φ : L ⟶ L') :
    powerFamily S L ⟶ powerFamily S L' :=
  Functor.whiskerRight (NatTrans.prod' (𝟙 _) φ) _

theorem powerFamilyMap_app (S : MultiSimplex n ⥤ SSet.{u})
    {L L' : (MultiSimplex n)ᵒᵖ ⥤ SimplicialSpace.{u}} (φ : L ⟶ L') (k : (MultiSimplex n)ᵒᵖ) :
    (powerFamilyMap S φ).app k = (ihom (discreteSpace (S.obj k.unop))).map (φ.app k) := by
  change (internalHom.map (𝟙 _)).app _ ≫ _ = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- The pinned powers are functorial. -/
noncomputable def pinnedPowerMap : pinnedPower i X ⟶ pinnedPower i Y :=
  pullback.map _ _ _ _ (powerFamilyMap _ ((directions i).map F))
    (powerFamilyMap _ (objectsLinesMap i F)) (powerFamilyMap _ ((directions i).map F))
    (NatTrans.ext (funext fun k ↦ by
      rw [NatTrans.comp_app, NatTrans.comp_app, powerToVertices_app, powerToVertices_app,
        powerFamilyMap_app, powerFamilyMap_app]
      exact ((MonoidalClosed.pre _).naturality _).symm))
    (by
      simp only [objectsPowerToPower, powerFamilyMap, ← Functor.whiskerRight_comp]
      refine congrArg (fun φ ↦ Functor.whiskerRight φ _) (NatTrans.ext (funext fun k ↦ ?_))
      exact Prod.ext rfl (NatTrans.congr_app (objectsLinesMap_ι i F).symm k))

theorem pinnedPowerMap_toPower (k : (MultiSimplex n)ᵒᵖ) :
    (pinnedPowerMap i F).app k ≫ pinnedPowerToPower i Y k =
      pinnedPowerToPower i X k ≫ (ihom _).map (((directions i).map F).app k) := by
  refine (NatTrans.congr_app (pullback.lift_fst _ _ _) k).trans ?_
  exact congrArg (pinnedPowerToPower i X k ≫ ·) (powerFamilyMap_app _ _ k)

/-- The pinned families of simplices with degenerate vertices are natural. -/
theorem pinnedSelf_naturality :
    pinnedSelf i X ≫ pinnedPowerMap i F =
      Functor.whiskerRight (pinnedEndsMap i F) _ ≫ pinnedSelf i Y := by
  refine NatTrans.ext (funext fun k ↦ (cancel_mono (pinnedPowerToPower i Y k)).1 ?_)
  change (pinnedSelfApp i X k ≫ _) ≫ _ =
    ((Functor.const SimplexCategoryᵒᵖ).map _ ≫ pinnedSelfApp i Y k) ≫ _
  rw [Category.assoc, Category.assoc, pinnedPowerMap_toPower, pinnedSelfApp_toPower_assoc,
    pinnedSelfApp_toPower]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (fun φ ↦ φ ≫ (selfPower i Y).app k)
    (((congrArg ((Functor.const SimplexCategoryᵒᵖ).map)
      (NatTrans.congr_app (pinnedEndsMap_ι i F) k)).trans (Functor.map_comp _ _ _)).symm.trans
        (Functor.map_comp _ _ _)))
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  change curry _ ≫ _ = _ ≫ curry _
  refine (curry_natural_right _ _).symm.trans (Eq.trans ?_ (curry_natural_left _ _))
  refine congrArg curry (NatTrans.ext (funext fun p ↦ SSet.hom_ext fun l ↦
    ConcreteCategory.hom_ext _ _
      fun z : ((directionShape.{u} i).obj k.unop).obj p × (X.obj k).obj l ↦ ?_))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (F.naturality (directionVertex i k.unop (SSet.stdSimplex.objEquiv z.1)).op) l) z.2

end Canon.MultiSimplicialSpace
