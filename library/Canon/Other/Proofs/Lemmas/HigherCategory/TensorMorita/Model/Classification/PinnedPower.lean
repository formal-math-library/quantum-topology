import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Direction
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.InvertiblePart
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.PinnedEnds
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.PowerVertices

/-!
# Powers with pinned ends along a direction

At a multi-index the power of the line in a direction by the simplex of its entry there, with the
vertices pinned to the invertible part of the line over the index vanishing above the direction,
is a discretely fibrant simplicial space whose vertices are the classification. It receives the
simplices whose vertices are degenerate, constantly and naturally.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.MultiSimplicialSpace

open SimplicialSpace

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {n : ℕ} (i : Fin n) (X : MultiSimplicialSpace.{u} n)

/-- The inclusion of the invertible part of the line over the index vanishing above a
direction. -/
def objectsLineι (k : (MultiSimplex n)ᵒᵖ) :
    (((directions i).obj X).obj (op (zeroAbove i k.unop))).invertiblePart ⟶
      ((directions i).obj X).obj k :=
  invertiblePartι _ ≫ ((directions i).obj X).map (toZeroAbove i k.unop).op

/-- The degeneracy of lines over the index vanishing above a direction retracts. -/
theorem map_toZeroAbove_fromZeroAbove (k : (MultiSimplex n)ᵒᵖ) :
    ((directions i).obj X).map (toZeroAbove i k.unop).op ≫
      ((directions i).obj X).map (fromZeroAbove i k.unop).op = 𝟙 _ := by
  rw [← Functor.map_comp, ← op_comp, fromZeroAbove_toZeroAbove, op_id,
    CategoryTheory.Functor.map_id]

instance mono_objectsLineι (k : (MultiSimplex n)ᵒᵖ) : Mono (objectsLineι i X k) :=
  have : IsSplitMono (((directions i).obj X).map (toZeroAbove i k.unop).op) :=
    IsSplitMono.mk' ⟨_, map_toZeroAbove_fromZeroAbove i X k⟩
  mono_comp _ _

/-- The map of invertible parts of lines over indices vanishing above a direction. -/
def objectsLineMap {k k' : (MultiSimplex n)ᵒᵖ} (u : k ⟶ k') :
    (((directions i).obj X).obj (op (zeroAbove i k.unop))).invertiblePart ⟶
      (((directions i).obj X).obj (op (zeroAbove i k'.unop))).invertiblePart :=
  invertiblePartMap (((directions i).obj X).map (zeroAboveMap i u.unop).op)

@[reassoc]
theorem objectsLineMap_ι {k k' : (MultiSimplex n)ᵒᵖ} (u : k ⟶ k') :
    objectsLineMap i X u ≫ objectsLineι i X k' =
      objectsLineι i X k ≫ ((directions i).obj X).map u := by
  rw [objectsLineMap, objectsLineι, objectsLineι, invertiblePartMap_ι_assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun f ↦ _ ≫ ((directions i).obj X).map f)
    (Quiver.Hom.unop_inj (comp_toZeroAbove i u.unop).symm)

/-- The invertible parts of lines over indices vanishing above a direction, as a diagram. -/
def objectsLines : (MultiSimplex n)ᵒᵖ ⥤ SimplicialSpace.{u} where
  obj k := (((directions i).obj X).obj (op (zeroAbove i k.unop))).invertiblePart
  map u := objectsLineMap i X u
  map_id k := by
    rw [← cancel_mono (objectsLineι i X k), objectsLineMap_ι]
    simp
  map_comp {k k' k''} u v := by
    rw [← cancel_mono (objectsLineι i X k''), Category.assoc, objectsLineMap_ι, objectsLineMap_ι,
      objectsLineMap_ι_assoc, Functor.map_comp]

/-- The invertible parts of lines over indices vanishing above a direction include naturally. -/
def objectsLinesι : objectsLines i X ⟶ (directions i).obj X where
  app k := objectsLineι i X k
  naturality _ _ u := objectsLineMap_ι i X u

/-- The simplices of the entry in a direction. -/
def directionShape : MultiSimplex n ⥤ SSet.{u} :=
  Pi.eval _ i ⋙ SSet.stdSimplex

/-- The map of vertices of the simplices of the entry in a direction. -/
def directionShapeVerticesMap {k k' : MultiSimplex n} (u : k ⟶ k') :
    (vertexPart ((directionShape i).obj k) : SSet.{u}) ⟶
      (vertexPart ((directionShape i).obj k') : SSet.{u}) :=
  SSet.Subcomplex.lift ((vertexPart _).ι ≫ (directionShape i).map u) (by
    rintro l _ ⟨⟨_, p, rfl⟩, rfl⟩
    exact ⟨((directionShape i).map u).app _ p,
      (NatTrans.naturality_apply ((directionShape i).map u) _ p).symm⟩)

@[reassoc (attr := simp)]
theorem directionShapeVerticesMap_ι {k k' : MultiSimplex n} (u : k ⟶ k') :
    directionShapeVerticesMap i u ≫ (vertexPart ((directionShape i).obj k')).ι =
      (vertexPart ((directionShape i).obj k)).ι ≫ (directionShape i).map u :=
  SSet.Subcomplex.lift_ι _ _

/-- The vertices of the simplices of the entry in a direction. -/
def directionShapeVertices : MultiSimplex n ⥤ SSet.{u} where
  obj k := (vertexPart ((directionShape i).obj k) : SSet.{u})
  map u := directionShapeVerticesMap i u
  map_id k := by
    rw [← cancel_mono (vertexPart ((directionShape i).obj k)).ι]
    simp
  map_comp {k k' k''} u v := by
    rw [← cancel_mono (vertexPart ((directionShape i).obj k'')).ι]
    simp

/-- The vertices of the simplices of the entry in a direction include naturally. -/
def directionShapeVerticesι : directionShapeVertices i ⟶ directionShape i where
  app k := (vertexPart ((directionShape i).obj k)).ι
  naturality _ _ u := directionShapeVerticesMap_ι i u

variable {i X} in
/-- Powers of a diagram of simplicial spaces by a diagram of shapes. -/
noncomputable abbrev powerFamily (S : MultiSimplex n ⥤ SSet.{u})
    (L : (MultiSimplex n)ᵒᵖ ⥤ SimplicialSpace.{u}) : (MultiSimplex n)ᵒᵖ ⥤ SimplicialSpace.{u} :=
  Functor.prod' (S ⋙ (Functor.whiskeringRight _ _ _).obj (Functor.const _)).op L ⋙
    Functor.uncurry.obj internalHom

/-- Powers of the lines restricted to the vertices of the shape. -/
noncomputable def powerToVertices :
    powerFamily (directionShape i) ((directions i).obj X) ⟶
      powerFamily (directionShapeVertices i) ((directions i).obj X) :=
  Functor.whiskerRight (NatTrans.prod'
    (NatTrans.op (Functor.whiskerRight (directionShapeVerticesι i) _)) (𝟙 _)) _

/-- Powers of the invertible parts by the vertices as powers of the lines. -/
noncomputable def objectsPowerToPower :
    powerFamily (directionShapeVertices i) (objectsLines i X) ⟶
      powerFamily (directionShapeVertices i) ((directions i).obj X) :=
  Functor.whiskerRight (NatTrans.prod' (𝟙 _) (objectsLinesι i X)) _

theorem powerToVertices_app (k : (MultiSimplex n)ᵒᵖ) :
    (powerToVertices i X).app k =
      (MonoidalClosed.pre (discreteSpaceMap (vertexPart ((directionShape.{u} i).obj k.unop)).ι)).app
        (((directions i).obj X).obj k) := by
  change _ ≫ (ihom _).map (𝟙 _) = _
  exact (congrArg (_ ≫ ·) ((ihom _).map_id _)).trans (Category.comp_id _)

theorem objectsPowerToPower_app (k : (MultiSimplex n)ᵒᵖ) :
    (objectsPowerToPower i X).app k =
      (ihom (discreteSpace (vertexPart ((directionShape.{u} i).obj k.unop) : SSet.{u}))).map
        (objectsLineι i X k) := by
  change (internalHom.map (𝟙 _)).app _ ≫ _ = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- The powers of the lines by the simplices of the entry in a direction, pinned at the vertices to
the invertible parts over the indices vanishing above it. -/
noncomputable def pinnedPower : (MultiSimplex n)ᵒᵖ ⥤ SimplicialSpace.{u} :=
  pullback (powerToVertices i X) (objectsPowerToPower i X)

/-- The map of the pinned powers at an index to the powers of the lines. -/
noncomputable def pinnedPowerToPower (k : (MultiSimplex n)ᵒᵖ) :
    (pinnedPower i X).obj k ⟶
      (((directions i).obj X).obj k).power ((directionShape.{u} i).obj k.unop) :=
  (pullback.fst (powerToVertices i X) (objectsPowerToPower i X)).app k

/-- The maps to the powers of the lines are natural. -/
theorem pinnedPower_map_toPower {k k' : (MultiSimplex n)ᵒᵖ} (u : k ⟶ k') :
    (pinnedPower i X).map u ≫ pinnedPowerToPower i X k' = pinnedPowerToPower i X k ≫
      (MonoidalClosed.pre (discreteSpaceMap ((directionShape.{u} i).map u.unop))).app
          (((directions i).obj X).obj k) ≫
        (ihom _).map (((directions i).obj X).map u) :=
  (pullback.fst (powerToVertices i X) (objectsPowerToPower i X)).naturality u

/-- The pinned powers at an index form a fibre product. -/
theorem isPullback_pinnedPower (k : (MultiSimplex n)ᵒᵖ) :
    IsPullback (pinnedPowerToPower i X k)
      ((pullback.snd (powerToVertices i X) (objectsPowerToPower i X)).app k)
      ((MonoidalClosed.pre (discreteSpaceMap
          (vertexPart ((directionShape.{u} i).obj k.unop)).ι)).app
        (((directions i).obj X).obj k))
      ((ihom (discreteSpace (vertexPart ((directionShape.{u} i).obj k.unop) : SSet.{u}))).map
        (objectsLineι i X k)) := by
  have h := (IsPullback.of_hasPullback (powerToVertices i X) (objectsPowerToPower i X)).map
    ((evaluation _ _).obj k)
  have key : ∀ c d, c = (powerToVertices i X).app k → d = (objectsPowerToPower i X).app k →
      IsPullback (pinnedPowerToPower i X k)
        ((pullback.snd (powerToVertices i X) (objectsPowerToPower i X)).app k) c d := by
    rintro _ _ rfl rfl
    exact h
  exact key _ _ (powerToVertices_app i X k).symm (objectsPowerToPower_app i X k).symm

variable {i X}

/-- The pinned powers are discretely fibrant. -/
theorem isDiscretelyFibrant_pinnedPower (hX : IsInjectivelyFibrant X) (k : (MultiSimplex n)ᵒᵖ) :
    ((pinnedPower i X).obj k).IsDiscretelyFibrant :=
  isDiscretelyFibrant_of_isPullback_power (isPullback_pinnedPower i X k)
    (isInjectivelyFibrant_direction hX i k.unop)
    (isDiscretelyFibrant_direction hX i (zeroAbove i k.unop)).invertiblePart

/-- The vertices of the invertible parts over indices vanishing above a direction are the objects
along it. -/
theorem range_objectsLineι (hX : IsSegalAlong i X) (k : (MultiSimplex n)ᵒᵖ) :
    SSet.Subcomplex.range (levelVerticesMap (objectsLineι i X k)) = directionObjects i X k := by
  have hF := hX.isDiscretelyFibrant (zeroAbove i k.unop)
  have hS := hX.isSegalSpace (zeroAbove i k.unop)
  have key : ∀ (a : SimplexCategoryᵒᵖ)
      (x : (X.direction i (zeroAbove i k.unop)).levelVertices.obj a),
      x ∈ (componentsSubcomplex ((X.direction i (zeroAbove i k.unop)).obj a)
        ((X.direction i (zeroAbove i k.unop)).invertibleSimplices a.unop)).obj (op ⦋0⦌) ↔
      x ∈ (X.direction i (zeroAbove i k.unop)).levelVertices.core.obj a := fun a x ↦ by
    rw [mem_core_levelVertices_iff hF hS]
    constructor
    · intro h
      simpa using π₀_mk_mem_of_componentsSubcomplex _ ⟨x, h⟩
    · intro h j
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ _ j) (𝟙 _), op_id,
        CategoryTheory.Functor.map_id]
      exact h
  refine le_antisymm ?_ ?_
  · rintro a _ ⟨x, rfl⟩
    exact ⟨x.1, (key a x.1).1 x.2, rfl⟩
  · rintro a _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, (key a x).2 hx⟩, rfl⟩

/-- The vertices of the pinned powers are the classification at each index. -/
theorem exists_classifyIso (hX : IsSegalAlong i X) (k : (MultiSimplex n)ᵒᵖ) :
    ∃ e : (classify i X).obj k ≅ ((pinnedPower i X).obj k).levelVertices,
      e.inv ≫ (pinnedMaps (directionObjects i X k) ((directionShape.{u} i).obj k.unop)).ι =
        levelVerticesMap (pinnedPowerToPower i X k) ≫
          powerVertices _ (((directions i).obj X).obj k) := by
  have := mono_objectsLineι i X k
  obtain ⟨e, he⟩ := exists_iso_pinnedMaps (ι := objectsLineι i X k)
    (isPullback_pinnedPower i X k)
    (directionObjects i X k) (range_objectsLineι hX k)
  exact ⟨e.symm, he⟩

/-- The classification as the vertices of the pinned powers. -/
theorem exists_classifyNatIso (hX : IsSegalAlong i X) :
    ∃ e : classify i X ≅ pinnedPower i X ⋙ verticesFunctor, ∀ k,
      e.inv.app k ≫ (pinnedMaps (directionObjects i X k) ((directionShape.{u} i).obj k.unop)).ι =
        levelVerticesMap (pinnedPowerToPower i X k) ≫
          powerVertices _ (((directions i).obj X).obj k) := by
  choose e he using exists_classifyIso hX
  refine ⟨(NatIso.ofComponents (fun k ↦ (e k).symm) ?_).symm, ?_⟩
  swap
  · exact he
  intro k k' u
  refine (cancel_mono (pinnedMaps (directionObjects i X k')
    ((directionShape.{u} i).obj k'.unop)).ι).1 ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (he k'))).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  change levelVerticesMap ((pinnedPower i X).map u) ≫ levelVerticesMap
    (pinnedPowerToPower i X k') ≫
      powerVertices ((directionShape.{u} i).obj k'.unop) (((directions i).obj X).obj k') = _
  have vc : ∀ {A B C : SimplicialSpace.{u}} (F : A ⟶ B) (G : B ⟶ C),
      levelVerticesMap (F ≫ G) = levelVerticesMap F ≫ levelVerticesMap G :=
    fun F G ↦ Functor.whiskerRight_comp F G _
  rw [← Category.assoc, ← vc, pinnedPower_map_toPower, vc, vc, Category.assoc, Category.assoc,
    powerVertices_map,
    powerVertices_pre_assoc, ← Category.assoc, ← he k]
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg ((e k).inv ≫ ·) ?_
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((MonoidalClosed.pre ((directionShape.{u} i).map u.unop)).naturality
      ((directionVertices i X).map u)) l) z.1

/-- The classification has the vertices of the pinned powers as Kan complexes. -/
theorem kanComplex_levelVertices_pinnedPower (hX : IsSegalAlong i X) (k : (MultiSimplex n)ᵒᵖ) :
    SSet.KanComplex ((pinnedPower i X).obj k).levelVertices :=
  have := kanComplex_classify hX k
  kanComplex_of_iso (exists_classifyIso hX k).choose

end Canon.MultiSimplicialSpace
