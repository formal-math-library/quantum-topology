import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ZeroAbove
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Pinned

/-!
# Classification in one direction of a multi-simplicial space

In a direction `i` a multi-simplicial space is replaced, at every multi-index, by the
classification of the simplicial set of vertices along that direction, relative to the equivalences
over the multi-index vanishing above `i`, included by degeneracy. So objects do not depend on the
later indices. The construction is natural, hence applies to diagrams over finite pointed sets.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon

/-- The map of classifications of a composite is the composite of the maps. -/
theorem pinnedDiagramMap_comp {S S' S'' : SSet.{u}} {T : S.Subcomplex} {T' : S'.Subcomplex}
    {T'' : S''.Subcomplex} (F : S ⟶ S') (G : S' ⟶ S'') (h : T ≤ T'.preimage F)
    (h' : T' ≤ T''.preimage G) (h'' : T ≤ T''.preimage (F ≫ G)) :
    pinnedDiagramMap (F ≫ G) h'' = pinnedDiagramMap F h ≫ pinnedDiagramMap G h' := by
  refine NatTrans.ext (funext fun b ↦ (cancel_mono (pinnedMaps T'' _).ι).1 ?_)
  show (pinnedMaps T _).ι ≫ (ihom _).map (F ≫ G) =
    ((pinnedMaps T _).ι ≫ (ihom _).map F) ≫ (ihom _).map G
  rw [Functor.map_comp, Category.assoc]

/-- The map of classifications of the identity is the identity. -/
theorem pinnedDiagramMap_id {S : SSet.{u}} (T : S.Subcomplex) (h : T ≤ T.preimage (𝟙 S)) :
    pinnedDiagramMap (𝟙 S) h = 𝟙 (pinnedDiagram T) := by
  refine NatTrans.ext (funext fun b ↦ (cancel_mono (pinnedMaps T _).ι).1 ?_)
  show (pinnedMaps T _).ι ≫ (ihom _).map (𝟙 S) = (pinnedMaps T _).ι
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Equal maps of simplicial sets give one map of classifications. -/
theorem pinnedDiagramMap_congr {S S' : SSet.{u}} {T : S.Subcomplex} {T' : S'.Subcomplex}
    {F G : S ⟶ S'} (e : F = G) (h : T ≤ T'.preimage F) (h' : T ≤ T'.preimage G) :
    pinnedDiagramMap F h = pinnedDiagramMap G h' := by
  subst e
  rfl

namespace MultiSimplicialSpace

variable {n : ℕ} (i : Fin n)

variable (X : MultiSimplicialSpace.{u} n)

/-- The vertices along a direction, as a diagram in the other indices. -/
def directionVertices : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u} where
  obj k := SimplicialSpace.levelVertices (X.direction i k.unop)
  map u := SimplicialSpace.levelVerticesMap
    (Functor.whiskerRight (NatTrans.op ((directionFunctors i).map u.unop)) X)
  map_id k := by
    refine NatTrans.ext (funext fun a ↦ ?_)
    change (X.map (((directionFunctors i).map (𝟙 k.unop)).app a.unop).op).app _ = _
    rw [CategoryTheory.Functor.map_id]
    exact congrArg (fun f ↦ NatTrans.app f _) (X.map_id _)
  map_comp {k l m} u v := by
    refine NatTrans.ext (funext fun a ↦ ?_)
    change (X.map (((directionFunctors i).map (v.unop ≫ u.unop)).app a.unop).op).app _ = _
    rw [Functor.map_comp]
    exact congrArg (fun f ↦ NatTrans.app f _) (X.map_comp _ _)

/-- The objects along a direction: the equivalences over the multi-index vanishing above it,
included by degeneracy. -/
def directionObjects (k : (MultiSimplex n)ᵒᵖ) : ((directionVertices i X).obj k).Subcomplex :=
  (SSet.core _).image ((directionVertices i X).map (toZeroAbove i k.unop).op)

/-- Objects along a direction are functorial in the multi-index. -/
theorem directionObjects_le_preimage {k k' : (MultiSimplex n)ᵒᵖ} (u : k ⟶ k') :
    directionObjects i X k ≤ (directionObjects i X k').preimage
        ((directionVertices i X).map u) := by
  rintro l _ ⟨x, hx, rfl⟩
  refine ⟨((directionVertices i X).map (zeroAboveMap i u.unop).op).app l x,
    SSet.core_le_preimage _ l hx, ?_⟩
  have e : (toZeroAbove i k.unop).op ≫ u =
      (zeroAboveMap i u.unop).op ≫ (toZeroAbove i k'.unop).op :=
    Quiver.Hom.unop_inj (comp_toZeroAbove i u.unop)
  have := congrArg (fun f ↦ ((directionVertices i X).map f).app l x) e
  simp only [Functor.map_comp] at this
  exact this.symm

/-- The classifications along a direction, as a diagram in the other indices. -/
noncomputable def classifyFamily : (MultiSimplex n)ᵒᵖ ⥤ SimplicialSpace.{u} where
  obj k := pinnedDiagram (directionObjects i X k)
  map u := pinnedDiagramMap ((directionVertices i X).map u) (directionObjects_le_preimage i X u)
  map_id k :=
    (pinnedDiagramMap_congr ((directionVertices i X).map_id k) _
      (fun _ _ h ↦ h)).trans (pinnedDiagramMap_id _ _)
  map_comp u v :=
    (pinnedDiagramMap_congr ((directionVertices i X).map_comp u v) _
      (fun l x hx ↦ directionObjects_le_preimage i X v l
        (directionObjects_le_preimage i X u l hx))).trans
      (pinnedDiagramMap_comp _ _ (directionObjects_le_preimage i X u)
        (directionObjects_le_preimage i X v) _)

/-- The classification of a multi-simplicial space in a direction. -/
noncomputable def classify : MultiSimplicialSpace.{u} n :=
  Functor.prod' (𝟭 _) (Pi.eval _ i).op ⋙ Functor.uncurry.obj (classifyFamily i X)

variable {X} {Y : MultiSimplicialSpace.{u} n}

/-- The map of vertices along a direction given by a map of multi-simplicial spaces. -/
def directionVerticesMap (F : X ⟶ Y) : directionVertices i X ⟶ directionVertices i Y where
  app _ := SimplicialSpace.levelVerticesMap (Functor.whiskerLeft _ F)
  naturality _ _ u := NatTrans.ext (funext fun a ↦
    congrArg (fun f ↦ NatTrans.app f (op ⦋0⦌))
      (F.naturality (((directionFunctors i).map u.unop).app a.unop).op))

/-- Maps preserve the objects along a direction. -/
theorem directionObjects_le_preimage_map (F : X ⟶ Y) (k : (MultiSimplex n)ᵒᵖ) :
    directionObjects i X k ≤
      (directionObjects i Y k).preimage ((directionVerticesMap i F).app k) := by
  rintro l _ ⟨x, hx, rfl⟩
  exact ⟨_, SSet.core_le_preimage ((directionVerticesMap i F).app _) l hx,
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((directionVerticesMap i F).naturality _) l) x).symm⟩

/-- The map of classifications along a direction given by a map of multi-simplicial spaces. -/
noncomputable def classifyFamilyMap (F : X ⟶ Y) : classifyFamily i X ⟶ classifyFamily i Y where
  app k := pinnedDiagramMap _ (directionObjects_le_preimage_map i F k)
  naturality k l u := by
    refine (pinnedDiagramMap_comp _ _ (directionObjects_le_preimage i X u)
      (directionObjects_le_preimage_map i F l) (fun m x hx ↦ ?_)).symm.trans
      ((pinnedDiagramMap_congr ((directionVerticesMap i F).naturality u) _ _).trans
        (pinnedDiagramMap_comp _ _ (directionObjects_le_preimage_map i F k)
          (directionObjects_le_preimage i Y u) (fun m x hx ↦ ?_)))
    · exact directionObjects_le_preimage_map i F l m (directionObjects_le_preimage i X u m hx)
    · exact directionObjects_le_preimage i Y u m (directionObjects_le_preimage_map i F k m hx)

/-- Classification in a direction as a functor. -/
noncomputable def classifyFunctor : MultiSimplicialSpace.{u} n ⥤ MultiSimplicialSpace.{u} n where
  obj X := classify i X
  map F := Functor.whiskerLeft _ (Functor.uncurry.map (classifyFamilyMap i F))
  map_id X := by
    have e : classifyFamilyMap i (𝟙 X) = 𝟙 (classifyFamily i X) :=
      NatTrans.ext (funext fun k ↦
        pinnedDiagramMap_id _ (directionObjects_le_preimage_map i (𝟙 X) k))
    rw [e, CategoryTheory.Functor.map_id]
    rfl
  map_comp F G := by
    have e : classifyFamilyMap i (F ≫ G) = classifyFamilyMap i F ≫ classifyFamilyMap i G :=
      NatTrans.ext (funext fun k ↦ pinnedDiagramMap_comp _ _
        (directionObjects_le_preimage_map i F k) (directionObjects_le_preimage_map i G k)
        (directionObjects_le_preimage_map i (F ≫ G) k))
    rw [e, Functor.map_comp]
    rfl

end MultiSimplicialSpace

namespace GammaSpace

/-- The classification in a direction of a diagram of multi-simplicial spaces over finite pointed
sets, level by level. -/
noncomputable def classify {n : ℕ} (i : Fin n) (A : GammaSpace.{u} n) : GammaSpace.{u} n :=
  Functor.uncurry.obj (A.levels ⋙ MultiSimplicialSpace.classifyFunctor i)

end GammaSpace

end Canon
