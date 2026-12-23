import Canon.Other.Proofs.Lemmas.Category.Collage
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyBoxes
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.MoritaBottom

/-!
# The category under a choice of composite algebras

For a grid over a simplex and a finite pointed set `⟨m⟩`, the collage of the functor from boxes to
maps into the index and vertices, times the maps out of `⟨m⟩`. It is functorial in `⟨m⟩`, the
index and the simplex, over finite pointed sets.
-/

open CategoryTheory Opposite Simplicial

universe u

noncomputable section

namespace Canon

/-- A section restricted along a functor, over a functor equal to the composite. -/
def NerveSection.restrictAlong {D D' I : Type} [SmallCategory D] [SmallCategory D']
    [SmallCategory I] {G : D ⥤ I} {F : I ⥤ SSet.{u}} (s : NerveSection (nerveMap G) F)
    (v : D' ⥤ D) {G' : D' ⥤ I}
    (h : v ⋙ G = G') : NerveSection (nerveMap G') F :=
  h ▸ (s.pullback (nerveMap v) : NerveSection (nerveMap (v ⋙ G)) F)

theorem NerveSection.restrictAlong_app {D D' I : Type} [SmallCategory D] [SmallCategory D']
    [SmallCategory I] {G : D ⥤ I} {F : I ⥤ SSet.{u}} (s : NerveSection (nerveMap G) F)
    (v : D' ⥤ D) {G' : D' ⥤ I} (h : v ⋙ G = G') {d : SimplexCategoryᵒᵖ}
    (σ : (nerve D').obj d) :
    HEq ((s.restrictAlong v h).app σ) (s.app ((nerveMap v).app d σ)) := by
  subst h
  rfl

namespace Bordism

variable {n : ℕ} {m m' m'' : SegalGamma} {k k' k'' : MultiSimplex n} {a a' a'' : SimplexCategory}
  {I : IntervalGrid (fun i ↦ (k i).len) a.len} {I' : IntervalGrid (fun i ↦ (k' i).len) a'.len}
  {I'' : IntervalGrid (fun i ↦ (k'' i).len) a''.len}

variable (m k) (I) in
/-- Boxes and the bottom they lie over, with the maps out of `⟨m⟩`. -/
abbrev ChoiceShape : Type := FunctorCollage (FamilyBoxes.toOver k I) × Under m

variable (k) (I) in
/-- The collapse of the collage onto the bottom. -/
def collapse : FunctorCollage (FamilyBoxes.toOver k I) ⥤ Bottom k a :=
  FunctorCollage.desc (FamilyBoxes.toOver k I) (𝟭 _) (𝟙 _)

variable (m k) (I) in
/-- The finite pointed set over boxes and a map out of `⟨m⟩`. -/
def boxesIndex : FamilyBoxes k I × Under m ⥤ SegalGamma :=
  (FamilyBoxes.toOver k I).prod (𝟭 _) ⋙ bottomIndex m k a

variable (m k) (I) in
/-- The finite pointed set over an object of the shape. -/
def choiceIndex : ChoiceShape m k I ⥤ SegalGamma :=
  (collapse k I).prod (𝟭 _) ⋙ bottomIndex m k a

variable (m k) (I) in
/-- The boxes in the shape. -/
abbrev boxesIncl : FamilyBoxes k I × Under m ⥤ ChoiceShape m k I :=
  (FunctorCollage.inclLeft _).prod (𝟭 _)

variable (m k) (I) in
/-- The bottom in the shape. -/
abbrev bottomIncl : Bottom k a × Under m ⥤ ChoiceShape m k I :=
  (FunctorCollage.inclRight _).prod (𝟭 _)

/-- The effect on boxes of maps of finite pointed sets, indices and simplices. -/
def boxesMap (φ : m ⟶ m') (g : k' ⟶ k) (δ : a' ⟶ a)
    (h : I' = I.reindex (fun i ↦ (g i).toOrderHom) δ) :
    FamilyBoxes k' I' × Under m' ⥤ FamilyBoxes k I × Under m :=
  (FamilyBoxes.transport g δ h).prod (Under.map φ)

/-- The effect on shapes of maps of finite pointed sets, indices and simplices. -/
def shapeMap (φ : m ⟶ m') (g : k' ⟶ k) (δ : a' ⟶ a)
    (h : I' = I.reindex (fun i ↦ (g i).toOrderHom) δ) :
    ChoiceShape m' k' I' ⥤ ChoiceShape m k I :=
  (FunctorCollage.map (FamilyBoxes.toOver k I) (FamilyBoxes.transport g δ h)
    ((Over.map g).op.prod δ.toOrderHom.monotone.functor)
    (FamilyBoxes.transport_toOver g δ h)).prod (Under.map φ)

theorem shapeMap_choiceIndex (φ : m ⟶ m') (g : k' ⟶ k) (δ : a' ⟶ a)
    (h : I' = I.reindex (fun i ↦ (g i).toOrderHom) δ) :
    shapeMap φ g δ h ⋙ choiceIndex m k I = choiceIndex m' k' I' := by
  have e : FunctorCollage.map (FamilyBoxes.toOver k I) (FamilyBoxes.transport g δ h)
      ((Over.map g).op.prod δ.toOrderHom.monotone.functor)
      (FamilyBoxes.transport_toOver g δ h) ⋙ collapse k I =
      collapse k' I' ⋙ (Over.map g).op.prod δ.toOrderHom.monotone.functor := by
    refine FunctorCollage.hext rfl rfl fun c ↦ heq_of_eq ?_
    dsimp [collapse, FunctorCollage.map, FunctorCollage.desc, FunctorCollage.unit,
      FunctorCollage.inclRight, FunctorCollage.inclLeft]
    erw [eqToHom_refl, Category.id_comp]
    rfl
  show ((FunctorCollage.map (FamilyBoxes.toOver k I) (FamilyBoxes.transport g δ h)
      ((Over.map g).op.prod δ.toOrderHom.monotone.functor)
      (FamilyBoxes.transport_toOver g δ h) ⋙ collapse k I).prod (Under.map φ)) ⋙
      bottomIndex m k a = _
  rw [e]
  rfl

theorem shapeMap_id (h : I = I.reindex (fun i ↦ ((𝟙 k : k ⟶ k) i).toOrderHom) (𝟙 a)) :
    shapeMap (𝟙 m) (𝟙 k) (𝟙 a) h = 𝟭 (ChoiceShape m k I) := by
  have e : FunctorCollage.map (FamilyBoxes.toOver k I) (FamilyBoxes.transport (𝟙 k) (𝟙 a) h)
      ((Over.map (𝟙 k)).op.prod (𝟙 a : a ⟶ a).toOrderHom.monotone.functor)
      (FamilyBoxes.transport_toOver (𝟙 k) (𝟙 a) h) = 𝟭 _ := by
    have key : ∀ {f : FamilyBoxes k I ⥤ FamilyBoxes k I} {g : Bottom k a ⥤ Bottom k a}
        (hf : f = 𝟭 _) (hg : g = 𝟭 _) (hsq : f ⋙ FamilyBoxes.toOver k I =
          FamilyBoxes.toOver k I ⋙ g), FunctorCollage.map _ f g hsq = 𝟭 _ := by
      rintro f g rfl rfl hsq
      exact FunctorCollage.map_id hsq
    refine key (FamilyBoxes.transport_id h) ?_ _
    rw [Over.mapId_eq]
    rfl
  rw [shapeMap, e, Under.mapId_eq]
  rfl

theorem shapeMap_shapeMap (φ : m ⟶ m') (g : k' ⟶ k) (δ : a' ⟶ a)
    (h : I' = I.reindex (fun i ↦ (g i).toOrderHom) δ) (φ' : m' ⟶ m'') (g' : k'' ⟶ k')
    (δ' : a'' ⟶ a') (h' : I'' = I'.reindex (fun i ↦ (g' i).toOrderHom) δ')
    (h'' : I'' = I.reindex (fun i ↦ ((g' ≫ g) i).toOrderHom) (δ' ≫ δ)) :
    shapeMap φ' g' δ' h' ⋙ shapeMap φ g δ h = shapeMap (φ ≫ φ') (g' ≫ g) (δ' ≫ δ) h'' := by
  have e : Under.map φ' ⋙ Under.map φ = Under.map (φ ≫ φ') := (Under.mapComp_eq φ φ').symm
  show (FunctorCollage.map (FamilyBoxes.toOver k' I') (FamilyBoxes.transport g' δ' h')
        ((Over.map g').op.prod δ'.toOrderHom.monotone.functor)
        (FamilyBoxes.transport_toOver g' δ' h') ⋙
      FunctorCollage.map (FamilyBoxes.toOver k I) (FamilyBoxes.transport g δ h)
        ((Over.map g).op.prod δ.toOrderHom.monotone.functor)
        (FamilyBoxes.transport_toOver g δ h)).prod (Under.map φ' ⋙ Under.map φ) = _
  rw [e, FunctorCollage.map_map]
  rfl

/-- The arrow from a box to the bottom it lies over. -/
def unitEdge (c : FamilyBoxes k I) (h : Under m) :
    ComposableArrows (ChoiceShape m k I) 1 :=
  ComposableArrows.mk₁ (X₀ := (FunctorCollage.left c, h))
    (X₁ := (FunctorCollage.right ((FamilyBoxes.toOver k I).obj c), h))
    ((FunctorCollage.unit (FamilyBoxes.toOver k I)).app c, 𝟙 h)

theorem unitEdge_shapeMap (φ : m ⟶ m') (g : k' ⟶ k) (δ : a' ⟶ a)
    (h : I' = I.reindex (fun i ↦ (g i).toOrderHom) δ) (c : FamilyBoxes k' I') (u : Under m') :
    unitEdge c u ⋙ shapeMap φ g δ h =
      unitEdge ((FamilyBoxes.transport g δ h).obj c) ((Under.map φ).obj u) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Prod.ext ?_ ((Under.map φ).map_id u)
  exact (Category.id_comp _).trans
    (((Over.map g).op.prod δ.toOrderHom.monotone.functor).map_id _)

end Bordism

end Canon
