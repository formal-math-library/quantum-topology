import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Collage
import Mathlib.CategoryTheory.EqToHom

/-!
# Morphisms of collages and icons between them

A morphism of collages on `[n]` is a pseudofunctor which is the identity on points, right exact
linear on every category of morphisms and an equivalence on the diagonal ones. An icon between two
morphisms is a family of natural transformations compatible with the comparisons. Composition of
morphisms is associative and unital on the nose, and everything is restricted strictly along maps
of simplices.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon

universe w

variable {k : Type w} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

/-- A morphism of collages: a pseudofunctor which is the identity on points, right exact linear,
and an equivalence over each point. -/
structure CollageHom (B B' : Collage k P) where
  /-- The functor on morphisms from `i` to `j`. -/
  app : ∀ (i j : P) (h : i ≤ j), B.Cell i j h ⥤ B'.Cell i j h
  /-- It is right exact linear. -/
  rightExactLinear : ∀ i j h, IsRightExactLinear k (app i j h)
  /-- Over a point it is an equivalence. -/
  isEquivalence : ∀ i, (app i i le_rfl).IsEquivalence
  /-- The comparison for composition. -/
  μ : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h)
    (Y : B.Cell j l h'), B'.mul h h' ((app i j h).obj X) ((app j l h').obj Y) ≅
      (app i l (h.trans h')).obj (B.mul h h' X Y)
  /-- The comparison for units. -/
  ε : ∀ i, B'.unit i ≅ (app i i le_rfl).obj (B.unit i)
  /-- The comparison is natural in the first variable. -/
  μ_naturality_left : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    {X X' : B.Cell i j h} (f : X ⟶ X') (Y : B.Cell j l h'),
    B'.mulRight h h' ((app i j h).map f) ((app j l h').obj Y) ≫ (μ h h' X' Y).hom =
      (μ h h' X Y).hom ≫ (app i l (h.trans h')).map (B.mulRight h h' f Y)
  /-- The comparison is natural in the second variable. -/
  μ_naturality_right : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : B.Cell i j h) {Y Y' : B.Cell j l h'} (g : Y ⟶ Y'),
    B'.mulLeft h h' ((app i j h).obj X) ((app j l h').map g) ≫ (μ h h' X Y').hom =
      (μ h h' X Y).hom ≫ (app i l (h.trans h')).map (B.mulLeft h h' X g)
  /-- The comparison is associative. -/
  μ_assoc : ∀ {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (X : B.Cell i j h) (Y : B.Cell j l h') (Z : B.Cell l p h''),
    B'.mulRight (h.trans h') h'' (μ h h' X Y).hom ((app l p h'').obj Z) ≫
        (μ (h.trans h') h'' (B.mul h h' X Y) Z).hom ≫
          (app i p ((h.trans h').trans h'')).map (B.assoc h h' h'' X Y Z).hom =
      (B'.assoc h h' h'' ((app i j h).obj X) ((app j l h').obj Y) ((app l p h'').obj Z)).hom ≫
        B'.mulLeft h (h'.trans h'') ((app i j h).obj X) (μ h' h'' Y Z).hom ≫
          (μ h (h'.trans h'') X (B.mul h' h'' Y Z)).hom
  /-- The comparison is unital on the left. -/
  μ_lu : ∀ {i j : P} (h : i ≤ j) (X : B.Cell i j h),
    B'.mulRight le_rfl h (ε i).hom ((app i j h).obj X) ≫ (μ le_rfl h (B.unit i) X).hom ≫
        (app i j h).map (B.lu h X).hom =
      (B'.lu h ((app i j h).obj X)).hom
  /-- The comparison is unital on the right. -/
  μ_ru : ∀ {i j : P} (h : i ≤ j) (X : B.Cell i j h),
    B'.mulLeft h le_rfl ((app i j h).obj X) (ε j).hom ≫ (μ h le_rfl X (B.unit j)).hom ≫
        (app i j h).map (B.ru h X).hom =
      (B'.ru h ((app i j h).obj X)).hom

namespace CollageHom

variable {B B' B'' B''' : Collage k P}

/-- An icon between morphisms of collages. -/
@[ext]
structure Icon (F G : CollageHom B B') where
  /-- The transformation on morphisms from `i` to `j`. -/
  app : ∀ (i j : P) (h : i ≤ j), F.app i j h ⟶ G.app i j h
  /-- It commutes with the comparisons for composition. -/
  μ_comm : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h)
    (Y : B.Cell j l h'),
    (F.μ h h' X Y).hom ≫ (app i l (h.trans h')).app (B.mul h h' X Y) =
      B'.mulRight h h' ((app i j h).app X) ((F.app j l h').obj Y) ≫
        B'.mulLeft h h' ((G.app i j h).obj X) ((app j l h').app Y) ≫ (G.μ h h' X Y).hom
  /-- It commutes with the comparisons for units. -/
  ε_comm : ∀ i, (F.ε i).hom ≫ (app i i le_rfl).app (B.unit i) = (G.ε i).hom

instance : Category (CollageHom B B') where
  Hom := Icon
  id F :=
    { app := fun _ _ _ ↦ 𝟙 _
      μ_comm := fun h h' X Y ↦ by simp [Collage.mulLeft, Collage.mulRight]
      ε_comm := fun i ↦ by simp }
  comp {F G H} η θ :=
    { app := fun i j h ↦ η.app i j h ≫ θ.app i j h
      μ_comm := fun {i j l} h h' X Y ↦ by
        rw [NatTrans.comp_app, reassoc_of% (η.μ_comm h h' X Y), θ.μ_comm h h' X Y]
        simp only [Collage.mulLeft, Collage.mulRight, NatTrans.comp_app,
          Functor.map_comp, Category.assoc]
        congr 1
        exact (reassoc_of% (B'.exchange h h' ((θ.app i j h).app X) ((η.app j l h').app Y))) _
      ε_comm := fun i ↦ by rw [NatTrans.comp_app, reassoc_of% (η.ε_comm i), θ.ε_comm i] }
  id_comp η := Icon.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Category.id_comp _)
  comp_id η := Icon.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Category.comp_id _)
  assoc η θ ζ := Icon.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Category.assoc _ _ _)

/-- Morphisms with equal functors and equal comparisons are equal. -/
theorem ext_of_comparisons {F G : CollageHom B B'} (h : F.app = G.app)
    (hμ : ∀ {i j l : P} (e : i ≤ j) (e' : j ≤ l) (X : B.Cell i j e)
      (Y : B.Cell j l e'), HEq (F.μ e e' X Y) (G.μ e e' X Y))
    (hε : ∀ i, HEq (F.ε i) (G.ε i)) : F = G := by
  obtain ⟨Fa, _, _, Fμ, Fε⟩ := F
  obtain ⟨Ga, _, _, Gμ, Gε⟩ := G
  cases h
  have e : @Fμ = @Gμ := by
    funext i j l e e' X Y
    exact eq_of_heq (hμ e e' X Y)
  have e' : Fε = Gε := funext fun i ↦ eq_of_heq (hε i)
  cases e
  cases e'
  rfl

/-- The identity morphism. -/
def id (B : Collage k P) : CollageHom B B where
  app _ _ _ := 𝟭 _
  rightExactLinear _ _ _ := ⟨inferInstance, inferInstance, inferInstance⟩
  isEquivalence _ := inferInstance
  μ _ _ _ _ := Iso.refl _
  ε _ := Iso.refl _
  μ_naturality_left _ _ _ _ _ _ := by simp
  μ_naturality_right _ _ _ _ _ _ := by simp
  μ_assoc _ _ _ _ _ _ := by simp [Collage.mulLeft, Collage.mulRight]
  μ_lu _ _ := by simp [Collage.mulRight]
  μ_ru _ _ := by simp [Collage.mulLeft]

/-- The composite of two morphisms, the first applied first. -/
def comp (F : CollageHom B B') (G : CollageHom B' B'') : CollageHom B B'' where
  app i j h := F.app i j h ⋙ G.app i j h
  rightExactLinear i j h := by
    obtain ⟨_, _, _⟩ := F.rightExactLinear i j h
    obtain ⟨_, _, _⟩ := G.rightExactLinear i j h
    exact ⟨inferInstance, inferInstance, comp_preservesFiniteColimits _ _⟩
  isEquivalence i :=
    have := F.isEquivalence i
    have := G.isEquivalence i
    inferInstance
  μ {i j l} h h' X Y := G.μ h h' _ _ ≪≫ (G.app i l (h.trans h')).mapIso (F.μ h h' X Y)
  ε i := G.ε i ≪≫ (G.app i i le_rfl).mapIso (F.ε i)
  μ_naturality_left {i j l} h h' {X X'} f Y := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom]
    rw [reassoc_of% (G.μ_naturality_left h h' ((F.app i j h).map f) ((F.app j l h').obj Y)),
      Category.assoc, ← Functor.map_comp, ← Functor.map_comp, F.μ_naturality_left]
  μ_naturality_right {i j l} h h' X {Y Y'} g := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom]
    rw [reassoc_of% (G.μ_naturality_right h h' ((F.app i j h).obj X) ((F.app j l h').map g)),
      Category.assoc, ← Functor.map_comp, ← Functor.map_comp, F.μ_naturality_right]
  μ_assoc {i j l p} h h' h'' X Y Z := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Collage.mulLeft, Collage.mulRight, Functor.map_comp, NatTrans.comp_app,
      Category.assoc]
    rw [reassoc_of% (G.μ_naturality_left (h.trans h') h'' (F.μ h h' X Y).hom _)]
    erw [reassoc_of% (G.μ_naturality_right h (h'.trans h'') _ (F.μ h' h'' Y Z).hom)]
    simp only [← Functor.map_comp]
    rw [F.μ_assoc h h' h'' X Y Z]
    simp only [Functor.map_comp]
    erw [reassoc_of% (G.μ_assoc h h' h'' ((F.app i j h).obj X) ((F.app j l h').obj Y)
      ((F.app l p h'').obj Z))]
  μ_lu {i j} h X := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Collage.mulRight, Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [reassoc_of% (G.μ_naturality_left le_rfl h (F.ε i).hom _)]
    simp only [← Functor.map_comp]
    rw [F.μ_lu h X]
    exact G.μ_lu h _
  μ_ru {i j} h X := by
    simp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom,
      Collage.mulLeft, Functor.map_comp, Category.assoc]
    erw [reassoc_of% (G.μ_naturality_right h le_rfl _ (F.ε j).hom)]
    simp only [← Functor.map_comp]
    rw [F.μ_ru h X]
    exact G.μ_ru h _

/-- Composition of morphisms is associative. -/
theorem comp_assoc (F : CollageHom B B') (G : CollageHom B' B'') (H : CollageHom B'' B''') :
    (F.comp G).comp H = F.comp (G.comp H) := by
  refine ext_of_comparisons rfl (fun e e' X Y ↦ heq_of_eq (Iso.ext ?_))
    (fun i ↦ heq_of_eq (Iso.ext ?_))
  · simp [comp]
  · simp [comp]

/-- The identity morphism is a unit on the left. -/
theorem id_comp (F : CollageHom B B') : (id B).comp F = F := by
  refine ext_of_comparisons rfl (fun e e' X Y ↦ heq_of_eq (Iso.ext ?_))
    (fun i ↦ heq_of_eq (Iso.ext ?_))
  · simp [comp, id]
  · simp [comp, id]

/-- The identity morphism is a unit on the right. -/
theorem comp_id (F : CollageHom B B') : F.comp (id B') = F := by
  refine ext_of_comparisons rfl (fun e e' X Y ↦ heq_of_eq (Iso.ext ?_))
    (fun i ↦ heq_of_eq (Iso.ext ?_))
  · simp [comp, id]
  · simp [comp, id]

/-- The restriction of a morphism along a monotone map of points. -/
def restrict (F : CollageHom B B') (f : Q →o P) : CollageHom (B.restrict f) (B'.restrict f) where
  app i j h := F.app (f i) (f j) (f.monotone h)
  rightExactLinear _ _ _ := F.rightExactLinear _ _ _
  isEquivalence i := F.isEquivalence (f i)
  μ h h' X Y := F.μ (f.monotone h) (f.monotone h') X Y
  ε i := F.ε (f i)
  μ_naturality_left _ _ _ _ g Y := F.μ_naturality_left _ _ g Y
  μ_naturality_right _ _ X _ _ g := F.μ_naturality_right _ _ X g
  μ_assoc _ _ _ X Y Z := F.μ_assoc _ _ _ X Y Z
  μ_lu _ X := F.μ_lu _ X
  μ_ru _ X := F.μ_ru _ X

/-- The restriction of icons along a monotone map of points, as a functor. -/
def restrictFunctor (f : Q →o P) :
    CollageHom B B' ⥤ CollageHom (B.restrict f) (B'.restrict f) where
  obj F := F.restrict f
  map η :=
    { app := fun i j h ↦ η.app (f i) (f j) (f.monotone h)
      μ_comm := fun _ _ X Y ↦ η.μ_comm _ _ X Y
      ε_comm := fun i ↦ η.ε_comm (f i) }

end CollageHom

namespace CollageHom

variable {n m : SimplexCategory} {B B' : CollageData k n}

/-- The restriction of a morphism along a map of simplices. -/
abbrev pullback (F : CollageHom B B') (f : m ⟶ n) : CollageHom (B.pullback f) (B'.pullback f) :=
  F.restrict f.toOrderHom

/-- The restriction of icons along a map of simplices, as a functor. -/
abbrev pullbackFunctor (f : m ⟶ n) :
    CollageHom B B' ⥤ CollageHom (B.pullback f) (B'.pullback f) :=
  restrictFunctor f.toOrderHom

end CollageHom

end Canon

end
