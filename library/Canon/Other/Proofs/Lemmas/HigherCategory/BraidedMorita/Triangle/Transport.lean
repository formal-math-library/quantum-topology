import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Triangle.RightExchange

/-!
# Carrying crossed elements along linear functors

A functor `J` from a category with commuting actions of two monoidal categories to one with
commuting actions of two others, linear along monoidal functors and compatible with the
commutation, carries crossed elements to crossed elements.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v u u₁ u₂ u₃ u₄ u₅ u₆

/-- An exchange of two objects, carried along a monoidal functor. -/
def carriedExchange {W : Type u₁} [Category.{v} W] [MonoidalCategory W]
    {T : Type u₂} [Category.{v} T] [MonoidalCategory T] (Φ : W ⥤ T) [Φ.Monoidal]
    {a b : W} (σ : a ⊗ b ≅ b ⊗ a) : Φ.obj a ⊗ Φ.obj b ≅ Φ.obj b ⊗ Φ.obj a :=
  Functor.Monoidal.μIso Φ a b ≪≫ Φ.mapIso σ ≪≫ (Functor.Monoidal.μIso Φ b a).symm

/-- A crossing frame carried along a monoidal functor. -/
@[simps! fst snd mid]
def CrossingFrame.map {D : Type u} [Category.{v} D] [MonoidalCategory D]
    {W : Type u₁} [Category.{v} W] [MonoidalCategory W]
    {T : Type u₂} [Category.{v} T] [MonoidalCategory T] (F : CrossingFrame D W)
    (Φ : W ⥤ T) [Φ.Monoidal] : CrossingFrame D T where
  fst := F.fst ⋙ Φ
  snd := F.snd ⋙ Φ
  mid := F.mid ⋙ Φ
  midMul x y := Functor.Monoidal.μIso Φ _ _ ≪≫ Φ.mapIso (F.midMul x y)
  fstSnd x y := carriedExchange Φ (F.fstSnd x y)
  fstMid x y := carriedExchange Φ (F.fstMid x y)
  sndMid y x := carriedExchange Φ (F.sndMid y x)

section

variable {W₁ : Type u₁} [Category.{v} W₁] [MonoidalCategory W₁]
  {T₁ : Type u₂} [Category.{v} T₁] [MonoidalCategory T₁]
  {W₂ : Type u₃} [Category.{v} W₂] [MonoidalCategory W₂]
  {T₂ : Type u₄} [Category.{v} T₂] [MonoidalCategory T₂]
  (Ψ : W₁ ⥤ T₁) [Ψ.Monoidal] (Φ : W₂ ⥤ T₂) [Φ.Monoidal]
  {X : Type u₅} [Category.{v} X] [MonoidalLeftAction W₁ X] [MonoidalRightAction W₂ X]
  {M : Type u₆} [Category.{v} M] [MonoidalLeftAction T₁ M] [MonoidalRightAction T₂ M]

/-- The comparisons making a functor linear for two commuting actions, along monoidal functors. -/
structure BimoduleMapAlong (J : X ⥤ M)
    (χ : ∀ (x : W₁) (c : X) (w : W₂), (x ⊙ₗ c) ⊙ᵣ w ≅ x ⊙ₗ (c ⊙ᵣ w))
    (χ' : ∀ (x : T₁) (m : M) (t : T₂), (x ⊙ₗ m) ⊙ᵣ t ≅ x ⊙ₗ (m ⊙ᵣ t)) where
  /-- The comparison of the left actions. -/
  left (x : W₁) (c : X) : Ψ.obj x ⊙ₗ J.obj c ≅ J.obj (x ⊙ₗ c)
  /-- The comparison of the right actions. -/
  right (c : X) (w : W₂) : J.obj c ⊙ᵣ Φ.obj w ≅ J.obj (c ⊙ᵣ w)
  left_natural_left {x x' : W₁} (f : x ⟶ x') (c : X) :
    Ψ.map f ⊵ₗ J.obj c ≫ (left x' c).hom = (left x c).hom ≫ J.map (f ⊵ₗ c)
  left_natural_right (x : W₁) {c c' : X} (g : c ⟶ c') :
    Ψ.obj x ⊴ₗ J.map g ≫ (left x c').hom = (left x c).hom ≫ J.map (x ⊴ₗ g)
  right_natural_right (c : X) {w w' : W₂} (f : w ⟶ w') :
    J.obj c ⊴ᵣ Φ.map f ≫ (right c w').hom = (right c w).hom ≫ J.map (c ⊴ᵣ f)
  right_natural_left {c c' : X} (g : c ⟶ c') (w : W₂) :
    J.map g ⊵ᵣ Φ.obj w ≫ (right c' w).hom = (right c w).hom ≫ J.map (g ⊵ᵣ w)
  left_assoc (x x' : W₁) (c : X) :
    (left (x ⊗ x') c).hom ≫ J.map (αₗ x x' c).hom =
      δ Ψ x x' ⊵ₗ J.obj c ≫ (αₗ (Ψ.obj x) (Ψ.obj x') (J.obj c)).hom ≫
        Ψ.obj x ⊴ₗ (left x' c).hom ≫ (left x (x' ⊙ₗ c)).hom
  right_assoc (c : X) (w w' : W₂) :
    (right c (w ⊗ w')).hom ≫ J.map (αᵣ c w w').hom =
      J.obj c ⊴ᵣ δ Φ w w' ≫ (αᵣ (J.obj c) (Φ.obj w) (Φ.obj w')).hom ≫
        (right c w).hom ⊵ᵣ Φ.obj w' ≫ (right (c ⊙ᵣ w) w').hom
  left_right (x : W₁) (c : X) (w : W₂) :
    (left x c).hom ⊵ᵣ Φ.obj w ≫ (right (x ⊙ₗ c) w).hom ≫ J.map (χ x c w).hom =
      (χ' (Ψ.obj x) (J.obj c) (Φ.obj w)).hom ≫ Ψ.obj x ⊴ₗ (right c w).hom ≫
        (left x (c ⊙ᵣ w)).hom

namespace BimoduleMapAlong

variable {Ψ Φ} {J : X ⥤ M}
  {χ : ∀ (x : W₁) (c : X) (w : W₂), (x ⊙ₗ c) ⊙ᵣ w ≅ x ⊙ₗ (c ⊙ᵣ w)}
  {χ' : ∀ (x : T₁) (m : M) (t : T₂), (x ⊙ₗ m) ⊙ᵣ t ≅ x ⊙ₗ (m ⊙ᵣ t)}
  (I : BimoduleMapAlong Ψ Φ J χ χ')

/-- A morphism between right translates, carried to the right translates of the image. -/
def rightMap {c : X} {w w' : W₂} (g : c ⊙ᵣ w ⟶ c ⊙ᵣ w') :
    J.obj c ⊙ᵣ Φ.obj w ⟶ J.obj c ⊙ᵣ Φ.obj w' :=
  (I.right c w).hom ≫ J.map g ≫ (I.right c w').inv

/-- An isomorphism between right translates, carried to the right translates of the image. -/
@[simps!]
def rightIsoMap {c : X} {w w' : W₂} (g : c ⊙ᵣ w ≅ c ⊙ᵣ w') :
    J.obj c ⊙ᵣ Φ.obj w ≅ J.obj c ⊙ᵣ Φ.obj w' :=
  I.right c w ≪≫ J.mapIso g ≪≫ (I.right c w').symm

theorem rightMap_comp {c : X} {w w' w'' : W₂} (g : c ⊙ᵣ w ⟶ c ⊙ᵣ w')
    (g' : c ⊙ᵣ w' ⟶ c ⊙ᵣ w'') :
    I.rightMap g ≫ I.rightMap g' = I.rightMap (g ≫ g') := by
  simp [rightMap]

theorem rightMap_map {c : X} {w w' : W₂} (f : w ⟶ w') :
    I.rightMap (c ⊴ᵣ f) = J.obj c ⊴ᵣ Φ.map f := by
  rw [rightMap, ← reassoc_of% (I.right_natural_right c f)]
  simp

/-- Translating a carried morphism further is carrying the translated morphism. -/
theorem rightMap_whisker {c : X} {w w' : W₂} (g : c ⊙ᵣ w ⟶ c ⊙ᵣ w') (v : W₂) :
    J.obj c ⊴ᵣ δ Φ w v ≫ (αᵣ (J.obj c) (Φ.obj w) (Φ.obj v)).hom ≫
        I.rightMap g ⊵ᵣ Φ.obj v ≫ (αᵣ (J.obj c) (Φ.obj w') (Φ.obj v)).inv ≫
          J.obj c ⊴ᵣ μ Φ w' v =
      I.rightMap ((αᵣ c w v).hom ≫ g ⊵ᵣ v ≫ (αᵣ c w' v).inv) := by
  have h : ∀ w : W₂, J.obj c ⊴ᵣ δ Φ w v ≫ (αᵣ (J.obj c) (Φ.obj w) (Φ.obj v)).hom ≫
      (I.right c w).hom ⊵ᵣ Φ.obj v =
        (I.right c (w ⊗ v)).hom ≫ J.map (αᵣ c w v).hom ≫ (I.right (c ⊙ᵣ w) v).inv := by
    intro w
    rw [reassoc_of% (I.right_assoc c w v)]
    simp
  simp only [rightMap, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [reassoc_of% (h w)]
  refine congrArg (_ ≫ ·) ?_
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [Iso.inv_comp_eq, ← reassoc_of% (I.right_natural_left g v)]
  refine congrArg (_ ≫ ·) ?_
  rw [← cancel_epi ((I.right c w').hom ⊵ᵣ Φ.obj v),
    ← cancel_epi (αᵣ (J.obj c) (Φ.obj w') (Φ.obj v)).hom,
    ← cancel_epi (J.obj c ⊴ᵣ δ Φ w' v), ← reassoc_of% (I.right_assoc c w' v)]
  simp [← MonoidalRightAction.actionHomRight_comp]

/-- A morphism between left translates, carried to the left translates of the image. -/
def leftMap {c : X} {x x' : W₁} (g : x ⊙ₗ c ⟶ x' ⊙ₗ c) :
    Ψ.obj x ⊙ₗ J.obj c ⟶ Ψ.obj x' ⊙ₗ J.obj c :=
  (I.left x c).hom ≫ J.map g ≫ (I.left x' c).inv

/-- An isomorphism between left translates, carried to the left translates of the image. -/
@[simps!]
def leftIsoMap {c : X} {x x' : W₁} (g : x ⊙ₗ c ≅ x' ⊙ₗ c) :
    Ψ.obj x ⊙ₗ J.obj c ≅ Ψ.obj x' ⊙ₗ J.obj c :=
  I.left x c ≪≫ J.mapIso g ≪≫ (I.left x' c).symm

theorem leftMap_comp {c : X} {x x' x'' : W₁} (g : x ⊙ₗ c ⟶ x' ⊙ₗ c)
    (g' : x' ⊙ₗ c ⟶ x'' ⊙ₗ c) :
    I.leftMap g ≫ I.leftMap g' = I.leftMap (g ≫ g') := by
  simp [leftMap]

theorem leftMap_map {c : X} {x x' : W₁} (f : x ⟶ x') :
    I.leftMap (f ⊵ₗ c) = Ψ.map f ⊵ₗ J.obj c := by
  rw [leftMap, ← reassoc_of% (I.left_natural_left f c)]
  simp

/-- Translating a carried morphism further is carrying the translated morphism. -/
theorem leftMap_whisker {c : X} {x x' : W₁} (v : W₁) (g : x ⊙ₗ c ⟶ x' ⊙ₗ c) :
    δ Ψ v x ⊵ₗ J.obj c ≫ (αₗ (Ψ.obj v) (Ψ.obj x) (J.obj c)).hom ≫
        Ψ.obj v ⊴ₗ I.leftMap g ≫ (αₗ (Ψ.obj v) (Ψ.obj x') (J.obj c)).inv ≫
          μ Ψ v x' ⊵ₗ J.obj c =
      I.leftMap ((αₗ v x c).hom ≫ v ⊴ₗ g ≫ (αₗ v x' c).inv) := by
  have h : ∀ x : W₁, δ Ψ v x ⊵ₗ J.obj c ≫ (αₗ (Ψ.obj v) (Ψ.obj x) (J.obj c)).hom ≫
      Ψ.obj v ⊴ₗ (I.left x c).hom =
        (I.left (v ⊗ x) c).hom ≫ J.map (αₗ v x c).hom ≫ (I.left v (x ⊙ₗ c)).inv := by
    intro x
    rw [reassoc_of% (I.left_assoc v x c)]
    simp
  simp only [leftMap, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [reassoc_of% (h x)]
  refine congrArg (_ ≫ ·) ?_
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [Iso.inv_comp_eq, ← reassoc_of% (I.left_natural_right v g)]
  refine congrArg (_ ≫ ·) ?_
  rw [← cancel_epi (Ψ.obj v ⊴ₗ (I.left x' c).hom),
    ← cancel_epi (αₗ (Ψ.obj v) (Ψ.obj x') (J.obj c)).hom,
    ← cancel_epi (δ Ψ v x' ⊵ₗ J.obj c), ← reassoc_of% (I.left_assoc v x' c)]
  simp [← MonoidalLeftAction.comp_actionHomLeft]

end BimoduleMapAlong

end

namespace CrossingFrame

section

variable {D : Type u₁} [Category.{v} D] [MonoidalCategory D]
  {W : Type u₂} [Category.{v} W] [MonoidalCategory W]
  {T : Type u₃} [Category.{v} T] [MonoidalCategory T] {Φ : W ⥤ T} [Φ.Monoidal]
  {X : Type u₅} [Category.{v} X] [MonoidalLeftAction D X] [MonoidalRightAction W X]
  {M : Type u₆} [Category.{v} M] [MonoidalLeftAction D M] [MonoidalRightAction T M]
  {J : X ⥤ M} {χ : ∀ (x : D) (c : X) (w : W), (x ⊙ₗ c) ⊙ᵣ w ≅ x ⊙ₗ (c ⊙ᵣ w)}
  {χ' : ∀ (x : D) (m : M) (t : T), (x ⊙ₗ m) ⊙ᵣ t ≅ x ⊙ₗ (m ⊙ᵣ t)}
  (I : BimoduleMapAlong (𝟭 D) Φ J χ χ') {F : CrossingFrame D W} {c : X}

/-- Moving past an element, carried along a linear functor. -/
@[simps!]
def mapMove (l : F.Left χ c) (x : D) : x ⊙ₗ J.obj c ≅ J.obj c ⊙ᵣ Φ.obj (F.fst.obj x) :=
  I.left x c ≪≫ J.mapIso (l.move x) ≪≫ (I.right c (F.fst.obj x)).symm

/-- Moving past an element and translating, carried along a linear functor. -/
theorem mapMove_whisker (l : F.Left χ c) (x : D) (w : W) :
    (χ' x (J.obj c) (Φ.obj w)).inv ≫ (mapMove I l x).hom ⊵ᵣ Φ.obj w ≫
        (αᵣ (J.obj c) (Φ.obj (F.fst.obj x)) (Φ.obj w)).inv ≫
          J.obj c ⊴ᵣ μ Φ (F.fst.obj x) w =
      x ⊴ₗ (I.right c w).hom ≫ (I.left x (c ⊙ᵣ w)).hom ≫
        J.map ((χ x c w).inv ≫ (l.move x).hom ⊵ᵣ w ≫ (αᵣ c (F.fst.obj x) w).inv) ≫
          (I.right c (F.fst.obj x ⊗ w)).inv := by
  have h₁ : (I.right c (F.fst.obj x)).inv ⊵ᵣ Φ.obj w ≫
      (αᵣ (J.obj c) (Φ.obj (F.fst.obj x)) (Φ.obj w)).inv ≫ J.obj c ⊴ᵣ μ Φ (F.fst.obj x) w =
        (I.right (c ⊙ᵣ F.fst.obj x) w).hom ≫ J.map (αᵣ c (F.fst.obj x) w).inv ≫
          (I.right c (F.fst.obj x ⊗ w)).inv := by
    rw [← cancel_epi ((I.right c (F.fst.obj x)).hom ⊵ᵣ Φ.obj w),
      ← cancel_epi (αᵣ (J.obj c) (Φ.obj (F.fst.obj x)) (Φ.obj w)).hom,
      ← cancel_epi (J.obj c ⊴ᵣ δ Φ (F.fst.obj x) w),
      ← reassoc_of% (I.right_assoc c (F.fst.obj x) w)]
    simp [← MonoidalRightAction.actionHomRight_comp]
  have h₂ : (χ' x (J.obj c) (Φ.obj w)).inv ≫ (I.left x c).hom ⊵ᵣ Φ.obj w ≫
      (I.right (x ⊙ₗ c) w).hom = x ⊴ₗ (I.right c w).hom ≫ (I.left x (c ⊙ᵣ w)).hom ≫
        J.map (χ x c w).inv := by
    rw [← cancel_mono (J.map (χ x c w).hom)]
    simp only [Category.assoc, Iso.map_inv_hom_id, Category.comp_id]
    erw [I.left_right x c w, Iso.inv_hom_id_assoc]
    rfl
  change (χ' x (J.obj c) (Φ.obj w)).inv ≫ ((I.left x c).hom ≫ J.map (l.move x).hom ≫
    (I.right c (F.fst.obj x)).inv) ⊵ᵣ Φ.obj w ≫ _ = _
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [h₁, reassoc_of% (I.right_natural_left (l.move x).hom w)]
  erw [reassoc_of% h₂]
  simp

/-- A crossed element carried along a linear functor. -/
def Left.map (l : F.Left χ c) : (F.map Φ).Left χ' (J.obj c) where
  move := mapMove I l
  move_natural {x y} g := by
    change g ⊵ₗ J.obj c ≫ (I.left y c).hom ≫ J.map (l.move y).hom ≫
        (I.right c (F.fst.obj y)).inv =
      ((I.left x c).hom ≫ J.map (l.move x).hom ≫ (I.right c (F.fst.obj x)).inv) ≫
        J.obj c ⊴ᵣ Φ.map (F.fst.map g)
    erw [reassoc_of% (I.left_natural_left g c)]
    rw [← J.map_comp_assoc, l.move_natural, J.map_comp_assoc]
    simp only [Category.assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    rw [Iso.eq_inv_comp, ← reassoc_of% (I.right_natural_right c (F.fst.map g))]
    simp
  move_tensor x y := by
    let a := F.fst.obj x
    let b := F.fst.obj y
    change ((I.left (x ⊗ y) c).hom ≫ J.map (l.move (x ⊗ y)).hom ≫
        (I.right c (F.fst.obj (x ⊗ y))).inv) ≫ J.obj c ⊴ᵣ (Φ.map (δ F.fst x y) ≫ δ Φ a b) ≫
          (αᵣ (J.obj c) (Φ.obj a) (Φ.obj b)).hom =
      (αₗ x y (J.obj c)).hom ≫ x ⊴ₗ ((I.left y c).hom ≫ J.map (l.move y).hom ≫
        (I.right c b).inv) ≫ (χ' x (J.obj c) (Φ.obj b)).inv ≫
          ((I.left x c).hom ≫ J.map (l.move x).hom ≫ (I.right c a).inv) ⊵ᵣ Φ.obj b
    have h₁ : (I.right c (a ⊗ b)).inv ≫ J.obj c ⊴ᵣ δ Φ a b ≫
        (αᵣ (J.obj c) (Φ.obj a) (Φ.obj b)).hom =
          J.map (αᵣ c a b).hom ≫ (I.right (c ⊙ᵣ a) b).inv ≫ (I.right c a).inv ⊵ᵣ Φ.obj b := by
      rw [Iso.inv_comp_eq, reassoc_of% (I.right_assoc c a b)]
      simp
    have h₂ : x ⊴ₗ (I.right c b).inv ≫ (χ' x (J.obj c) (Φ.obj b)).inv ≫
        (I.left x c).hom ⊵ᵣ Φ.obj b =
          (I.left x (c ⊙ᵣ b)).hom ≫ J.map (χ x c b).inv ≫ (I.right (x ⊙ₗ c) b).inv := by
      rw [← cancel_mono (I.right (x ⊙ₗ c) b).hom, ← cancel_mono (J.map (χ x c b).hom)]
      simp only [Category.assoc, Iso.map_inv_hom_id, Category.comp_id, Iso.inv_hom_id]
      erw [I.left_right x c b, Iso.inv_hom_id_assoc,
        MonoidalLeftAction.actionHomRight_inv_hom_assoc]
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
      MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.actionHomRight_comp]
    have h₃ : (I.right (x ⊙ₗ c) b).inv ≫ J.map (l.move x).hom ⊵ᵣ Φ.obj b =
        J.map ((l.move x).hom ⊵ᵣ b) ≫ (I.right (c ⊙ᵣ a) b).inv := by
      rw [Iso.inv_comp_eq, ← reassoc_of% (I.right_natural_left (l.move x).hom b)]
      simp
    have h₄ : (I.right c (F.fst.obj (x ⊗ y))).inv ≫ J.obj c ⊴ᵣ Φ.map (δ F.fst x y) =
        J.map (c ⊴ᵣ δ F.fst x y) ≫ (I.right c (a ⊗ b)).inv := by
      rw [Iso.inv_comp_eq, ← reassoc_of% (I.right_natural_right c (δ F.fst x y))]
      simp
    have h₅ : x ⊴ₗ J.map (l.move y).hom ≫ (I.left x (c ⊙ᵣ b)).hom =
        (I.left x (y ⊙ₗ c)).hom ≫ J.map (x ⊴ₗ (l.move y).hom) :=
      I.left_natural_right x (l.move y).hom
    have h₆ : (αₗ x y (J.obj c)).hom ≫ x ⊴ₗ (I.left y c).hom ≫ (I.left x (y ⊙ₗ c)).hom =
        (I.left (x ⊗ y) c).hom ≫ J.map (αₗ x y c).hom := by
      refine ((I.left_assoc x y c).trans ?_).symm
      simp
    rw [reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, h₁, reassoc_of% h₅, reassoc_of% h₆]
    simp only [← J.map_comp_assoc]
    rw [l.move_tensor]
  agree x := I.rightIsoMap (l.agree x)
  agree_natural {x y} g := by
    change J.obj c ⊴ᵣ Φ.map (F.snd.map g) ≫ I.rightMap (l.agree y).hom =
      I.rightMap (l.agree x).hom ≫ J.obj c ⊴ᵣ Φ.map (F.mid.map g)
    rw [← I.rightMap_map, ← I.rightMap_map, I.rightMap_comp, I.rightMap_comp, l.agree_natural]
  agree_tensor x y := by
    let φ := fun z ↦ (l.agree z).hom
    change I.rightMap (φ (x ⊗ y)) = J.obj c ⊴ᵣ (Φ.map (δ F.snd x y) ≫ δ Φ _ _) ≫
      (αᵣ (J.obj c) (Φ.obj (F.snd.obj x)) (Φ.obj (F.snd.obj y))).hom ≫
        I.rightMap (φ x) ⊵ᵣ Φ.obj (F.snd.obj y) ≫
          (αᵣ (J.obj c) (Φ.obj (F.mid.obj x)) (Φ.obj (F.snd.obj y))).inv ≫
            J.obj c ⊴ᵣ (carriedExchange Φ (F.sndMid y x)).inv ≫
              (αᵣ (J.obj c) (Φ.obj (F.snd.obj y)) (Φ.obj (F.mid.obj x))).hom ≫
                I.rightMap (φ y) ⊵ᵣ Φ.obj (F.mid.obj x) ≫
                  (αᵣ (J.obj c) (Φ.obj (F.mid.obj y)) (Φ.obj (F.mid.obj x))).inv ≫
                    J.obj c ⊴ᵣ (μ Φ _ _ ≫ Φ.map (F.midMul x y).hom)
    simp only [carriedExchange, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Category.assoc,
      Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv,
      MonoidalRightAction.actionHomRight_comp]
    rw [reassoc_of% (I.rightMap_whisker (φ x) (F.snd.obj y)),
      reassoc_of% (I.rightMap_whisker (φ y) (F.mid.obj x)), ← I.rightMap_map, ← I.rightMap_map,
      ← I.rightMap_map]
    simp only [I.rightMap_comp, φ, Category.assoc]
    rw [l.agree_tensor]
  move_agree x y := by
    let a := F.fst.obj x
    have h := mapMove_whisker I l x
    have hφ : x ⊴ₗ I.rightMap (l.agree y).hom ≫ x ⊴ₗ (I.right c (F.mid.obj y)).hom ≫
        (I.left x (c ⊙ᵣ F.mid.obj y)).hom = x ⊴ₗ (I.right c (F.snd.obj y)).hom ≫
          (I.left x (c ⊙ᵣ F.snd.obj y)).hom ≫ J.map (x ⊴ₗ (l.agree y).hom) := by
      rw [← MonoidalLeftAction.actionHomRight_comp_assoc, BimoduleMapAlong.rightMap]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        MonoidalLeftAction.actionHomRight_comp]
      refine congrArg (_ ≫ ·) ?_
      exact I.left_natural_right x (l.agree y).hom
    change (x ⊴ₗ I.rightMap (l.agree y).hom ≫ (χ' x (J.obj c) (Φ.obj (F.mid.obj y))).inv ≫
        (mapMove I l x).hom ⊵ᵣ Φ.obj (F.mid.obj y) ≫
          (αᵣ (J.obj c) (Φ.obj a) (Φ.obj (F.mid.obj y))).inv) =
      ((χ' x (J.obj c) (Φ.obj (F.snd.obj y))).inv ≫
        (mapMove I l x).hom ⊵ᵣ Φ.obj (F.snd.obj y) ≫
          (αᵣ (J.obj c) (Φ.obj a) (Φ.obj (F.snd.obj y))).inv ≫
            J.obj c ⊴ᵣ (carriedExchange Φ (F.fstSnd x y)).hom ≫
              (αᵣ (J.obj c) (Φ.obj (F.snd.obj y)) (Φ.obj a)).hom ≫
                I.rightMap (l.agree y).hom ⊵ᵣ Φ.obj a ≫
                  (αᵣ (J.obj c) (Φ.obj (F.mid.obj y)) (Φ.obj a)).inv ≫
                    J.obj c ⊴ᵣ (carriedExchange Φ (F.fstMid x y)).inv)
    rw [← cancel_mono (J.obj c ⊴ᵣ μ Φ a (F.mid.obj y))]
    simp only [carriedExchange, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Functor.mapIso_hom, Functor.mapIso_inv, Functor.Monoidal.μIso_hom,
      Functor.Monoidal.μIso_inv, MonoidalRightAction.actionHomRight_comp, Category.assoc]
    rw [reassoc_of% (I.rightMap_whisker (l.agree y).hom a), h, reassoc_of% hφ,
      reassoc_of% (h (F.snd.obj y)), ← MonoidalRightAction.actionHomRight_comp]
    simp only [a, Functor.Monoidal.δ_μ, MonoidalRightAction.actionHomRight_id, Category.comp_id]
    simp only [← I.rightMap_map, BimoduleMapAlong.rightMap]
    rw [← J.map_comp_assoc, l.move_agree]
    simp

end

section

variable {D : Type u₁} [Category.{v} D] [MonoidalCategory D]
  {W : Type u₂} [Category.{v} W] [MonoidalCategory W]
  {T : Type u₃} [Category.{v} T] [MonoidalCategory T] {Φ : W ⥤ T} [Φ.Monoidal]
  {X : Type u₅} [Category.{v} X] [MonoidalLeftAction W X] [MonoidalRightAction D X]
  {M : Type u₆} [Category.{v} M] [MonoidalLeftAction T M] [MonoidalRightAction D M]
  {J : X ⥤ M} {χ : ∀ (w : W) (c : X) (y : D), (w ⊙ₗ c) ⊙ᵣ y ≅ w ⊙ₗ (c ⊙ᵣ y)}
  {χ' : ∀ (t : T) (m : M) (y : D), (t ⊙ₗ m) ⊙ᵣ y ≅ t ⊙ₗ (m ⊙ᵣ y)}
  (I : BimoduleMapAlong Φ (𝟭 D) J χ χ') {F : CrossingFrame D W} {c : X}

/-- Moving past the image of an element, carried along a linear functor. -/
@[simps!]
def mapMoveRight (r : F.Right χ c) (y : D) : Φ.obj (F.snd.obj y) ⊙ₗ J.obj c ≅ J.obj c ⊙ᵣ y :=
  I.left (F.snd.obj y) c ≪≫ J.mapIso (r.move y) ≪≫ (I.right c y).symm

/-- Translating and moving past an element, carried along a linear functor. -/
theorem mapMoveRight_whisker (r : F.Right χ c) (t : W) (y : D) :
    (χ' (Φ.obj t) (J.obj c) y).hom ≫ Φ.obj t ⊴ₗ (mapMoveRight I r y).inv ≫
        (αₗ (Φ.obj t) (Φ.obj (F.snd.obj y)) (J.obj c)).inv ≫ μ Φ t (F.snd.obj y) ⊵ₗ J.obj c =
      (I.left t c).hom ⊵ᵣ y ≫ (I.right (t ⊙ₗ c) y).hom ≫
        J.map ((χ t c y).hom ≫ t ⊴ₗ (r.move y).inv ≫ (αₗ t (F.snd.obj y) c).inv) ≫
          (I.left (t ⊗ F.snd.obj y) c).inv := by
  let b := F.snd.obj y
  have h₁ : (I.left t (b ⊙ₗ c)).inv ≫ Φ.obj t ⊴ₗ (I.left b c).inv ≫
      (αₗ (Φ.obj t) (Φ.obj b) (J.obj c)).inv ≫ μ Φ t b ⊵ₗ J.obj c =
        J.map (αₗ t b c).inv ≫ (I.left (t ⊗ b) c).inv := by
    rw [Iso.inv_comp_eq, ← cancel_epi (Φ.obj t ⊴ₗ (I.left b c).hom),
      ← cancel_epi (αₗ (Φ.obj t) (Φ.obj b) (J.obj c)).hom,
      ← cancel_epi (δ Φ t b ⊵ₗ J.obj c), ← reassoc_of% (I.left_assoc t b c)]
    simp [← MonoidalLeftAction.comp_actionHomLeft]
  have h₂ : (χ' (Φ.obj t) (J.obj c) y).hom ≫ Φ.obj t ⊴ₗ (I.right c y).hom =
      (I.left t c).hom ⊵ᵣ y ≫ (I.right (t ⊙ₗ c) y).hom ≫ J.map (χ t c y).hom ≫
        (I.left t (c ⊙ᵣ y)).inv := by
    rw [← cancel_mono (I.left t (c ⊙ᵣ y)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (I.left_right t c y).symm
  change _ ≫ Φ.obj t ⊴ₗ (((I.right c y).hom ≫ J.map (r.move y).inv) ≫ (I.left b c).inv) ≫ _ = _
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  erw [reassoc_of% h₂]
  have h₃ : (I.left t (c ⊙ᵣ y)).inv ≫ Φ.obj t ⊴ₗ J.map (r.move y).inv =
      J.map (t ⊴ₗ (r.move y).inv) ≫ (I.left t (b ⊙ₗ c)).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% (I.left_natural_right t (r.move y).inv)]
    simp [b]
  erw [reassoc_of% h₃, h₁]
  simp [b]

/-- A crossed element carried along a linear functor, seen from the right. -/
def Right.map (r : F.Right χ c) : (F.map Φ).Right χ' (J.obj c) where
  move := mapMoveRight I r
  move_natural {x y} g := by
    change Φ.map (F.snd.map g) ⊵ₗ J.obj c ≫ (I.left (F.snd.obj y) c).hom ≫
        J.map (r.move y).hom ≫ (I.right c y).inv =
      ((I.left (F.snd.obj x) c).hom ≫ J.map (r.move x).hom ≫ (I.right c x).inv) ≫
        J.obj c ⊴ᵣ g
    rw [reassoc_of% (I.left_natural_left (F.snd.map g) c), ← J.map_comp_assoc, r.move_natural,
      J.map_comp_assoc]
    simp only [Category.assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    rw [Iso.eq_inv_comp]
    erw [← reassoc_of% (I.right_natural_right c g)]
    simp
  move_tensor x y := by
    let a := F.snd.obj x
    let b := F.snd.obj y
    change ((I.left (F.snd.obj (x ⊗ y)) c).hom ≫ J.map (r.move (x ⊗ y)).hom ≫
        (I.right c (x ⊗ y)).inv) ≫ (αᵣ (J.obj c) x y).hom =
      (Φ.map (δ F.snd x y) ≫ δ Φ a b) ⊵ₗ J.obj c ≫ (αₗ (Φ.obj a) (Φ.obj b) (J.obj c)).hom ≫
        Φ.obj a ⊴ₗ ((I.left b c).hom ≫ J.map (r.move y).hom ≫ (I.right c y).inv) ≫
          (χ' (Φ.obj a) (J.obj c) y).inv ≫
            ((I.left a c).hom ≫ J.map (r.move x).hom ≫ (I.right c x).inv) ⊵ᵣ y
    have h₁ : (I.right c (x ⊗ y)).inv ≫ (αᵣ (J.obj c) x y).hom =
        J.map (αᵣ c x y).hom ≫ (I.right (c ⊙ᵣ x) y).inv ≫ (I.right c x).inv ⊵ᵣ y := by
      rw [Iso.inv_comp_eq]
      erw [reassoc_of% (I.right_assoc c x y)]
      simp
    have h₂ : Φ.obj a ⊴ₗ (I.right c y).inv ≫ (χ' (Φ.obj a) (J.obj c) y).inv ≫
        (I.left a c).hom ⊵ᵣ y =
          (I.left a (c ⊙ᵣ y)).hom ≫ J.map (χ a c y).inv ≫ (I.right (a ⊙ₗ c) y).inv := by
      rw [← cancel_mono (I.right (a ⊙ₗ c) y).hom, ← cancel_mono (J.map (χ a c y).hom)]
      simp only [Category.assoc, Iso.map_inv_hom_id, Category.comp_id, Iso.inv_hom_id]
      erw [I.left_right a c y, Iso.inv_hom_id_assoc,
        MonoidalLeftAction.actionHomRight_inv_hom_assoc]
    have h₃ : (I.right (a ⊙ₗ c) y).inv ≫ J.map (r.move x).hom ⊵ᵣ y =
        J.map ((r.move x).hom ⊵ᵣ y) ≫ (I.right (c ⊙ᵣ x) y).inv := by
      rw [Iso.inv_comp_eq]
      erw [← reassoc_of% (I.right_natural_left (r.move x).hom y)]
      simp
    have h₄ : Φ.map (δ F.snd x y) ⊵ₗ J.obj c ≫ δ Φ a b ⊵ₗ J.obj c ≫
        (αₗ (Φ.obj a) (Φ.obj b) (J.obj c)).hom ≫ Φ.obj a ⊴ₗ (I.left b c).hom ≫
          (I.left a (b ⊙ₗ c)).hom =
        (I.left (F.snd.obj (x ⊗ y)) c).hom ≫ J.map (δ F.snd x y ⊵ₗ c ≫ (αₗ a b c).hom) := by
      rw [← I.left_assoc a b c, reassoc_of% (I.left_natural_left (δ F.snd x y) c),
        J.map_comp]
    have h₅ : Φ.obj a ⊴ₗ J.map (r.move y).hom ≫ (I.left a (c ⊙ᵣ y)).hom =
        (I.left a (b ⊙ₗ c)).hom ≫ J.map (a ⊴ₗ (r.move y).hom) :=
      I.left_natural_right a (r.move y).hom
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
      MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.comp_actionHomLeft]
    rw [reassoc_of% h₂, reassoc_of% h₃, h₁, reassoc_of% h₅, reassoc_of% h₄]
    simp only [← J.map_comp_assoc]
    rw [r.move_tensor]
    simp [a, b]
  agree x := I.leftIsoMap (r.agree x)
  agree_natural {x y} g := by
    change Φ.map (F.fst.map g) ⊵ₗ J.obj c ≫ I.leftMap (r.agree y).hom =
      I.leftMap (r.agree x).hom ≫ Φ.map (F.mid.map g) ⊵ₗ J.obj c
    rw [← I.leftMap_map, ← I.leftMap_map, I.leftMap_comp, I.leftMap_comp, r.agree_natural]
  agree_tensor x y := by
    let φ := fun z ↦ (r.agree z).hom
    change I.leftMap (φ (x ⊗ y)) = (Φ.map (δ F.fst x y) ≫ δ Φ _ _) ⊵ₗ J.obj c ≫
      (αₗ (Φ.obj (F.fst.obj x)) (Φ.obj (F.fst.obj y)) (J.obj c)).hom ≫
        Φ.obj (F.fst.obj x) ⊴ₗ I.leftMap (φ y) ≫
          (αₗ (Φ.obj (F.fst.obj x)) (Φ.obj (F.mid.obj y)) (J.obj c)).inv ≫
            (carriedExchange Φ (F.fstMid x y)).hom ⊵ₗ J.obj c ≫
              (αₗ (Φ.obj (F.mid.obj y)) (Φ.obj (F.fst.obj x)) (J.obj c)).hom ≫
                Φ.obj (F.mid.obj y) ⊴ₗ I.leftMap (φ x) ≫
                  (αₗ (Φ.obj (F.mid.obj y)) (Φ.obj (F.mid.obj x)) (J.obj c)).inv ≫
                    (μ Φ _ _ ≫ Φ.map (F.midMul x y).hom) ⊵ₗ J.obj c
    simp only [carriedExchange, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv,
      MonoidalLeftAction.comp_actionHomLeft]
    rw [reassoc_of% (I.leftMap_whisker (F.fst.obj x) (φ y)),
      reassoc_of% (I.leftMap_whisker (F.mid.obj y) (φ x)), ← I.leftMap_map, ← I.leftMap_map,
      ← I.leftMap_map]
    simp only [I.leftMap_comp, φ, Category.assoc]
    rw [r.agree_tensor]
  move_agree x y := by
    let b := F.snd.obj y
    have h := fun t ↦ mapMoveRight_whisker I r t y
    have hφ : I.leftMap (r.agree x).hom ⊵ᵣ y ≫ (I.left (F.mid.obj x) c).hom ⊵ᵣ y ≫
        (I.right (F.mid.obj x ⊙ₗ c) y).hom = (I.left (F.fst.obj x) c).hom ⊵ᵣ y ≫
          (I.right (F.fst.obj x ⊙ₗ c) y).hom ≫ J.map ((r.agree x).hom ⊵ᵣ y) := by
      rw [← MonoidalRightAction.comp_actionHomLeft_assoc, BimoduleMapAlong.leftMap]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        MonoidalRightAction.comp_actionHomLeft]
      refine congrArg (_ ≫ ·) ?_
      exact I.right_natural_left (r.agree x).hom y
    change I.leftMap (r.agree x).hom ⊵ᵣ y ≫
        (χ' (Φ.obj (F.mid.obj x)) (J.obj c) y).hom ≫
          Φ.obj (F.mid.obj x) ⊴ₗ (mapMoveRight I r y).inv ≫
            (αₗ (Φ.obj (F.mid.obj x)) (Φ.obj b) (J.obj c)).inv =
      (χ' (Φ.obj (F.fst.obj x)) (J.obj c) y).hom ≫
        Φ.obj (F.fst.obj x) ⊴ₗ (mapMoveRight I r y).inv ≫
          (αₗ (Φ.obj (F.fst.obj x)) (Φ.obj b) (J.obj c)).inv ≫
            (carriedExchange Φ (F.fstSnd x y)).hom ⊵ₗ J.obj c ≫
              (αₗ (Φ.obj b) (Φ.obj (F.fst.obj x)) (J.obj c)).hom ≫
                Φ.obj b ⊴ₗ I.leftMap (r.agree x).hom ≫
                  (αₗ (Φ.obj b) (Φ.obj (F.mid.obj x)) (J.obj c)).inv ≫
                    (carriedExchange Φ (F.sndMid y x)).hom ⊵ₗ J.obj c
    rw [← cancel_mono (μ Φ (F.mid.obj x) b ⊵ₗ J.obj c)]
    simp only [carriedExchange, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv,
      MonoidalLeftAction.comp_actionHomLeft, Category.assoc, b]
    rw [reassoc_of% (I.leftMap_whisker (F.snd.obj y) (r.agree x).hom), h, reassoc_of% hφ,
      reassoc_of% (h (F.fst.obj x)), ← MonoidalLeftAction.comp_actionHomLeft]
    simp only [Functor.Monoidal.δ_μ, MonoidalLeftAction.id_actionHomLeft, Category.comp_id]
    simp only [← I.leftMap_map, BimoduleMapAlong.leftMap]
    rw [← J.map_comp_assoc, r.move_agree]
    simp

end

end CrossingFrame

end Canon
