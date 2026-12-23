import Canon.Other.Proofs.HigherCategory.TensorMorita.RelativeTensor
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Code
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Collages of coded tensor and bimodule categories

A collage on `[n]` is an upper triangular linear bicategory on the points of a preorder such as
`[n]`: a coded finite category for every `i ≤ j`, compositions which are right exact linear in each
variable, units, associators and unitors. Its diagonal categories are monoidal and act on the
others, and a collage is a diagram of the Morita 3-category when they are rigid and every
composition exhibits a relative tensor product. Collages are restricted along monotone maps by
precomposition, strictly.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

/-- An upper triangular bicategory on the points of a preorder with coded finite categories of
morphisms. -/
structure Collage (k : Type w) [Field k] (P : Type) [Preorder P] where
  /-- The category from `i` to `j`. -/
  hom : ∀ i j : P, i ≤ j → FiniteCode k
  /-- Composition. -/
  comp : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
    (hom i j h).Obj ⥤ (hom j l h').Obj ⥤ (hom i l (h.trans h')).Obj
  /-- Composition is right exact linear in its second variable. -/
  rightExactLinear_left : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : (hom i j h).Obj), IsRightExactLinear k ((comp h h').obj X)
  /-- Composition is right exact linear in its first variable. -/
  rightExactLinear_right : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (Y : (hom j l h').Obj), IsRightExactLinear k ((comp h h').flip.obj Y)
  /-- The unit at a point. -/
  unit : ∀ i : P, (hom i i le_rfl).Obj
  /-- The associator. -/
  assoc : ∀ {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (X : (hom i j h).Obj) (Y : (hom j l h').Obj) (Z : (hom l p h'').Obj),
    ((comp (h.trans h') h'').obj (((comp h h').obj X).obj Y)).obj Z ≅
      ((comp h (h'.trans h'')).obj X).obj (((comp h' h'').obj Y).obj Z)
  /-- The associator is natural in the first variable. -/
  assoc_naturality_left : ∀ {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    {X X' : (hom i j h).Obj} (f : X ⟶ X') (Y : (hom j l h').Obj) (Z : (hom l p h'').Obj),
    ((comp (h.trans h') h'').map (((comp h h').map f).app Y)).app Z ≫
        (assoc h h' h'' X' Y Z).hom =
      (assoc h h' h'' X Y Z).hom ≫
        ((comp h (h'.trans h'')).map f).app (((comp h' h'').obj Y).obj Z)
  /-- The associator is natural in the second variable. -/
  assoc_naturality_middle : ∀ {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (X : (hom i j h).Obj) {Y Y' : (hom j l h').Obj} (g : Y ⟶ Y') (Z : (hom l p h'').Obj),
    ((comp (h.trans h') h'').map (((comp h h').obj X).map g)).app Z ≫
        (assoc h h' h'' X Y' Z).hom =
      (assoc h h' h'' X Y Z).hom ≫
        ((comp h (h'.trans h'')).obj X).map (((comp h' h'').map g).app Z)
  /-- The associator is natural in the third variable. -/
  assoc_naturality_right : ∀ {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (X : (hom i j h).Obj) (Y : (hom j l h').Obj) {Z Z' : (hom l p h'').Obj} (e : Z ⟶ Z'),
    ((comp (h.trans h') h'').obj (((comp h h').obj X).obj Y)).map e ≫
        (assoc h h' h'' X Y Z').hom =
      (assoc h h' h'' X Y Z).hom ≫
        ((comp h (h'.trans h'')).obj X).map (((comp h' h'').obj Y).map e)
  /-- The left unitor. -/
  leftUnitor : ∀ {i j : P} (h : i ≤ j), (comp le_rfl h).obj (unit i) ≅ 𝟭 _
  /-- The right unitor. -/
  rightUnitor : ∀ {i j : P} (h : i ≤ j), (comp h le_rfl).flip.obj (unit j) ≅ 𝟭 _
  /-- The pentagon. -/
  pentagon : ∀ {i j l p q : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p) (e : p ≤ q)
    (X : (hom i j h).Obj) (Y : (hom j l h').Obj) (Z : (hom l p h'').Obj) (W : (hom p q e).Obj),
    ((comp ((h.trans h').trans h'') e).map (assoc h h' h'' X Y Z).hom).app W ≫
        (assoc h (h'.trans h'') e X (((comp h' h'').obj Y).obj Z) W).hom ≫
          ((comp h ((h'.trans h'').trans e)).obj X).map (assoc h' h'' e Y Z W).hom =
      (assoc (h.trans h') h'' e (((comp h h').obj X).obj Y) Z W).hom ≫
        (assoc h h' (h''.trans e) X Y (((comp h'' e).obj Z).obj W)).hom
  /-- The triangle. -/
  triangle : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : (hom i j h).Obj) (Y : (hom j l h').Obj),
    (assoc h le_rfl h' X (unit j) Y).hom ≫
        ((comp h h').obj X).map ((leftUnitor h').hom.app Y) =
      ((comp h h').map ((rightUnitor h).hom.app X)).app Y

/-- A collage on the points of `[n]`. -/
abbrev CollageData (k : Type w) [Field k] (n : SimplexCategory) := Collage k (Fin (n.len + 1))

namespace Collage

variable {k : Type w} [Field k] {P Q : Type} [Preorder P] [Preorder Q] (B : Collage k P)

/-- The category from `i` to `j`, small. -/
abbrev Cell (i j : P) (h : i ≤ j) : Type w := (B.hom i j h).Obj

/-- Composition of objects. -/
abbrev mul {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h)
    (Y : B.Cell j l h') : B.Cell i l (h.trans h') :=
  ((B.comp h h').obj X).obj Y

/-- Composition with a fixed first factor on morphisms. -/
abbrev mulLeft {i j l : P} (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h)
    {Y Y' : B.Cell j l h'} (g : Y ⟶ Y') : B.mul h h' X Y ⟶ B.mul h h' X Y' :=
  ((B.comp h h').obj X).map g

/-- Composition with a fixed second factor on morphisms. -/
abbrev mulRight {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X X' : B.Cell i j h}
    (f : X ⟶ X') (Y : B.Cell j l h') : B.mul h h' X Y ⟶ B.mul h h' X' Y :=
  ((B.comp h h').map f).app Y

/-- The left unitor on an object. -/
abbrev lu {i j : P} (h : i ≤ j) (X : B.Cell i j h) :
    B.mul le_rfl h (B.unit i) X ≅ X :=
  (B.leftUnitor h).app X

/-- The right unitor on an object. -/
abbrev ru {i j : P} (h : i ≤ j) (X : B.Cell i j h) :
    B.mul h le_rfl X (B.unit j) ≅ X :=
  (B.rightUnitor h).app X

theorem exchange {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X X' : B.Cell i j h}
    (f : X ⟶ X') {Y Y' : B.Cell j l h'} (g : Y ⟶ Y') :
    B.mulLeft h h' X g ≫ B.mulRight h h' f Y' = B.mulRight h h' f Y ≫ B.mulLeft h h' X' g :=
  ((B.comp h h').map f).naturality g

theorem lu_naturality {i j : P} (h : i ≤ j) {X X' : B.Cell i j h} (f : X ⟶ X') :
    B.mulLeft le_rfl h (B.unit i) f ≫ (B.lu h X').hom = (B.lu h X).hom ≫ f :=
  (B.leftUnitor h).hom.naturality f

theorem ru_naturality {i j : P} (h : i ≤ j) {X X' : B.Cell i j h} (f : X ⟶ X') :
    B.mulRight h le_rfl f (B.unit j) ≫ (B.ru h X').hom = (B.ru h X).hom ≫ f :=
  (B.rightUnitor h).hom.naturality f

/-- The left unitor of a composite is that of its first factor. -/
theorem assoc_lu {i j l : P} (h : i ≤ j) (h' : j ≤ l) (Y : B.Cell i j h)
    (Z : B.Cell j l h') :
    (B.assoc le_rfl h h' (B.unit i) Y Z).hom ≫ (B.lu (h.trans h') (B.mul h h' Y Z)).hom =
      B.mulRight h h' (B.lu h Y).hom Z := by
  have inj : ∀ {X X' : B.Cell i l (h.trans h')} {a b : X ⟶ X'},
      B.mulLeft le_rfl (h.trans h') (B.unit i) a = B.mulLeft le_rfl (h.trans h') (B.unit i) b →
        a = b := fun {X X' a b} e ↦ by
    rw [← cancel_epi (B.lu (h.trans h') X).hom, ← B.lu_naturality, ← B.lu_naturality, e]
  apply inj
  rw [← cancel_epi ((B.assoc le_rfl (le_rfl.trans h) h' (B.unit i)
      (B.mul le_rfl h (B.unit i) Y) Z).hom),
    ← cancel_epi (B.mulRight (le_rfl.trans h) h' (B.assoc le_rfl le_rfl h (B.unit i)
        (B.unit i) Y).hom Z)]
  calc B.mulRight _ h' (B.assoc le_rfl le_rfl h (B.unit i) (B.unit i) Y).hom Z ≫
        (B.assoc le_rfl (le_rfl.trans h) h' (B.unit i) (B.mul le_rfl h (B.unit i) Y) Z).hom ≫
          B.mulLeft le_rfl (h.trans h') (B.unit i)
            ((B.assoc le_rfl h h' (B.unit i) Y Z).hom ≫ (B.lu (h.trans h') (B.mul h h' Y Z)).hom)
      = ((B.assoc (le_rfl.trans le_rfl) h h' (B.mul le_rfl le_rfl (B.unit i) (B.unit i)) Y Z).hom ≫
          (B.assoc le_rfl le_rfl (h.trans h') (B.unit i) (B.unit i) (B.mul h h' Y Z)).hom) ≫
          B.mulLeft le_rfl (h.trans h') (B.unit i) (B.lu (h.trans h') (B.mul h h' Y Z)).hom := by
        rw [← B.pentagon le_rfl le_rfl h h']
        simp [mulLeft, mulRight, mul]
    _ = (B.assoc (le_rfl.trans le_rfl) h h' _ Y Z).hom ≫
          B.mulRight le_rfl (h.trans h') (B.ru le_rfl (B.unit i)).hom (B.mul h h' Y Z) := by
        rw [Category.assoc]
        exact congrArg (_ ≫ ·) (B.triangle le_rfl (h.trans h') (B.unit i) (B.mul h h' Y Z))
    _ = B.mulRight (le_rfl.trans h) h' (B.mulRight le_rfl h (B.ru le_rfl (B.unit i)).hom Y) Z ≫
          (B.assoc le_rfl h h' (B.unit i) Y Z).hom :=
        (B.assoc_naturality_left le_rfl h h' _ Y Z).symm
    _ = _ := by
        have t := B.triangle le_rfl h (B.unit i) Y
        change _ = B.mulRight le_rfl h (B.ru le_rfl (B.unit i)).hom Y at t
        rw [← t]
        have e := B.assoc_naturality_middle le_rfl h h' (B.unit i) (B.lu h Y).hom Z
        simp only [mulRight, Functor.map_comp, NatTrans.comp_app, Category.assoc]
        exact congrArg (_ ≫ ·) e

/-- The right unitor of a composite is that of its second factor. -/
theorem assoc_ru {i j l : P} (h : i ≤ j) (h' : j ≤ l) (Y : B.Cell i j h)
    (Z : B.Cell j l h') :
    (B.assoc h h' le_rfl Y Z (B.unit l)).hom ≫ B.mulLeft h h' Y (B.ru h' Z).hom =
      (B.ru (h.trans h') (B.mul h h' Y Z)).hom := by
  have inj : ∀ {X X' : B.Cell i l (h.trans h')} {a b : X ⟶ X'},
      B.mulRight (h.trans h') le_rfl a (B.unit l) = B.mulRight (h.trans h') le_rfl b (B.unit l) →
        a = b := fun {X X' a b} e ↦ by
    rw [← cancel_epi (B.ru (h.trans h') X).hom, ← B.ru_naturality, ← B.ru_naturality, e]
  apply inj
  rw [← cancel_mono (B.assoc h h' le_rfl Y Z (B.unit l)).hom]
  have t₁ := B.triangle (h.trans h') le_rfl (B.mul h h' Y Z) (B.unit l)
  have t₂ := B.triangle h' le_rfl Z (B.unit l)
  have nr := B.assoc_naturality_right h h' le_rfl Y Z (B.lu le_rfl (B.unit l)).hom
  have nm := B.assoc_naturality_middle h h' le_rfl Y (B.ru h' Z).hom (B.unit l)
  have pe := B.pentagon h h' le_rfl le_rfl Y Z (B.unit l) (B.unit l)
  change _ = B.mulRight (h.trans h') le_rfl (B.ru (h.trans h') (B.mul h h' Y Z)).hom
      (B.unit l) at t₁
  change _ = B.mulRight h' le_rfl (B.ru h' Z).hom (B.unit l) at t₂
  calc B.mulRight (h.trans h') le_rfl
        ((B.assoc h h' le_rfl Y Z (B.unit l)).hom ≫ B.mulLeft h h' Y (B.ru h' Z).hom) (B.unit l) ≫
          (B.assoc h h' le_rfl Y Z (B.unit l)).hom
      = B.mulRight ((h.trans h').trans le_rfl) le_rfl (B.assoc h h' le_rfl Y Z (B.unit l)).hom
            (B.unit l) ≫
          (B.assoc h (h'.trans le_rfl) le_rfl Y (B.mul h' le_rfl Z (B.unit l)) (B.unit l)).hom ≫
            B.mulLeft h ((h'.trans le_rfl).trans le_rfl) Y
              (B.mulRight h' le_rfl (B.ru h' Z).hom (B.unit l)) := by
        simp only [mulRight, Functor.map_comp, NatTrans.comp_app, Category.assoc]
        exact congrArg (_ ≫ ·) nm
    _ = ((B.assoc (h.trans h') le_rfl le_rfl (B.mul h h' Y Z) (B.unit l) (B.unit l)).hom ≫
          (B.assoc h h' (le_rfl.trans le_rfl) Y Z _).hom) ≫
            B.mulLeft h h' Y (B.mulLeft h' le_rfl Z (B.lu le_rfl (B.unit l)).hom) := by
        rw [← t₂]
        simp only [mulLeft, mulRight, Functor.map_comp, ← Category.assoc]
        exact congrArg (· ≫ _) ((Category.assoc _ _ _).trans pe)
    _ = _ := by
        rw [Category.assoc, ← t₁, Category.assoc]
        exact congrArg (_ ≫ ·) nr.symm

/-- The diagonal category at a point as a monoidal category. -/
@[implicit_reducible]
def monoidal (i : P) : MonoidalCategory (B.Cell i i le_rfl) :=
  letI : MonoidalCategoryStruct (B.Cell i i le_rfl) :=
    { tensorObj := B.mul le_rfl le_rfl
      whiskerLeft := fun X _ _ g ↦ B.mulLeft le_rfl le_rfl X g
      whiskerRight := fun f Y ↦ B.mulRight le_rfl le_rfl f Y
      tensorUnit := B.unit i
      associator := B.assoc le_rfl le_rfl le_rfl
      leftUnitor := B.lu le_rfl
      rightUnitor := B.ru le_rfl }
  { tensorHom_def := fun _ _ ↦ rfl
    id_tensorHom_id := fun X Y ↦ by
      change B.mulRight _ _ (𝟙 X) Y ≫ B.mulLeft _ _ X (𝟙 Y) = _
      simp [mulLeft, mulRight]
      rfl
    tensorHom_comp_tensorHom := fun {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ ↦ by
      change (B.mulRight _ _ f₁ X₂ ≫ B.mulLeft _ _ Y₁ f₂) ≫
        B.mulRight _ _ g₁ Y₂ ≫ B.mulLeft _ _ Z₁ g₂ =
          B.mulRight _ _ (f₁ ≫ g₁) X₂ ≫ B.mulLeft _ _ Z₁ (f₂ ≫ g₂)
      simp only [Category.assoc]
      rw [← Category.assoc (B.mulLeft _ _ Y₁ f₂), B.exchange]
      simp [mulLeft, mulRight]
    whiskerLeft_id := fun X Y ↦ ((B.comp _ _).obj X).map_id Y
    id_whiskerRight := fun X Y ↦ by
      change B.mulRight _ _ (𝟙 X) Y = _
      simp [mulRight]
      rfl
    associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ ↦ by
      change (B.mulRight _ _ (B.mulRight _ _ f₁ X₂ ≫ B.mulLeft _ _ Y₁ f₂) X₃ ≫
        B.mulLeft _ _ (B.mul _ _ Y₁ Y₂) f₃) ≫ _ = _ ≫ B.mulRight _ _ f₁ _ ≫
          B.mulLeft _ _ Y₁ (B.mulRight _ _ f₂ X₃ ≫ B.mulLeft _ _ Y₂ f₃)
      simp only [mulRight, mulLeft, Functor.map_comp, NatTrans.comp_app, Category.assoc]
      erw [B.assoc_naturality_right le_rfl le_rfl le_rfl,
        reassoc_of% (B.assoc_naturality_middle le_rfl le_rfl le_rfl Y₁ f₂ X₃),
        reassoc_of% (B.assoc_naturality_left le_rfl le_rfl le_rfl f₁ X₂ X₃)]
      rfl
    leftUnitor_naturality := fun f ↦ B.lu_naturality le_rfl f
    rightUnitor_naturality := fun f ↦ B.ru_naturality le_rfl f
    pentagon := fun W X Y Z ↦ B.pentagon le_rfl le_rfl le_rfl le_rfl W X Y Z
    triangle := fun X Y ↦ B.triangle le_rfl le_rfl X Y }

section Views

attribute [local instance] monoidal

/-- A diagonal category acts on the left. -/
@[implicit_reducible]
def leftAction (i j : P) (h : i ≤ j) :
    MonoidalLeftAction (B.Cell i i le_rfl) (B.Cell i j h) :=
  letI : MonoidalLeftActionStruct (B.Cell i i le_rfl) (B.Cell i j h) :=
    { actionObj := B.mul le_rfl h
      actionHomLeft := fun f X ↦ B.mulRight le_rfl h f X
      actionHomRight := fun c _ _ g ↦ B.mulLeft le_rfl h c g
      actionAssocIso := fun c c' X ↦ B.assoc le_rfl le_rfl h c c' X
      actionUnitIso := B.lu h }
  { actionHomRight_id := fun c X ↦ ((B.comp le_rfl h).obj c).map_id X
    id_actionHomLeft := fun c X ↦
      (NatTrans.congr_app ((B.comp le_rfl h).map_id c) X).trans rfl
    actionHom_def := fun _ _ ↦ rfl
    actionHom_comp := fun {c c' c'' X X' X''} f₁ f₂ g₁ g₂ ↦ by
      change B.mulRight _ _ (f₁ ≫ f₂) X ≫ B.mulLeft _ _ c'' (g₁ ≫ g₂) =
        (B.mulRight _ _ f₁ X ≫ B.mulLeft _ _ c' g₁) ≫ B.mulRight _ _ f₂ X' ≫ B.mulLeft _ _ c'' g₂
      simp only [Category.assoc]
      rw [← Category.assoc (B.mulLeft _ _ c' g₁), B.exchange]
      simp [mulLeft, mulRight]
    actionAssocIso_hom_naturality := fun {c₁ c₂ c₃ c₄ X₁ X₂} f g e ↦ by
      change (B.mulRight _ _ (B.mulRight _ _ f c₃ ≫ B.mulLeft _ _ c₂ g) X₁ ≫
        B.mulLeft _ _ (B.mul _ _ c₂ c₄) e) ≫ (B.assoc _ _ h c₂ c₄ X₂).hom =
          (B.assoc _ _ h c₁ c₃ X₁).hom ≫ B.mulRight _ _ f (B.mul _ _ c₃ X₁) ≫
            B.mulLeft _ _ c₂ (B.mulRight _ _ g X₁ ≫ B.mulLeft _ _ c₄ e)
      simp only [mulRight, mulLeft, Functor.map_comp, NatTrans.comp_app, Category.assoc]
      erw [B.assoc_naturality_right le_rfl le_rfl h,
        reassoc_of% (B.assoc_naturality_middle le_rfl le_rfl h c₂ g X₁),
        reassoc_of% (B.assoc_naturality_left le_rfl le_rfl h f c₃ X₁)]
    actionUnitIso_hom_naturality := fun f ↦ (B.lu_naturality h f).symm
    whiskerLeft_actionHomLeft := fun c _ _ f X ↦ by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact B.assoc_naturality_middle le_rfl le_rfl h c f X
    whiskerRight_actionHomLeft := fun c'' f X ↦ by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact B.assoc_naturality_left le_rfl le_rfl h f c'' X
    associator_actionHom := fun c₁ c₂ c₃ X ↦ B.pentagon le_rfl le_rfl le_rfl h c₁ c₂ c₃ X
    leftUnitor_actionHom := fun c X ↦ (B.assoc_lu le_rfl h c X).symm
    rightUnitor_actionHom := fun c X ↦ (B.triangle le_rfl h c X).symm }

/-- A diagonal category acts on the right. -/
@[implicit_reducible]
def rightAction (i j : P) (h : i ≤ j) :
    MonoidalRightAction (B.Cell j j le_rfl) (B.Cell i j h) :=
  letI : MonoidalRightActionStruct (B.Cell j j le_rfl) (B.Cell i j h) :=
    { actionObj := fun X c ↦ B.mul h le_rfl X c
      actionHomRight := fun X _ _ g ↦ B.mulLeft h le_rfl X g
      actionHomLeft := fun f c ↦ B.mulRight h le_rfl f c
      actionAssocIso := fun X c c' ↦ (B.assoc h le_rfl le_rfl X c c').symm
      actionUnitIso := B.ru h }
  { actionHomRight_id := fun c X ↦ ((B.comp h le_rfl).obj X).map_id c
    id_actionHomLeft := fun c X ↦
      (NatTrans.congr_app ((B.comp h le_rfl).map_id X) c).trans rfl
    actionHom_def := fun _ _ ↦ rfl
    actionHom_comp := fun {c c' c'' X X' X''} f₁ f₂ g₁ g₂ ↦ by
      change B.mulRight _ _ (f₁ ≫ f₂) c ≫ B.mulLeft _ _ X'' (g₁ ≫ g₂) =
        (B.mulRight _ _ f₁ c ≫ B.mulLeft _ _ X' g₁) ≫ B.mulRight _ _ f₂ c' ≫ B.mulLeft _ _ X'' g₂
      simp only [Category.assoc]
      rw [← Category.assoc (B.mulLeft _ _ X' g₁), B.exchange]
      simp [mulLeft, mulRight]
    actionAssocIso_hom_naturality := fun {X₁ X₂ c₁ c₂ c₃ c₄} f g e ↦ by
      change (B.mulRight _ _ f (B.mul _ _ c₁ c₃) ≫
        B.mulLeft _ _ X₂ (B.mulRight _ _ g c₃ ≫ B.mulLeft _ _ c₂ e)) ≫
          (B.assoc h _ _ X₂ c₂ c₄).inv = (B.assoc h _ _ X₁ c₁ c₃).inv ≫
            B.mulRight _ _ (B.mulRight _ _ f c₁ ≫ B.mulLeft _ _ X₂ g) c₃ ≫
              B.mulLeft _ _ (B.mul _ _ X₂ c₂) e
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      simp only [mulRight, mulLeft, Functor.map_comp, NatTrans.comp_app, Category.assoc]
      erw [B.assoc_naturality_right h le_rfl le_rfl,
        reassoc_of% (B.assoc_naturality_middle h le_rfl le_rfl X₂ g c₃),
        reassoc_of% (B.assoc_naturality_left h le_rfl le_rfl f c₁ c₃)]
    actionUnitIso_hom_naturality := fun f ↦ (B.ru_naturality h f).symm
    actionHomRight_whiskerRight := fun f c X ↦ by
      refine (Iso.eq_inv_comp _).mpr ?_
      exact (B.assoc_naturality_middle h le_rfl le_rfl X f c).symm
    whiskerRight_actionHomLeft := fun c _ _ f X ↦ by
      refine (Iso.eq_inv_comp _).mpr ?_
      exact (B.assoc_naturality_right h le_rfl le_rfl X c f).symm
    actionHom_associator := fun c₁ c₂ c₃ X ↦ by
      have p := B.pentagon h le_rfl le_rfl le_rfl X c₁ c₂ c₃
      change B.mulLeft h le_rfl X (B.assoc le_rfl le_rfl le_rfl c₁ c₂ c₃).hom ≫
          (B.assoc h le_rfl le_rfl X c₁ (B.mul le_rfl le_rfl c₂ c₃)).inv ≫
            (B.assoc h le_rfl le_rfl (B.mul h le_rfl X c₁) c₂ c₃).inv =
        (B.assoc h le_rfl le_rfl X (B.mul le_rfl le_rfl c₁ c₂) c₃).inv ≫
          B.mulRight h le_rfl (B.assoc h le_rfl le_rfl X c₁ c₂).inv c₃
      have hinv : B.mulRight h le_rfl (B.assoc h le_rfl le_rfl X c₁ c₂).inv c₃ ≫
          B.mulRight h le_rfl (B.assoc h le_rfl le_rfl X c₁ c₂).hom c₃ = 𝟙 _ := by
        simp [mulRight, ← NatTrans.comp_app, ← Functor.map_comp]
      rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq, Iso.comp_inv_eq,
        Category.assoc, ← p, ← Category.assoc, hinv, Category.id_comp]
    actionHom_leftUnitor := fun c X ↦ by
      refine (Iso.eq_inv_comp _).mpr ?_
      exact B.triangle h le_rfl X c
    actionHom_rightUnitor := fun c X ↦ by
      refine (Iso.eq_inv_comp _).mpr ?_
      exact B.assoc_ru h le_rfl X c }

attribute [local instance] leftAction rightAction

/-- Composition as a balanced functor. -/
def balanced {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    BalancedFunctor k (B.Cell j j le_rfl) (B.Cell i j h) (B.Cell j l h')
      (B.Cell i l (h.trans h')) where
  toFunctor := B.comp h h'
  rightExactLinear_left := B.rightExactLinear_left h h'
  rightExactLinear_right := B.rightExactLinear_right h h'
  balance X c Y := B.assoc h le_rfl h' X c Y
  balance_naturality_left f c Y := B.assoc_naturality_left h le_rfl h' f c Y
  balance_naturality_middle X _ _ g Y := B.assoc_naturality_middle h le_rfl h' X g Y
  balance_naturality_right X c _ _ e := B.assoc_naturality_right h le_rfl h' X c e
  pentagon X c c' Y := by
    change (B.assoc h le_rfl h' X (B.mul le_rfl le_rfl c c') Y).hom ≫
        B.mulLeft h h' X (B.assoc le_rfl le_rfl h' c c' Y).hom =
      B.mulRight h h' (B.assoc h le_rfl le_rfl X c c').inv Y ≫
        (B.assoc h le_rfl h' (B.mul h le_rfl X c) c' Y).hom ≫
          (B.assoc h le_rfl h' X c (B.mul le_rfl h' c' Y)).hom
    have hinv : B.mulRight h h' (B.assoc h le_rfl le_rfl X c c').inv Y ≫
        B.mulRight h h' (B.assoc h le_rfl le_rfl X c c').hom Y = 𝟙 _ := by
      simp [mulRight, ← NatTrans.comp_app, ← Functor.map_comp]
    rw [← B.pentagon h le_rfl le_rfl h' X c c' Y, ← Category.assoc, hinv, Category.id_comp]
  triangle X Y := B.triangle h h' X Y

end Views

/-- A collage is a diagram of the Morita 3-category: its diagonal categories are rigid and every
composition exhibits a relative tensor product. -/
structure IsMoritaDiagram : Prop where
  /-- Diagonal categories are rigid. -/
  rigid : ∀ i, letI := B.monoidal i; Nonempty (RigidCategory (B.Cell i i le_rfl))
  /-- Compositions are universal. -/
  universal : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
    letI := B.monoidal j
    letI := B.leftAction j l h'
    letI := B.rightAction i j h
    (B.balanced h h').IsRelativeTensor

/-- The restriction of a collage along a monotone map of points. -/
def restrict (f : Q →o P) : Collage k Q where
  hom i j h := B.hom (f i) (f j) (f.monotone h)
  comp _ _ := B.comp _ _
  rightExactLinear_left _ _ := B.rightExactLinear_left _ _
  rightExactLinear_right _ _ := B.rightExactLinear_right _ _
  unit i := B.unit (f i)
  assoc _ _ _ := B.assoc _ _ _
  assoc_naturality_left _ _ _ := B.assoc_naturality_left _ _ _
  assoc_naturality_middle _ _ _ := B.assoc_naturality_middle _ _ _
  assoc_naturality_right _ _ _ := B.assoc_naturality_right _ _ _
  leftUnitor _ := B.leftUnitor _
  rightUnitor _ := B.rightUnitor _
  pentagon _ _ _ _ := B.pentagon _ _ _ _
  triangle _ _ := B.triangle _ _

theorem restrict_id : B.restrict OrderHom.id = B := rfl

theorem restrict_comp {R : Type} [Preorder R] (g : R →o Q) (f : Q →o P) :
    B.restrict (f.comp g) = (B.restrict f).restrict g := rfl

theorem IsMoritaDiagram.restrict (hB : B.IsMoritaDiagram) (f : Q →o P) :
    (B.restrict f).IsMoritaDiagram where
  rigid i := hB.rigid (f i)
  universal h h' := hB.universal (f.monotone h) (f.monotone h')

end Collage

namespace CollageData

variable {k : Type w} [Field k] {n m : SimplexCategory} (B : CollageData k n)

/-- The restriction of a collage along a map of simplices. -/
abbrev pullback (f : m ⟶ n) : CollageData k m := B.restrict f.toOrderHom

theorem pullback_id : B.pullback (𝟙 n) = B := rfl

theorem pullback_comp {l : SimplexCategory} (g : l ⟶ m) (f : m ⟶ n) :
    B.pullback (g ≫ f) = (B.pullback f).pullback g := rfl

end CollageData

theorem Collage.IsMoritaDiagram.pullback {k : Type w} [Field k] {n m : SimplexCategory}
    {B : CollageData k n} (hB : B.IsMoritaDiagram) (f : m ⟶ n) : (B.pullback f).IsMoritaDiagram :=
  hB.restrict _ f.toOrderHom

end Canon

end
