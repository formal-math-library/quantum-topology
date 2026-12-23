import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CopowerMap
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.LevelHom
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.UnitData

/-!
# Morphisms of collages as morphisms of canonical diagrams

A morphism of collages extends to the canonical level diagrams on one point by the identity on the
empty colour and the comparison of copowers, and icons extend by the identity.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

universe w

variable {k : Type w} [Field k] {P : Type} [Preorder P] {B B' : Collage k P}

namespace UnitVect

open Copower

/-- Two identities after a morphism. -/
theorem comp_ids {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) {p q : Y ⟶ Y} (hp : p = 𝟙 Y)
    (hq : q = 𝟙 Y) : f ≫ p ≫ q = f := by
  simp [hp, hq]

/-- Two identities before a morphism. -/
theorem ids_comp {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) {p q : X ⟶ X} (hp : p = 𝟙 X)
    (hq : q = 𝟙 X) : p ≫ q ≫ f = f := by
  simp [hp, hq]

/-- The morphism of the collages of a colour. -/
abbrev colourHom (F : CollageHom B B') :
    ∀ b : Bool, CollageHom (colourCollage B b) (colourCollage B' b)
  | false => CollageHom.id (trivialCollage k P)
  | true => F

variable (F : CollageHom B B') {t u v tu uv w' : Bool}

/-- The comparison of the products of splittings. -/
def colourν : ∀ {t u w' : Bool} (p : ColourSplit t u w') {i j : P} (h : i ≤ j)
    (X : (colourCollage B t).Cell i j h) (Y : (colourCollage B u).Cell i j h),
    (colourProd B' p).obj h (((colourHom F t).app i j h).obj X)
        (((colourHom F u).app i j h).obj Y) ≅
      ((colourHom F w').app i j h).obj ((colourProd B p).obj h X Y)
  | _, _, _, .left false, _, _, _, _, _ => Iso.refl _
  | _, _, _, .left true, i, j, h, X, Y =>
      mapIso (F.app i j h) (F.rightExactLinear i j h) (copower (B.hom i j h))
        (copower (B'.hom i j h)) X Y
  | _, _, _, .right, i, j, h, X, Y =>
      mapIso (F.app i j h) (F.rightExactLinear i j h) (rightCopower (B.hom i j h))
        (rightCopower (B'.hom i j h)) Y X

/-- The comparison of the units of the empty colour. -/
def colourOneIso : ∀ {b : Bool} (hb : b = false) {i j : P} (h : i ≤ j),
    (colourOne B' hb).cell i j h ≅ ((colourHom F b).app i j h).obj ((colourOne B hb).cell i j h)
  | false, _, _, _, _ => Iso.refl _

/-- The comparison of products is natural. -/
theorem colourν_naturality (p : ColourSplit t u w') {i j : P} (h : i ≤ j)
    {X X' : (colourCollage B t).Cell i j h} (f : X ⟶ X')
    {Y Y' : (colourCollage B u).Cell i j h} (g : Y ⟶ Y') :
    (colourProd B' p).map h (((colourHom F t).app i j h).map f)
        (((colourHom F u).app i j h).map g) ≫ (colourν F p h X' Y').hom =
      (colourν F p h X Y).hom ≫
        ((colourHom F w').app i j h).map ((colourProd B p).map h f g) := by
  cases p
  · cases u
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact mapIso_naturality _ _ _ _ f g
  · have e := mapIso_naturality (F.app i j h) (F.rightExactLinear i j h)
      (rightCopower (B.hom i j h)) (rightCopower (B'.hom i j h)) g f
    rw [← bimap_flip (rightCopower (B'.hom i j h)).act,
      ← bimap_flip (rightCopower (B.hom i j h)).act] at e
    exact e

/-- The comparison of products commutes with composition. -/
theorem colourν_comp (p : ColourSplit t u w') {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : (colourCollage B t).Cell i j h) (Y : (colourCollage B u).Cell i j h)
    (X' : (colourCollage B t).Cell j l h') (Y' : (colourCollage B u).Cell j l h') :
    ((colourProd B' p).interchange h h' _ _ _ _).hom ≫
        (colourProd B' p).map (h.trans h') ((colourHom F t).μ h h' X X').hom
          ((colourHom F u).μ h h' Y Y').hom ≫ (colourν F p (h.trans h') _ _).hom =
      (colourCollage B' w').mulHom h h' (colourν F p h X Y).hom (colourν F p h' X' Y').hom ≫
        ((colourHom F w').μ h h' _ _).hom ≫
          ((colourHom F w').app i l (h.trans h')).map
            ((colourProd B p).interchange h h' X Y X' Y').hom := by
  cases p
  · cases u
    · exact (comp_ids _ (bimap_id _ _ _) rfl).trans
        (ids_comp _ (Collage.mulHom_id _ h h' _ _) rfl).symm
    · exact mapIso_comp F (fun i j h ↦ copower (B.hom i j h))
        (fun i j h ↦ copower (B'.hom i j h)) h h' X X' Y Y'
  · have e := mapIso_comp F (fun i j h ↦ rightCopower (B.hom i j h))
      (fun i j h ↦ rightCopower (B'.hom i j h)) h h' Y Y' X X'
    rw [← bimap_flip (rightCopower (B'.hom i l (h.trans h'))).act] at e
    exact e

/-- The comparison of products respects units. -/
theorem colourν_unit (p : ColourSplit t u w') (i : P) :
    ((colourProd B' p).unitIso i).hom ≫
        (colourProd B' p).map le_rfl ((colourHom F t).ε i).hom ((colourHom F u).ε i).hom ≫
          (colourν F p le_rfl _ _).hom =
      ((colourHom F w').ε i).hom ≫
        ((colourHom F w').app i i le_rfl).map ((colourProd B p).unitIso i).hom := by
  cases p
  · cases u
    · exact (comp_ids _ (bimap_id _ _ _) rfl).trans (Category.id_comp _).symm
    · exact mapIso_unit _ _ _ _ (F.ε i).hom
  · have e := mapIso_unit (F.app i i le_rfl) (F.rightExactLinear i i le_rfl)
      (rightCopower (B.hom i i le_rfl)) (rightCopower (B'.hom i i le_rfl)) (F.ε i).hom
    rw [← bimap_flip (rightCopower (B'.hom i i le_rfl)).act] at e
    exact e

/-- The comparison of units commutes with composition. -/
theorem colourOneIso_comp {b : Bool} (hb : b = false) {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    ((colourOne B' hb).compIso h h').hom ≫ (colourOneIso F hb (h.trans h')).hom =
      (colourCollage B' b).mulHom h h' (colourOneIso F hb h).hom (colourOneIso F hb h').hom ≫
        ((colourHom F b).μ h h' _ _).hom ≫
          ((colourHom F b).app i l (h.trans h')).map ((colourOne B hb).compIso h h').hom := by
  subst hb
  change (λ_ (𝟙_ (code k).Obj)).hom ≫ 𝟙 _ =
    (trivialCollage k P).mulHom h h' (𝟙 _) (𝟙 _) ≫ 𝟙 _ ≫ (λ_ (𝟙_ (code k).Obj)).hom
  simp

/-- The comparison of units respects units. -/
theorem colourOneIso_unit {b : Bool} (hb : b = false) (i : P) :
    ((colourOne B' hb).unitIso i).hom ≫ (colourOneIso F hb le_rfl).hom =
      ((colourHom F b).ε i).hom ≫
        ((colourHom F b).app i i le_rfl).map ((colourOne B hb).unitIso i).hom := by
  subst hb
  rfl

/-- The comparisons respect associativity. -/
theorem colourν_α (p₁ : ColourSplit t u tu) (p₂ : ColourSplit tu v w')
    (p₃ : ColourSplit u v uv) (p₄ : ColourSplit t uv w') {i j : P} (h : i ≤ j)
    (X : (colourCollage B t).Cell i j h) (Y : (colourCollage B u).Cell i j h)
    (Z : (colourCollage B v).Cell i j h) :
    (colourProd B' p₂).map h (colourν F p₁ h X Y).hom (𝟙 _) ≫ (colourν F p₂ h _ Z).hom ≫
        ((colourHom F w').app i j h).map (colourα B p₁ p₂ p₃ p₄ h X Y Z).hom =
      (colourα B' p₁ p₂ p₃ p₄ h _ _ _).hom ≫
        (colourProd B' p₄).map h (𝟙 _) (colourν F p₃ h Y Z).hom ≫
          (colourν F p₄ h X _).hom := by
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄
  · cases v
    · exact (ids_comp _ (bimap_id _ _ _) rfl).trans (comp_ids _ (bimap_id _ _ _) rfl).symm
    · exact mapIso_assocIso _ _ _ _ X Y Z
  · exact mapIso_commIso _ _ _ _ _ _ X Z Y
  · exact mapIso_revAssocIso _ _ _ _ Y Z X

/-- The comparisons respect symmetry. -/
theorem colourν_σ (p₁ : ColourSplit t u w') (p₂ : ColourSplit u t w') {i j : P} (h : i ≤ j)
    (X : (colourCollage B t).Cell i j h) (Y : (colourCollage B u).Cell i j h) :
    (colourν F p₁ h X Y).hom ≫ ((colourHom F w').app i j h).map (colourσ B p₁ p₂ h X Y).hom =
      (colourσ B' p₁ p₂ h _ _).hom ≫ (colourν F p₂ h Y X).hom := by
  cases p₁ <;> cases p₂
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact mapIso_compareIso _ _ _ _ _ _ X Y
  · exact mapIso_compareIso _ _ _ _ _ _ Y X

/-- The comparisons respect the unit isomorphisms. -/
theorem colourν_υ (he : t = false) (p : ColourSplit t u u) {i j : P} (h : i ≤ j)
    (X : (colourCollage B u).Cell i j h) :
    (colourProd B' p).map h (colourOneIso F he h).hom (𝟙 _) ≫ (colourν F p h _ X).hom ≫
        ((colourHom F u).app i j h).map (colourυ B he p h X).hom =
      (colourυ B' he p h _).hom := by
  cases p
  cases u
  · exact ids_comp _ (bimap_id _ _ _) rfl
  · exact mapIso_unitIso _ _ _ _ X

variable {F} {G : CollageHom B B'}

/-- The icon of a colour. -/
abbrev colourIcon (η : F ⟶ G) : ∀ b : Bool, colourHom F b ⟶ colourHom G b
  | false => 𝟙 (CollageHom.id (trivialCollage k P))
  | true => η

/-- An extended icon commutes with the comparisons of products. -/
theorem colourIcon_ν (η : F ⟶ G) (p : ColourSplit t u w') {i j : P} (h : i ≤ j)
    (X : (colourCollage B t).Cell i j h) (Y : (colourCollage B u).Cell i j h) :
    (colourν F p h X Y).hom ≫
        ((colourIcon η w').app i j h).app ((colourProd B p).obj h X Y) =
      (colourProd B' p).map h (((colourIcon η t).app i j h).app X)
          (((colourIcon η u).app i j h).app Y) ≫ (colourν G p h X Y).hom := by
  cases p
  · cases u
    · exact (Category.id_comp _).trans
        ((Category.comp_id _).trans (bimap_id (curriedTensor (code k).Obj) X Y)).symm
    · exact mapIso_natTrans _ _ _ _ (G.rightExactLinear i j h) (η.app i j h) X Y
  · exact (mapIso_natTrans _ _ _ _ (G.rightExactLinear i j h) (η.app i j h) Y X).trans
      (congrArg (· ≫ _) (bimap_flip _ _ _).symm)

/-- An extended icon commutes with the comparisons of units. -/
theorem colourIcon_one (η : F ⟶ G) {b : Bool} (hb : b = false) {i j : P} (h : i ≤ j) :
    (colourOneIso F hb h).hom ≫ ((colourIcon η b).app i j h).app ((colourOne B hb).cell i j h) =
      (colourOneIso G hb h).hom := by
  subst hb
  exact Category.id_comp _

end UnitVect

namespace LevelHom

open UnitVect

variable (F : CollageHom B B')

/-- A morphism of collages, as a morphism of their canonical diagrams on one point. -/
def ofCollageHom : LevelHom (LevelData.ofCollage B) (LevelData.ofCollage B') where
  hom S := colourHom F (S 0)
  ν s _ _ h X Y := colourν F (.ofSum (s 0)) h X Y
  oneIso hS _ _ h := colourOneIso F (hS 0) h
  ν_naturality _ _ _ h _ _ f _ _ g := colourν_naturality F _ h f g
  ν_comp _ _ _ _ h h' := colourν_comp F _ h h'
  ν_unit _ i := colourν_unit F _ i
  oneIso_comp _ _ _ _ h h' := colourOneIso_comp F _ h h'
  oneIso_unit _ i := colourOneIso_unit F _ i
  ν_α _ _ _ _ _ _ h := colourν_α F _ _ _ _ h
  ν_σ _ _ _ _ h := colourν_σ F _ _ h
  ν_υ _ _ _ _ h := colourν_υ F _ _ h

/-- Icons of collages extend to the canonical diagrams, functorially. -/
def ofCollageHomFunctor :
    CollageHom B B' ⥤ LevelHom (LevelData.ofCollage B) (LevelData.ofCollage B') where
  obj := ofCollageHom
  map η :=
    { app := fun S ↦ colourIcon η (S 0)
      ν_comm := fun {T U W} s {i j} h ↦ colourIcon_ν η (.ofSum (s 0)) h
      oneIso_comm := fun {S} hS {i j} h ↦ colourIcon_one η (hS 0) h }
  map_id F := LevelHom.hom_ext fun S ↦ by
    change colourIcon (𝟙 F) (S 0) = 𝟙 (colourHom F (S 0))
    cases S 0 <;> rfl
  map_comp {F G H} η θ := LevelHom.hom_ext fun S ↦ by
    change colourIcon (η ≫ θ) (S 0) = colourIcon η (S 0) ≫ colourIcon θ (S 0)
    cases S 0
    · exact (Category.id_comp _).symm
    · rfl

end LevelHom

end Canon

end
