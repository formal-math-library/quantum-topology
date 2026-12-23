import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.TwoColour
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.UnitCoherence

/-!
# Coherence of the constraints of the colours of two points

The constraints of the splittings of the colours of two points satisfy the axioms of a level
diagram: on one colour they are those of one point, and on both colours the exchanges of copowers
with the product.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnitVect

open Copower

universe w

variable {k : Type w} [Field k] {P : Type} [Preorder P] {A B C : Collage k P}
  {Φ : CollageProduct A B C} {t u v r tu uv tv vr tuv uvr w' : Option TwoPart}

/-- Associativity is natural. -/
theorem twoα_naturality (p₁ : TwoSplit t u tu) (p₂ : TwoSplit tu v w')
    (p₃ : TwoSplit u v uv) (p₄ : TwoSplit t uv w') {i j : P} (h : i ≤ j)
    {X X' : (twoCollage A B C t).Cell i j h} (f : X ⟶ X')
    {Y Y' : (twoCollage A B C u).Cell i j h} (g : Y ⟶ Y')
    {Z Z' : (twoCollage A B C v).Cell i j h} (e : Z ⟶ Z') :
    (twoProd Φ p₂).map h ((twoProd Φ p₁).map h f g) e ≫
        (twoα Φ p₁ p₂ p₃ p₄ h X' Y' Z').hom =
      (twoα Φ p₁ p₂ p₃ p₄ h X Y Z).hom ≫
        (twoProd Φ p₄).map h f ((twoProd Φ p₃).map h g e) := by
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄
  · next v =>
      exact colourα_naturality (B := baseCollage A B C v) (.left false) (.left v.isSome)
        (.left v.isSome) (.left v.isSome) h f g e
  · next p =>
      exact colourα_naturality (B := partCollage A B C p) (.left true) .right .right (.left true) h
        f g e
  · exact pushLeft_naturality _ (Φ.rightExactLinear_left _ _ _) _ _ _ f g e
  · exact pushLeft_naturality _ (Φ.flip.rightExactLinear_left _ _ _) _ _ _ f g e
  · next p =>
      exact colourα_naturality (B := partCollage A B C p) .right .right (.left false) .right h f g e
  · have e₁ := pushMiddle_naturality (Φ.functor i j h) (Φ.rightExactLinear_left i j h)
      (Φ.rightExactLinear_right i j h) (rightCp A B C .fst i j h) (leftCp A B C .snd i j h)
      (leftCp A B C .both i j h) g f e
    rw [← bimap_flip (rightCp A B C .fst i j h).act] at e₁
    exact e₁
  · have e₁ := pushMiddle_naturality (Φ.flip.functor i j h) (Φ.flip.rightExactLinear_left i j h)
      (Φ.flip.rightExactLinear_right i j h) (rightCp A B C .snd i j h)
      (leftCp A B C .fst i j h) (leftCp A B C .both i j h) g f e
    rw [← bimap_flip (rightCp A B C .snd i j h).act] at e₁
    exact e₁
  · have e₁ := pushRight_naturality (Φ.functor i j h) (Φ.rightExactLinear_left i j h)
      (rightCp A B C .snd i j h) (rightCp A B C .both i j h) e f g
    rw [← bimap_flip (rightCp A B C .both i j h).act,
      ← bimap_flip (rightCp A B C .snd i j h).act] at e₁
    exact e₁
  · have e₁ := pushRight_naturality (Φ.flip.functor i j h) (Φ.flip.rightExactLinear_left i j h)
      (rightCp A B C .fst i j h) (rightCp A B C .both i j h) e f g
    rw [← bimap_flip (rightCp A B C .both i j h).act,
      ← bimap_flip (rightCp A B C .fst i j h).act] at e₁
    exact e₁

/-- Symmetry is natural. -/
theorem twoσ_naturality (p₁ : TwoSplit t u w') (p₂ : TwoSplit u t w') {i j : P}
    (h : i ≤ j) {X X' : (twoCollage A B C t).Cell i j h} (f : X ⟶ X')
    {Y Y' : (twoCollage A B C u).Cell i j h} (g : Y ⟶ Y') :
    (twoProd Φ p₁).map h f g ≫ (twoσ Φ p₁ p₂ h X' Y').hom =
      (twoσ Φ p₁ p₂ h X Y).hom ≫ (twoProd Φ p₂).map h g f := by
  cases p₁ <;> cases p₂
  · exact colourσ_naturality (B := baseCollage A B C none) (.left false) (.left false) h f g
  · next p => exact colourσ_naturality (B := partCollage A B C p) (.left true) .right h f g
  · next p => exact colourσ_naturality (B := partCollage A B C p) .right (.left true) h f g
  · exact ((Category.comp_id _).trans (bimap_flip _ f g).symm).trans (Category.id_comp _).symm
  · exact ((Category.comp_id _).trans (bimap_flip _ g f)).trans (Category.id_comp _).symm

/-- The unit isomorphism is natural. -/
theorem twoυ_naturality (he : t = none) (p : TwoSplit t u u) {i j : P}
    (h : i ≤ j) {X X' : (twoCollage A B C u).Cell i j h} (f : X ⟶ X') :
    (twoProd Φ p).map h (𝟙 ((twoOne A B C he).cell i j h)) f ≫ (twoυ Φ he p h X').hom =
      (twoυ Φ he p h X).hom ≫ f := by
  cases p with
  | left => exact colourυ_naturality (B := baseCollage A B C u) rfl (.left u.isSome) h f

/-- Associativity commutes with composition. -/
theorem twoα_comp (p₁ : TwoSplit t u tu) (p₂ : TwoSplit tu v w')
    (p₃ : TwoSplit u v uv) (p₄ : TwoSplit t uv w') {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : (twoCollage A B C t).Cell i j h) (Y : (twoCollage A B C u).Cell i j h)
    (Z : (twoCollage A B C v).Cell i j h) (X' : (twoCollage A B C t).Cell j l h')
    (Y' : (twoCollage A B C u).Cell j l h') (Z' : (twoCollage A B C v).Cell j l h') :
    ((twoProd Φ p₂).interchange h h' _ _ _ _).hom ≫
        (twoProd Φ p₂).map (h.trans h') ((twoProd Φ p₁).interchange h h' X Y X' Y').hom
          (𝟙 _) ≫ (twoα Φ p₁ p₂ p₃ p₄ (h.trans h') _ _ _).hom =
      (twoCollage A B C w').mulHom h h' (twoα Φ p₁ p₂ p₃ p₄ h X Y Z).hom
          (twoα Φ p₁ p₂ p₃ p₄ h' X' Y' Z').hom ≫
        ((twoProd Φ p₄).interchange h h' _ _ _ _).hom ≫
          (twoProd Φ p₄).map (h.trans h') (𝟙 _)
            ((twoProd Φ p₃).interchange h h' Y Z Y' Z').hom := by
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄
  · next v =>
      exact colourα_comp (B := baseCollage A B C v) (.left false) (.left v.isSome) (.left v.isSome)
        (.left v.isSome) h h' X Y Z X' Y' Z'
  · next p =>
      exact colourα_comp (B := partCollage A B C p) (.left true) .right .right (.left true) h h' X
        Y Z X' Y' Z'
  · exact Φ.pushLeft_comp (leftCp A B C .fst) (leftCp A B C .both) h h' X X' Y Y' Z Z'
  · exact Φ.flip.pushLeft_comp (leftCp A B C .snd) (leftCp A B C .both) h h' X X' Y Y' Z Z'
  · next p =>
      exact colourα_comp (B := partCollage A B C p) .right .right (.left false) .right h h' X Y Z
        X' Y' Z'
  · exact Φ.pushMiddle_comp (rightCp A B C .fst) (leftCp A B C .snd) (leftCp A B C .both) h h' Y Y'
        X X' Z Z'
  · exact Φ.flip.pushMiddle_comp (rightCp A B C .snd) (leftCp A B C .fst) (leftCp A B C .both) h h'
        Y Y' X X' Z Z'
  · have e₁ := Φ.pushRight_comp (rightCp A B C .snd) (rightCp A B C .both) h h' Z Z' X X' Y Y'
    rw [← bimap_flip (rightCp A B C .both i l (h.trans h')).act] at e₁
    exact e₁
  · have e₁ := Φ.flip.pushRight_comp (rightCp A B C .fst) (rightCp A B C .both) h h' Z Z' X X' Y Y'
    rw [← bimap_flip (rightCp A B C .both i l (h.trans h')).act] at e₁
    exact e₁

/-- Associativity respects units. -/
theorem twoα_unit (p₁ : TwoSplit t u tu) (p₂ : TwoSplit tu v w')
    (p₃ : TwoSplit u v uv) (p₄ : TwoSplit t uv w') (i : P) :
    ((twoProd Φ p₂).unitIso i).hom ≫
        (twoProd Φ p₂).map le_rfl ((twoProd Φ p₁).unitIso i).hom (𝟙 _) ≫
          (twoα Φ p₁ p₂ p₃ p₄ le_rfl _ _ _).hom =
      ((twoProd Φ p₄).unitIso i).hom ≫
        (twoProd Φ p₄).map le_rfl (𝟙 _) ((twoProd Φ p₃).unitIso i).hom := by
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄
  · next v =>
      exact colourα_unit (B := baseCollage A B C v) (.left false) (.left v.isSome) (.left v.isSome)
        (.left v.isSome) i
  · next p =>
      exact colourα_unit (B := partCollage A B C p) (.left true) .right .right (.left true) i
  · exact unit_pushLeft _ _ _ _ (Φ.unitIso i).hom
  · exact unit_pushLeft _ _ _ _ (Φ.flip.unitIso i).hom
  · next p => exact colourα_unit (B := partCollage A B C p) .right .right (.left false) .right i
  · exact unit_pushMiddle _ _ _ _ _ _ (Φ.unitIso i).hom
  · exact unit_pushMiddle _ _ _ _ _ _ (Φ.flip.unitIso i).hom
  · have e₁ := unit_pushRight (Φ.functor i i le_rfl) (Φ.rightExactLinear_left i i le_rfl)
      (rightCp A B C .snd i i le_rfl) (rightCp A B C .both i i le_rfl) (Φ.unitIso i).hom
    rw [← bimap_flip (rightCp A B C .both i i le_rfl).act] at e₁
    exact e₁
  · have e₁ := unit_pushRight (Φ.flip.functor i i le_rfl) (Φ.flip.rightExactLinear_left i i le_rfl)
      (rightCp A B C .fst i i le_rfl) (rightCp A B C .both i i le_rfl) (Φ.flip.unitIso i).hom
    rw [← bimap_flip (rightCp A B C .both i i le_rfl).act] at e₁
    exact e₁

/-- Symmetry commutes with composition. -/
theorem twoσ_comp (p₁ : TwoSplit t u w') (p₂ : TwoSplit u t w') {i j l : P} (h : i ≤ j)
    (h' : j ≤ l) (X : (twoCollage A B C t).Cell i j h) (Y : (twoCollage A B C u).Cell i j h)
    (X' : (twoCollage A B C t).Cell j l h') (Y' : (twoCollage A B C u).Cell j l h') :
    ((twoProd Φ p₁).interchange h h' X Y X' Y').hom ≫
        (twoσ Φ p₁ p₂ (h.trans h') _ _).hom =
      (twoCollage A B C w').mulHom h h' (twoσ Φ p₁ p₂ h X Y).hom
          (twoσ Φ p₁ p₂ h' X' Y').hom ≫
        ((twoProd Φ p₂).interchange h h' Y X Y' X').hom := by
  cases p₁ <;> cases p₂
  · exact colourσ_comp (B := baseCollage A B C none) (.left false) (.left false) h h' X Y X' Y'
  · next p => exact colourσ_comp (B := partCollage A B C p) (.left true) .right h h' X Y X' Y'
  · next p => exact colourσ_comp (B := partCollage A B C p) .right (.left true) h h' X Y X' Y'
  · exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (C.mulHom_id h h' _ _).symm))
  · exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (C.mulHom_id h h' _ _).symm))

/-- Symmetry respects units. -/
theorem twoσ_unit (p₁ : TwoSplit t u w') (p₂ : TwoSplit u t w') (i : P) :
    ((twoProd Φ p₁).unitIso i).hom ≫ (twoσ Φ p₁ p₂ le_rfl _ _).hom =
      ((twoProd Φ p₂).unitIso i).hom := by
  cases p₁ <;> cases p₂
  · exact colourσ_unit (B := baseCollage A B C none) (.left false) (.left false) i
  · next p => exact colourσ_unit (B := partCollage A B C p) (.left true) .right i
  · next p => exact colourσ_unit (B := partCollage A B C p) .right (.left true) i
  · exact Category.comp_id _
  · exact Category.comp_id _

/-- The unit isomorphism commutes with composition. -/
theorem twoυ_comp (he : t = none) (p : TwoSplit t u u) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : (twoCollage A B C u).Cell i j h) (X' : (twoCollage A B C u).Cell j l h') :
    ((twoProd Φ p).interchange h h' _ X _ X').hom ≫
        (twoProd Φ p).map (h.trans h') ((twoOne A B C he).compIso h h').hom (𝟙 _) ≫
          (twoυ Φ he p (h.trans h') _).hom =
      (twoCollage A B C u).mulHom h h' (twoυ Φ he p h X).hom (twoυ Φ he p h' X').hom := by
  cases p with
  | left => exact colourυ_comp (B := baseCollage A B C u) rfl (.left u.isSome) h h' X X'

/-- The unit isomorphism respects units. -/
theorem twoυ_unit (he : t = none) (p : TwoSplit t u u) (i : P) :
    ((twoProd Φ p).unitIso i).hom ≫
        (twoProd Φ p).map le_rfl ((twoOne A B C he).unitIso i).hom (𝟙 _) ≫
          (twoυ Φ he p le_rfl _).hom = 𝟙 _ := by
  cases p with
  | left => exact colourυ_unit (B := baseCollage A B C u) rfl (.left u.isSome) i

/-- The pentagon. -/
theorem twoα_pentagon (a : TwoSplit t u tu) (b : TwoSplit tu v tuv)
    (c : TwoSplit tuv r w') (d : TwoSplit u v uv) (e : TwoSplit t uv tuv)
    (f : TwoSplit uv r uvr) (g : TwoSplit t uvr w') (p : TwoSplit v r vr)
    (q : TwoSplit u vr uvr) (s : TwoSplit tu vr w') {i j : P} (h : i ≤ j)
    (X : (twoCollage A B C t).Cell i j h) (Y : (twoCollage A B C u).Cell i j h)
    (Z : (twoCollage A B C v).Cell i j h) (O : (twoCollage A B C r).Cell i j h) :
    (twoProd Φ c).map h (twoα Φ a b d e h X Y Z).hom (𝟙 O) ≫
        (twoα Φ e c f g h X _ O).hom ≫
          (twoProd Φ g).map h (𝟙 X) (twoα Φ d f p q h Y Z O).hom =
      (twoα Φ b c p s h _ Z O).hom ≫ (twoα Φ a s q g h X Y _).hom := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;>
    cases p <;> cases q <;> cases s
  · exact colourα_pentagon (B := baseCollage A B C r) (.left false) (.left false) (.left r.isSome)
        (.left false) (.left false) (.left r.isSome) (.left r.isSome) (.left r.isSome)
        (.left r.isSome) (.left r.isSome) h X Y Z O
  · next p =>
      exact colourα_pentagon (B := partCollage A B C p) (.left false) (.left true) .right
        (.left true) (.left true) .right (.left true) .right (.left true) (.left true) h X Y Z O
  · exact pushLeft_assocIso _ (Φ.rightExactLinear_left _ _ _) _ _ _ X Y Z O
  · exact pushLeft_assocIso _ (Φ.flip.rightExactLinear_left _ _ _) _ _ _ X Y Z O
  · next p =>
      exact colourα_pentagon (B := partCollage A B C p) (.left true) .right .right .right
        (.left true) .right (.left true) (.left false) .right .right h X Y Z O
  · exact pushLeft_pushMiddle _ (Φ.rightExactLinear_left _ _ _) _ _ _ _ _ X Z Y O
  · exact pushLeft_pushMiddle _ (Φ.flip.rightExactLinear_left _ _ _) _ _ _ _ _ X Z Y O
  · have e₁ := pushLeft_commIso (Φ.functor i j h) (Φ.rightExactLinear_left i j h)
      (Φ.rightExactLinear_right i j h) (leftCp A B C .fst i j h) (leftCp A B C .both i j h)
      (rightCp A B C .snd i j h) (rightCp A B C .both i j h) X O Y Z
    rw [← bimap_flip (rightCp A B C .both i j h).act] at e₁
    exact e₁
  · have e₁ := pushLeft_commIso (Φ.flip.functor i j h) (Φ.flip.rightExactLinear_left i j h)
      (Φ.flip.rightExactLinear_right i j h) (leftCp A B C .snd i j h) (leftCp A B C .both i j h)
      (rightCp A B C .fst i j h) (rightCp A B C .both i j h) X O Y Z
    rw [← bimap_flip (rightCp A B C .both i j h).act] at e₁
    exact e₁
  · next p =>
      exact colourα_pentagon (B := partCollage A B C p) .right .right .right (.left false) .right
        (.left false) .right (.left false) (.left false) .right h X Y Z O
  · exact pushMiddle_assocIso _ (Φ.rightExactLinear_left _ _ _) _ _ _ _ Y Z X O
  · exact pushMiddle_assocIso _ (Φ.flip.rightExactLinear_left _ _ _) _ _ _ _ Y Z X O
  · have e₁ := pushMiddle_commIso (Φ.functor i j h) (Φ.rightExactLinear_left i j h)
      (Φ.rightExactLinear_right i j h) (rightCp A B C .fst i j h) (leftCp A B C .snd i j h)
      (leftCp A B C .both i j h) (rightCp A B C .snd i j h) (rightCp A B C .both i j h) Y O X Z
    rw [← bimap_flip (rightCp A B C .both i j h).act] at e₁
    exact e₁
  · have e₁ := pushMiddle_commIso (Φ.flip.functor i j h) (Φ.flip.rightExactLinear_left i j h)
      (Φ.flip.rightExactLinear_right i j h) (rightCp A B C .snd i j h) (leftCp A B C .fst i j h)
      (leftCp A B C .both i j h) (rightCp A B C .fst i j h) (rightCp A B C .both i j h) Y O X Z
    rw [← bimap_flip (rightCp A B C .both i j h).act] at e₁
    exact e₁
  · have e₁ := pushRight_revAssocIso (Φ.functor i j h) (Φ.rightExactLinear_left i j h)
      (rightCp A B C .snd i j h) (rightCp A B C .both i j h) Z O X Y
    rw [← bimap_flip (rightCp A B C .both i j h).act] at e₁
    exact e₁
  · have e₁ := pushRight_revAssocIso (Φ.flip.functor i j h) (Φ.flip.rightExactLinear_left i j h)
      (rightCp A B C .fst i j h) (rightCp A B C .both i j h) Z O X Y
    rw [← bimap_flip (rightCp A B C .both i j h).act] at e₁
    exact e₁

/-- The hexagon. -/
theorem twoσ_hexagon (a : TwoSplit t u tu) (b : TwoSplit tu v w')
    (c : TwoSplit u v uv) (d : TwoSplit t uv w') (e : TwoSplit uv t w')
    (f : TwoSplit u t tu) (g : TwoSplit t v tv) (p : TwoSplit u tv w')
    (q : TwoSplit v t tv) {i j : P} (h : i ≤ j) (X : (twoCollage A B C t).Cell i j h)
    (Y : (twoCollage A B C u).Cell i j h) (Z : (twoCollage A B C v).Cell i j h) :
    (twoα Φ a b c d h X Y Z).hom ≫ (twoσ Φ d e h X _).hom ≫
        (twoα Φ c e q p h Y Z X).hom =
      (twoProd Φ b).map h (twoσ Φ a f h X Y).hom (𝟙 Z) ≫ (twoα Φ f b g p h Y X Z).hom ≫
        (twoProd Φ p).map h (𝟙 Y) (twoσ Φ g q h X Z).hom := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;>
    cases p <;> cases q
  · exact colourσ_hexagon (B := baseCollage A B C none) (.left false) (.left false) (.left false)
        (.left false) (.left false) (.left false) (.left false) (.left false) (.left false) h X Y Z
  · next p =>
      exact colourσ_hexagon (B := partCollage A B C p) (.left false) (.left true) (.left true)
        (.left true) .right (.left false) (.left true) (.left true) .right h X Y Z
  · next p =>
      exact colourσ_hexagon (B := partCollage A B C p) (.left true) .right .right (.left true)
        .right .right (.left false) .right (.left false) h X Y Z
  · exact pushLeft_compareIso _ (Φ.rightExactLinear_left _ _ _) _ _ _ _ _ _ _ X Y Z
  · exact pushLeft_compareIso _ (Φ.flip.rightExactLinear_left _ _ _) _ _ _ _ _ _ _ X Y Z
  · next p =>
      exact colourσ_hexagon (B := partCollage A B C p) .right .right (.left false) .right
        (.left true) (.left true) .right (.left true) (.left true) h X Y Z
  · refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans
      ((pushMiddle_pushRight_inv _ _ (Φ.rightExactLinear_right _ _ _) _ _ _
        (leftCp A B C .fst i j h) _ Y X Z).trans (congrArg (_ ≫ ·) ?_))
    exact ((congrArg (_ ≫ ·) (bimap_id _ _ _)).trans (Category.comp_id _)).symm
  · refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans
      ((pushMiddle_pushRight_inv _ _ (Φ.flip.rightExactLinear_right _ _ _) _ _ _
        (leftCp A B C .snd i j h) _ Y X Z).trans (congrArg (_ ≫ ·) ?_))
    exact ((congrArg (_ ≫ ·) (bimap_id _ _ _)).trans (Category.comp_id _)).symm
  · refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans
      ((pushRight_pushMiddle_flip _ _ (Φ.rightExactLinear_right _ _ _) _ _ _
        (rightCp A B C .fst i j h) _ Z X Y).trans ?_)
    refine Eq.symm (Eq.trans (congrArg (· ≫ _) (bimap_id _ _ _)) ?_)
    exact (Category.id_comp _).trans (congrArg (_ ≫ ·) (bimap_flip _ _ _))
  · refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans
      ((pushRight_pushMiddle_flip _ _ (Φ.flip.rightExactLinear_right _ _ _) _ _ _
        (rightCp A B C .snd i j h) _ Z X Y).trans ?_)
    refine Eq.symm (Eq.trans (congrArg (· ≫ _) (bimap_id _ _ _)) ?_)
    exact (Category.id_comp _).trans (congrArg (_ ≫ ·) (bimap_flip _ _ _).symm)

/-- Symmetry is an involution. -/
theorem twoσ_σ (p₁ : TwoSplit t u w') (p₂ : TwoSplit u t w') {i j : P} (h : i ≤ j)
    (X : (twoCollage A B C t).Cell i j h) (Y : (twoCollage A B C u).Cell i j h) :
    (twoσ Φ p₁ p₂ h X Y).hom ≫ (twoσ Φ p₂ p₁ h Y X).hom = 𝟙 _ := by
  cases p₁ <;> cases p₂
  · exact colourσ_σ (B := baseCollage A B C none) (.left false) (.left false) h X Y
  · next p => exact colourσ_σ (B := partCollage A B C p) (.left true) .right h X Y
  · next p => exact colourσ_σ (B := partCollage A B C p) .right (.left true) h X Y
  · exact Category.comp_id _
  · exact Category.comp_id _

/-- The triangle. -/
theorem twoα_υ (he : r = none) (a : TwoSplit r t t) (b : TwoSplit t u w')
    (c : TwoSplit r w' w') {i j : P} (h : i ≤ j) (X : (twoCollage A B C t).Cell i j h)
    (Y : (twoCollage A B C u).Cell i j h) :
    (twoα Φ a b b c h _ X Y).hom ≫ (twoυ Φ he c h _).hom =
      (twoProd Φ b).map h (twoυ Φ he a h X).hom (𝟙 Y) := by
  cases a
  cases b <;> cases c
  · exact colourα_υ (B := baseCollage A B C u) rfl (.left false) (.left u.isSome) (.left u.isSome)
        h X Y
  · next p => exact colourα_υ (B := partCollage A B C p) rfl (.left true) .right (.left true) h X Y
  · exact pushLeft_unitIso _ (Φ.rightExactLinear_left _ _ _) _ _ _ X Y
  · exact pushLeft_unitIso _ (Φ.flip.rightExactLinear_left _ _ _) _ _ _ X Y

end Canon.UnitVect

end
