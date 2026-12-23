import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Sliding 1-morphisms isomorphic to identities

An endomorphism isomorphic to an identity slides through any 1-morphism. These 2-cells compose
along both variables, are natural and are respected by pseudofunctors. Inserting and removing
such an endomorphism leaves a 2-cell unchanged.
-/

namespace Canon.IdentitySlide

open CategoryTheory Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- A square `A` between `α` and `α'` commutes with inserting endomorphisms `T`, `S`, `T'`, `S'`
that are isomorphic to identities at the four corners. -/
theorem square_conjugate {a a' b b' : B} {F : a ⟶ a'} {G : b ⟶ b'} {α : a ⟶ b} {α' : a' ⟶ b'}
    (A : F ≫ α' ≅ α ≫ G) {S : a ⟶ a} {S' : a' ⟶ a'} {T : b ⟶ b} {T' : b' ⟶ b'}
    (s : S ≅ 𝟙 a) (s' : S' ≅ 𝟙 a') (t : T ≅ 𝟙 b) (t' : T' ≅ 𝟙 b') :
    𝟙 (F ≫ α' ≫ T' ≫ 𝟙 b') ⊗≫ F ◁ α' ◁ t'.hom ⊗≫ F ◁ s'.inv ▷ α' ⊗≫ F ◁ s'.hom ▷ α' ⊗≫
        s.inv ▷ F ▷ α' ⊗≫ S ◁ A.hom ⊗≫ 𝟙 ((S ≫ 𝟙 a ≫ α) ≫ G) =
      𝟙 (F ≫ α' ≫ T' ≫ 𝟙 b') ⊗≫ A.hom ▷ T' ⊗≫ α ◁ G ◁ t'.hom ⊗≫ α ◁ t.inv ▷ G ⊗≫
        α ◁ t.hom ▷ G ⊗≫ s.inv ▷ α ▷ G ⊗≫ 𝟙 ((S ≫ 𝟙 a ≫ α) ≫ G) := by
  calc _ = 𝟙 (F ≫ α' ≫ T' ≫ 𝟙 b') ⊗≫ F ◁ α' ◁ t'.hom ⊗≫
          (F ◁ (s'.inv ≫ s'.hom) ▷ α') ⊗≫ (s.inv ▷ (F ≫ α') ≫ S ◁ A.hom) ⊗≫
            𝟙 ((S ≫ 𝟙 a ≫ α) ≫ G) := by bicategory
    _ = 𝟙 (F ≫ α' ≫ T' ≫ 𝟙 b') ⊗≫ F ◁ α' ◁ t'.hom ⊗≫
          (F ◁ 𝟙 (𝟙 a') ▷ α') ⊗≫ (𝟙 a ◁ A.hom ≫ s.inv ▷ (α ≫ G)) ⊗≫
            𝟙 ((S ≫ 𝟙 a ≫ α) ≫ G) := by rw [s'.inv_hom_id, ← whisker_exchange]
    _ = 𝟙 (F ≫ α' ≫ T' ≫ 𝟙 b') ⊗≫ ((F ≫ α') ◁ t'.hom ≫ A.hom ▷ 𝟙 b') ⊗≫
          α ◁ 𝟙 (𝟙 b) ▷ G ⊗≫ s.inv ▷ α ▷ G ⊗≫ 𝟙 ((S ≫ 𝟙 a ≫ α) ≫ G) := by bicategory
    _ = 𝟙 (F ≫ α' ≫ T' ≫ 𝟙 b') ⊗≫ (A.hom ▷ T' ≫ (α ≫ G) ◁ t'.hom) ⊗≫
          α ◁ (t.inv ≫ t.hom) ▷ G ⊗≫ s.inv ▷ α ▷ G ⊗≫ 𝟙 ((S ≫ 𝟙 a ≫ α) ≫ G) := by
        rw [t.inv_hom_id, whisker_exchange]
    _ = _ := by bicategory

/-- A 2-cell `A` is unchanged by inserting a 1-morphism isomorphic to an identity and removing
it again. -/
theorem insert_remove {a b : B} {F G : a ⟶ b} (A : F ⟶ G) {T : a ⟶ a} (t : T ≅ 𝟙 a) :
    𝟙 F ⊗≫ t.inv ▷ F ⊗≫ T ◁ A ⊗≫ t.hom ▷ G ⊗≫ 𝟙 G = A := by
  calc _ = 𝟙 F ⊗≫ (t.inv ▷ F ≫ T ◁ A) ⊗≫ t.hom ▷ G ⊗≫ 𝟙 G := by bicategory
    _ = 𝟙 F ⊗≫ 𝟙 a ◁ A ⊗≫ (t.inv ≫ t.hom) ▷ G ⊗≫ 𝟙 G := by rw [← whisker_exchange]; bicategory
    _ = A := by rw [t.inv_hom_id]; bicategory

/-- A 2-cell `A` is unchanged by inserting on the right a 1-morphism isomorphic to an identity
and removing it again. -/
theorem insert_remove_right {a b : B} {F G : a ⟶ b} (A : F ⟶ G) {T : b ⟶ b} (t : T ≅ 𝟙 b) :
    𝟙 F ⊗≫ F ◁ t.inv ⊗≫ A ▷ T ⊗≫ G ◁ t.hom ⊗≫ 𝟙 G = A := by
  calc _ = 𝟙 F ⊗≫ (F ◁ t.inv ≫ A ▷ T) ⊗≫ G ◁ t.hom ⊗≫ 𝟙 G := by bicategory
    _ = 𝟙 F ⊗≫ A ▷ 𝟙 b ⊗≫ G ◁ (t.inv ≫ t.hom) ⊗≫ 𝟙 G := by rw [whisker_exchange]; bicategory
    _ = A := by rw [t.inv_hom_id]; bicategory

variable {a b c : B}

/-- Two endomorphisms isomorphic to the identity compose to one. -/
abbrev pairIso {P Q : a ⟶ a} (p : P ≅ 𝟙 a) (q : Q ≅ 𝟙 a) : P ≫ Q ≅ 𝟙 a :=
  whiskerRightIso p Q ≪≫ λ_ Q ≪≫ q

/-- An endomorphism isomorphic to the identity at the target slides to one at the source. -/
abbrev slide (A : a ⟶ b) {P : b ⟶ b} {P' : a ⟶ a} (p : P ≅ 𝟙 b) (p' : P' ≅ 𝟙 a) :
    A ≫ P ≅ P' ≫ A :=
  whiskerLeftIso A p ≪≫ ρ_ A ≪≫ (λ_ A).symm ≪≫ whiskerRightIso p'.symm A

/-- Sliding through a composite is sliding through each factor. -/
theorem slide_comp (A : a ⟶ b) (A' : b ⟶ c) {P : c ⟶ c} {P' : b ⟶ b} {P'' : a ⟶ a}
    (p : P ≅ 𝟙 c) (p' : P' ≅ 𝟙 b) (p'' : P'' ≅ 𝟙 a) :
    (slide (A ≫ A') p p'').hom =
      𝟙 _ ⊗≫ A ◁ (slide A' p p').hom ⊗≫ (slide A p' p'').hom ▷ A' ⊗≫ 𝟙 _ := by
  symm
  calc _ = 𝟙 _ ⊗≫ A ◁ A' ◁ p.hom ⊗≫ A ◁ (p'.inv ≫ p'.hom) ▷ A' ⊗≫
        p''.inv ▷ (A ≫ A') ⊗≫ 𝟙 _ := by
        dsimp only [slide, Iso.trans, Iso.symm, Bicategory.whiskerLeftIso,
          Bicategory.whiskerRightIso]
        bicategory
    _ = _ := by
        rw [p'.inv_hom_id]
        dsimp only [slide, Iso.trans, Iso.symm, Bicategory.whiskerLeftIso,
          Bicategory.whiskerRightIso]
        bicategory

/-- Sliding a composite of two is sliding each in turn. -/
theorem slide_pairIso (A : a ⟶ b) {P Q : b ⟶ b} {P' Q' : a ⟶ a} (p : P ≅ 𝟙 b) (q : Q ≅ 𝟙 b)
    (p' : P' ≅ 𝟙 a) (q' : Q' ≅ 𝟙 a) :
    (slide A (pairIso p q) (pairIso p' q')).hom =
      𝟙 _ ⊗≫ (slide A p p').hom ▷ Q ⊗≫ P' ◁ (slide A q q').hom ⊗≫ 𝟙 _ := by
  symm
  calc _ = 𝟙 _ ⊗≫ A ◁ p.hom ▷ Q ⊗≫ (p'.inv ▷ (A ≫ Q) ≫ P' ◁ (A ◁ q.hom)) ⊗≫
        P' ◁ q'.inv ▷ A ⊗≫ 𝟙 _ := by
        dsimp only [slide, Iso.trans, Iso.symm, Bicategory.whiskerLeftIso,
          Bicategory.whiskerRightIso]
        bicategory
    _ = 𝟙 _ ⊗≫ A ◁ p.hom ▷ Q ⊗≫ A ◁ q.hom ⊗≫
        ((p'.inv ▷ 𝟙 a ≫ P' ◁ q'.inv) ▷ A) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by
        rw [← whisker_exchange]
        dsimp only [slide, pairIso, Iso.trans, Iso.symm, Bicategory.whiskerLeftIso,
          Bicategory.whiskerRightIso]
        bicategory

/-- Sliding is natural in the 1-morphism slid through. -/
theorem slide_natural {A A' : a ⟶ b} (η : A ⟶ A') {P : b ⟶ b} {P' : a ⟶ a} (p : P ≅ 𝟙 b)
    (p' : P' ≅ 𝟙 a) : η ▷ P ≫ (slide A' p p').hom = (slide A p p').hom ≫ P' ◁ η := by
  calc _ = 𝟙 _ ⊗≫ (η ▷ P ≫ A' ◁ p.hom) ⊗≫ p'.inv ▷ A' ⊗≫ 𝟙 _ := by
        dsimp only [slide, Iso.trans, Iso.symm, Bicategory.whiskerLeftIso,
          Bicategory.whiskerRightIso]
        bicategory
    _ = 𝟙 _ ⊗≫ A ◁ p.hom ⊗≫ (𝟙 a ◁ η ≫ p'.inv ▷ A') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by
        rw [whisker_exchange]
        dsimp only [slide, Iso.trans, Iso.symm, Bicategory.whiskerLeftIso,
          Bicategory.whiskerRightIso]
        bicategory

variable {d : B}

/-- Sliding two 1-morphisms through a composite of two, one factor at a time. -/
theorem slide_comp_pairIso (A : a ⟶ b) (A' : b ⟶ c) {P Q : c ⟶ c} {P' Q' : b ⟶ b}
    {P'' Q'' : a ⟶ a} (p : P ≅ 𝟙 c) (q : Q ≅ 𝟙 c) (p' : P' ≅ 𝟙 b) (q' : Q' ≅ 𝟙 b)
    (p'' : P'' ≅ 𝟙 a) (q'' : Q'' ≅ 𝟙 a) :
    (slide (A ≫ A') (pairIso p q) (pairIso p'' q'')).hom =
      𝟙 _ ⊗≫ A ◁ (slide A' p p').hom ▷ Q ⊗≫ A ◁ P' ◁ (slide A' q q').hom ⊗≫
        (slide A p' p'').hom ▷ (Q' ≫ A') ⊗≫ P'' ◁ (slide A q' q'').hom ▷ A' ⊗≫ 𝟙 _ := by
  rw [slide_pairIso, slide_comp A A' p p' p'', slide_comp A A' q q' q'']
  generalize (slide A' p p').hom = X
  generalize (slide A' q q').hom = Y
  generalize (slide A p' p'').hom = Z
  generalize (slide A q' q'').hom = W
  calc _ = 𝟙 _ ⊗≫ A ◁ X ▷ Q ⊗≫ (Z ▷ (A' ≫ Q) ≫ (P'' ≫ A) ◁ Y) ⊗≫ P'' ◁ W ▷ A' ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ A ◁ X ▷ Q ⊗≫ ((A ≫ P') ◁ Y ≫ Z ▷ (Q' ≫ A')) ⊗≫ P'' ◁ W ▷ A' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by bicategory

/-- Sliding two 1-morphisms through a composite of three, one factor at a time. -/
theorem slide_comp₃_pairIso (u : a ⟶ b) (v : b ⟶ c) (w : c ⟶ d) {P Q : d ⟶ d} {R R' : c ⟶ c}
    {S S' : b ⟶ b} {T T' : a ⟶ a} (p : P ≅ 𝟙 d) (q : Q ≅ 𝟙 d) (r : R ≅ 𝟙 c) (r' : R' ≅ 𝟙 c)
    (s : S ≅ 𝟙 b) (s' : S' ≅ 𝟙 b) (t : T ≅ 𝟙 a) (t' : T' ≅ 𝟙 a) :
    (slide (u ≫ v ≫ w) (pairIso p q) (pairIso t t')).hom =
      𝟙 _ ⊗≫ u ◁ v ◁ (slide w p r).hom ▷ Q ⊗≫ u ◁ v ◁ R ◁ (slide w q r').hom ⊗≫
        u ◁ (slide v r s).hom ▷ (R' ≫ w) ⊗≫ u ◁ S ◁ (slide v r' s').hom ▷ w ⊗≫
          (slide u s t).hom ▷ (S' ≫ v ≫ w) ⊗≫ T ◁ (slide u s' t').hom ▷ (v ≫ w) ⊗≫ 𝟙 _ := by
  rw [slide_comp u (v ≫ w) (pairIso p q) (pairIso s s') (pairIso t t'),
    slide_comp_pairIso v w p q r r' s s', slide_pairIso]
  generalize (slide w p r).hom = X
  generalize (slide w q r').hom = Y
  generalize (slide v r s).hom = X'
  generalize (slide v r' s').hom = Y'
  generalize (slide u s t).hom = Z
  generalize (slide u s' t').hom = W
  bicategory

/-- Sliding two 1-morphisms along the two paths around a 2-cell gives the same result. -/
theorem slide_around {m : B} (u : a ⟶ b) (v : b ⟶ c) (w : c ⟶ d) (A : a ⟶ m) (A' : m ⟶ d)
    (η : u ≫ v ≫ w ⟶ A ≫ A') {P Q : d ⟶ d} {P' Q' : m ⟶ m} {R R' : c ⟶ c} {S S' : b ⟶ b}
    {T T' : a ⟶ a} (p : P ≅ 𝟙 d) (q : Q ≅ 𝟙 d) (p' : P' ≅ 𝟙 m) (q' : Q' ≅ 𝟙 m) (r : R ≅ 𝟙 c)
    (r' : R' ≅ 𝟙 c) (s : S ≅ 𝟙 b) (s' : S' ≅ 𝟙 b) (t : T ≅ 𝟙 a) (t' : T' ≅ 𝟙 a) :
    𝟙 (u ≫ v ≫ w ≫ P ≫ Q) ⊗≫ η ▷ (P ≫ Q) ⊗≫ A ◁ (slide A' p p').hom ▷ Q ⊗≫
        A ◁ P' ◁ (slide A' q q').hom ⊗≫ (slide A p' t).hom ▷ (Q' ≫ A') ⊗≫
          T ◁ (slide A q' t').hom ▷ A' ⊗≫ 𝟙 (T ≫ T' ≫ A ≫ A') =
      𝟙 (u ≫ v ≫ w ≫ P ≫ Q) ⊗≫ u ◁ v ◁ (slide w p r).hom ▷ Q ⊗≫
        u ◁ v ◁ R ◁ (slide w q r').hom ⊗≫ u ◁ (slide v r s).hom ▷ (R' ≫ w) ⊗≫
          u ◁ S ◁ (slide v r' s').hom ▷ w ⊗≫ (slide u s t).hom ▷ (S' ≫ v ≫ w) ⊗≫
            T ◁ (slide u s' t').hom ▷ (v ≫ w) ⊗≫ T ◁ T' ◁ η ⊗≫ 𝟙 (T ≫ T' ≫ A ≫ A') := by
  calc _ = 𝟙 _ ⊗≫ η ▷ (P ≫ Q) ⊗≫ (slide (A ≫ A') (pairIso p q) (pairIso t t')).hom ⊗≫ 𝟙 _ := by
        rw [slide_comp_pairIso A A' p q p' q' t t']
        generalize (slide A' p p').hom = X
        generalize (slide A' q q').hom = Y
        generalize (slide A p' t).hom = Z
        generalize (slide A q' t').hom = W
        bicategory
    _ = 𝟙 _ ⊗≫ (η ▷ (P ≫ Q) ≫ (slide (A ≫ A') (pairIso p q) (pairIso t t')).hom) ⊗≫ 𝟙 _ := by
        generalize (slide (A ≫ A') (pairIso p q) (pairIso t t')).hom = X
        bicategory
    _ = 𝟙 _ ⊗≫ ((slide (u ≫ v ≫ w) (pairIso p q) (pairIso t t')).hom ≫ (T ≫ T') ◁ η) ⊗≫
        𝟙 _ := by rw [slide_natural]
    _ = _ := by
        rw [slide_comp₃_pairIso u v w p q r r' s s' t t']
        generalize (slide w p r).hom = X
        generalize (slide w q r').hom = Y
        generalize (slide v r s).hom = X'
        generalize (slide v r' s').hom = Y'
        generalize (slide u s t).hom = Z
        generalize (slide u s' t').hom = W
        bicategory

/-- Sliding one 1-morphism along the two paths around an invertible 2-cell between composites of
three gives the same result. -/
theorem slide_around_iso {b' c' : B} (u : a ⟶ b) (v : b ⟶ c) (w : c ⟶ d) (u' : a ⟶ b')
    (v' : b' ⟶ c') (w' : c' ⟶ d) (η : u ≫ v ≫ w ≅ u' ≫ v' ≫ w') {P : d ⟶ d} {R : c ⟶ c}
    {S : b ⟶ b} {R' : c' ⟶ c'} {S' : b' ⟶ b'} {T : a ⟶ a} (p : P ≅ 𝟙 d) (r : R ≅ 𝟙 c)
    (s : S ≅ 𝟙 b) (r' : R' ≅ 𝟙 c') (s' : S' ≅ 𝟙 b') (t : T ≅ 𝟙 a) :
    𝟙 (u ≫ v ≫ w ≫ P) ⊗≫ u ◁ v ◁ (slide w p r).hom ⊗≫ u ◁ (slide v r s).hom ▷ w ⊗≫
        (slide u s t).hom ▷ (v ≫ w) ⊗≫ 𝟙 (T ≫ u ≫ v ≫ w) =
      𝟙 (u ≫ v ≫ w ≫ P) ⊗≫ η.hom ▷ P ⊗≫ u' ◁ v' ◁ (slide w' p r').hom ⊗≫
        u' ◁ (slide v' r' s').hom ▷ w' ⊗≫ (slide u' s' t).hom ▷ (v' ≫ w') ⊗≫ T ◁ η.inv ⊗≫
          𝟙 (T ≫ u ≫ v ≫ w) := by
  calc _ = 𝟙 _ ⊗≫ (slide (u ≫ v ≫ w) p t).hom ⊗≫ 𝟙 _ := by
        rw [slide_comp u (v ≫ w) p s t, slide_comp v w p r s]
        generalize (slide w p r).hom = X
        generalize (slide v r s).hom = Y
        generalize (slide u s t).hom = Z
        bicategory
    _ = 𝟙 _ ⊗≫ (η.hom ▷ P ≫ (slide (u' ≫ v' ≫ w') p t).hom) ⊗≫ T ◁ η.inv ⊗≫ 𝟙 _ := by
        rw [slide_natural η.hom p t]
        generalize (slide (u ≫ v ≫ w) p t).hom = X
        calc _ = 𝟙 _ ⊗≫ X ⊗≫ T ◁ (η.hom ≫ η.inv) ⊗≫ 𝟙 _ := by rw [η.hom_inv_id]; bicategory
          _ = _ := by bicategory
    _ = _ := by
        rw [slide_comp u' (v' ≫ w') p s' t, slide_comp v' w' p r' s']
        generalize (slide w' p r').hom = X
        generalize (slide v' r' s').hom = Y
        generalize (slide u' s' t).hom = Z
        bicategory

/-- The inverse of a slide, conjugated by an equivalence, slides through the inverse
equivalence. -/
theorem slide_inv (e : a ≌ b) {P : b ⟶ b} {P' : a ⟶ a} (p : P ≅ 𝟙 b) (p' : P' ≅ 𝟙 a) :
    𝟙 (e.inv ≫ P') ⊗≫ e.inv ◁ P' ◁ e.unit.hom ⊗≫ e.inv ◁ (slide e.hom p p').inv ▷ e.inv ⊗≫
        e.counit.hom ▷ (P ≫ e.inv) ⊗≫ 𝟙 (P ≫ e.inv) = (slide e.inv p' p).hom := by
  calc _ = 𝟙 _ ⊗≫ e.inv ◁ (P' ◁ e.unit.hom ≫ p'.hom ▷ (e.hom ≫ e.inv)) ⊗≫
        ((e.inv ≫ e.hom) ◁ (p.inv ▷ e.inv) ≫ e.counit.hom ▷ (P ≫ e.inv)) ⊗≫ 𝟙 _ := by
        dsimp only [slide, Iso.trans, Iso.symm, Bicategory.whiskerLeftIso,
          Bicategory.whiskerRightIso]
        bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ (p'.hom ▷ 𝟙 a ≫ 𝟙 a ◁ e.unit.hom) ⊗≫
        (e.counit.hom ▷ (𝟙 b ≫ e.inv) ≫ 𝟙 b ◁ (p.inv ▷ e.inv)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, whisker_exchange]
    _ = 𝟙 _ ⊗≫ e.inv ◁ p'.hom ⊗≫ rightZigzag e.unit.hom e.counit.hom ⊗≫ p.inv ▷ e.inv ⊗≫
        𝟙 _ := by bicategory
    _ = _ := by
        rw [e.right_triangle_hom]
        dsimp only [slide, Iso.trans, Iso.symm, Bicategory.whiskerLeftIso,
          Bicategory.whiskerRightIso]
        bicategory

/-- Inserting two 1-morphisms, sliding them back and removing them does nothing. -/
theorem insert_slide_remove (u : a ⟶ b) (v : b ⟶ c) (w : c ⟶ d) {R R' : c ⟶ c} {S S' : b ⟶ b}
    (r : R ≅ 𝟙 c) (r' : R' ≅ 𝟙 c) (s : S ≅ 𝟙 b) (s' : S' ≅ 𝟙 b) :
    𝟙 (u ≫ v ≫ w) ⊗≫ u ◁ v ◁ (pairIso r r').inv ▷ w ⊗≫
        u ◁ (slide v r s).hom ▷ (R' ≫ w) ⊗≫ u ◁ S ◁ (slide v r' s').hom ▷ w ⊗≫
          u ◁ (pairIso s s').hom ▷ (v ≫ w) ⊗≫ 𝟙 (u ≫ v ≫ w) = 𝟙 (u ≫ v ≫ w) := by
  calc _ = 𝟙 _ ⊗≫ u ◁ v ◁ (pairIso r r').inv ▷ w ⊗≫
        u ◁ (slide v (pairIso r r') (pairIso s s')).hom ▷ w ⊗≫
          u ◁ (pairIso s s').hom ▷ (v ≫ w) ⊗≫ 𝟙 _ := by
        rw [slide_pairIso]
        generalize (slide v r s).hom = X
        generalize (slide v r' s').hom = Y
        generalize (pairIso r r').inv = P
        generalize (pairIso s s').hom = Q
        bicategory
    _ = 𝟙 _ ⊗≫ u ◁ v ◁ ((pairIso r r').inv ≫ (pairIso r r').hom) ▷ w ⊗≫
        u ◁ ((pairIso s s').inv ≫ (pairIso s s').hom) ▷ (v ≫ w) ⊗≫ 𝟙 _ := by
        dsimp only [slide, pairIso, Iso.trans, Iso.symm, Bicategory.whiskerLeftIso,
          Bicategory.whiskerRightIso]
        bicategory
    _ = _ := by rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory

variable {C : Type u₂} [Bicategory.{w₂, v₂} C] (F : B ⥤ᵖ C)

/-- The image of an endomorphism isomorphic to the identity. -/
abbrev mapIdIso {P : a ⟶ a} (p : P ≅ 𝟙 a) : F.map P ≅ 𝟙 (F.obj a) :=
  F.map₂Iso p ≪≫ F.mapId a

/-- A pseudofunctor respects sliding. -/
theorem map_slide (A : a ⟶ b) {P : b ⟶ b} {P' : a ⟶ a} (p : P ≅ 𝟙 b) (p' : P' ≅ 𝟙 a) :
    (F.mapComp A P).inv ≫ F.map₂ (slide A p p').hom ≫ (F.mapComp P' A).hom =
      (slide (F.map A) (mapIdIso F p) (mapIdIso F p')).hom := by
  have h : F.map₂Iso (λ_ A) = F.mapComp (𝟙 a) A ≪≫ whiskerRightIso (F.mapId a) _ ≪≫ λ_ _ :=
    Iso.ext (F.map₂_left_unitor A)
  have h' : F.map₂ (λ_ A).inv = (λ_ _).inv ≫ (F.mapId a).inv ▷ _ ≫ (F.mapComp (𝟙 a) A).inv :=
    (congrArg Iso.inv h).trans (by simp)
  simp [slide, mapIdIso, whiskerLeftIso, whiskerRightIso, h']

/-- Sliding a composite of two, with the factors of the result bracketed to the right. -/
theorem slide_pairIso_assoc (A : a ⟶ b) {P Q : b ⟶ b} {P' Q' : a ⟶ a} (p : P ≅ 𝟙 b) (q : Q ≅ 𝟙 b)
    (p' : P' ≅ 𝟙 a) (q' : Q' ≅ 𝟙 a) :
    (slide A (pairIso p q) (pairIso p' q')).hom ≫ (α_ P' Q' A).hom =
      (α_ A P Q).inv ≫ (slide A p p').hom ▷ Q ≫ (α_ P' A Q).hom ≫ P' ◁ (slide A q q').hom := by
  rw [slide_pairIso]
  generalize (slide A p p').hom = X
  generalize (slide A q q').hom = Y
  bicategory

/-- A pseudofunctor respects sliding a composite of two. -/
theorem map_slide_pairIso (A : a ⟶ b) {P Q : b ⟶ b} {P' Q' : a ⟶ a} (p : P ≅ 𝟙 b)
    (q : Q ≅ 𝟙 b) (p' : P' ≅ 𝟙 a) (q' : Q' ≅ 𝟙 a) :
    F.map A ◁ (F.mapComp P Q).inv ≫ (F.mapComp A (P ≫ Q)).inv ≫
        F.map₂ ((slide A (pairIso p q) (pairIso p' q')).hom ≫ (α_ P' Q' A).hom) ≫
          (F.mapComp P' (Q' ≫ A)).hom ≫ F.map P' ◁ (F.mapComp Q' A).hom =
      (α_ _ _ _).inv ≫ (slide (F.map A) (mapIdIso F p) (mapIdIso F p')).hom ▷ F.map Q ≫
        (α_ _ _ _).hom ≫ F.map P' ◁ (slide (F.map A) (mapIdIso F q) (mapIdIso F q')).hom := by
  rw [← map_slide F A p p', ← map_slide F A q q', slide_pairIso_assoc]
  rw [F.map₂_comp, F.map₂_comp, F.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right,
    F.map₂_associator]
  simp
  rw [← Category.assoc (F.map A ◁ _), F.mapComp_assoc_right_inv A P Q]
  simp only [Category.assoc]
  rw [← Category.assoc (F.map₂ (α_ A P Q).hom), ← F.map₂_comp, Iso.hom_inv_id, F.map₂_id]
  simp

/-- The image of a pair of endomorphisms isomorphic to identities. -/
theorem map_pairIso {P Q : a ⟶ a} (p : P ≅ 𝟙 a) (q : Q ≅ 𝟙 a) :
    (F.mapComp P Q).symm ≪≫ mapIdIso F (pairIso p q) =
      pairIso (mapIdIso F p) (mapIdIso F q) := by
  refine Iso.ext ?_
  change (F.mapComp P Q).inv ≫ F.map₂ (p.hom ▷ Q ≫ (λ_ Q).hom ≫ q.hom) ≫ (F.mapId a).hom =
    (F.map₂ p.hom ≫ (F.mapId a).hom) ▷ F.map Q ≫ (λ_ _).hom ≫ F.map₂ q.hom ≫ (F.mapId a).hom
  simp

/-- A pseudofunctor respects inserting a pair of 1-morphisms. -/
theorem map_insert (A : a ⟶ b) {P Q : a ⟶ a} (p : P ≅ 𝟙 a) (q : Q ≅ 𝟙 a) :
    F.map₂ ((λ_ A).inv ≫ (pairIso p q).inv ▷ A ≫ (α_ P Q A).hom) ≫
        (F.mapComp P (Q ≫ A)).hom ≫ F.map P ◁ (F.mapComp Q A).hom =
      (λ_ _).inv ≫ (pairIso (mapIdIso F p) (mapIdIso F q)).inv ▷ F.map A ≫ (α_ _ _ _).hom := by
  have h : F.map₂Iso (λ_ A) = F.mapComp (𝟙 a) A ≪≫ whiskerRightIso (F.mapId a) _ ≪≫ λ_ _ :=
    Iso.ext (F.map₂_left_unitor A)
  have h' : F.map₂ (λ_ A).inv = (λ_ _).inv ≫ (F.mapId a).inv ▷ _ ≫ (F.mapComp (𝟙 a) A).inv :=
    (congrArg Iso.inv h).trans (by simp)
  rw [← map_pairIso F p q]
  change _ = (λ_ _).inv ≫ (((F.mapId a).inv ≫ F.map₂ (pairIso p q).inv) ≫
    (F.mapComp P Q).hom) ▷ F.map A ≫ (α_ _ _ _).hom
  generalize (pairIso p q).inv = e
  rw [F.map₂_comp, F.map₂_comp, F.map₂_whisker_right, F.map₂_associator, h']
  simp [-Pseudofunctor.map₂_associator]

/-- A pseudofunctor respects removing a pair of 1-morphisms. -/
theorem map_remove (A : a ⟶ b) {P Q : b ⟶ b} (p : P ≅ 𝟙 b) (q : Q ≅ 𝟙 b) :
    F.map A ◁ (F.mapComp P Q).inv ≫ (F.mapComp A (P ≫ Q)).inv ≫
        F.map₂ (A ◁ (pairIso p q).hom ≫ (ρ_ A).hom) =
      F.map A ◁ (pairIso (mapIdIso F p) (mapIdIso F q)).hom ≫ (ρ_ _).hom := by
  rw [← map_pairIso F p q]
  change _ = F.map A ◁ ((F.mapComp P Q).inv ≫ F.map₂ (pairIso p q).hom ≫ (F.mapId b).hom) ≫ _
  generalize (pairIso p q).hom = e
  simp

end Canon.IdentitySlide
