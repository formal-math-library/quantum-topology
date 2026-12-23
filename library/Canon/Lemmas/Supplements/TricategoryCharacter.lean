/-
Characters of a tricategory.
-/
import Canon.Lemmas.FurtherNotions.BicategoryCharacter
import Canon.Lemmas.FurtherNotions.TricategoryScalar
import Canon.StatementNotions.PseudonaturalEquivalence

/-!
# Characters of a tricategory

A character of a tricategory multiplies every 2-morphism by an automorphism, like the homogeneous
objects of a graded category, in a way that is multiplicative for both compositions. The axioms of a
tricategory still hold when the naturality of the associator is multiplied by the character of the
first of three 2-morphisms, and the naturality of the right unitor by the character.

## Main definitions

* `Supplements.TricategoryCharacter.twist`: a transformation times a character of its source.
* `Supplements.TricategoryCharacter.Characters`: the characters of a tricategory.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ w v u u₀

open CategoryTheory Bicategory AlgebraicTricategory
open FurtherNotions.BicategoryCharacter FurtherNotions.TricategoryScalar
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Supplements.TricategoryCharacter

/-! ### Characters of the source of a transformation -/

section Source

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- A character of the first factor of a product of bicategories. -/
def first (s : Character A) : Character (A × B) where
  app f := Iso.prod (s.app f.1) (Iso.refl f.2)
  naturality η := Prod.ext (s.naturality η.1) ((Category.id_comp _).trans (Category.comp_id _).symm)
  app_id X := Prod.ext (s.app_id X.1) rfl
  app_comp f g := Prod.ext (s.app_comp f.1 g.1) (by simp)

variable {F G : A ⥤ᵖ B}

/-- **A transformation times a character of its source** is a transformation with the same
components. -/
def twist (s : Character A) (t : F ⟶ G) : F ⟶ G where
  app := t.app
  naturality {X Y} f := whiskerRightIso (F.map₂Iso (s.app f)) (t.app Y) ≪≫ t.naturality f
  naturality_naturality {X Y f g} η := by
    have h : F.map₂ η ▷ t.app Y ≫ F.map₂ (s.app g).hom ▷ t.app Y =
        F.map₂ (s.app f).hom ▷ t.app Y ≫ F.map₂ η ▷ t.app Y := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, ← F.map₂_comp, ← F.map₂_comp, s.naturality]
    rw [Iso.trans_hom, Iso.trans_hom, whiskerRightIso_hom, whiskerRightIso_hom,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_hom, reassoc_of% h, t.naturality_naturality,
      Category.assoc]
  naturality_id X := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, s.app_id, F.map₂_id,
      id_whiskerRight, Category.id_comp, Pseudofunctor.StrongTrans.naturality_id]
  naturality_comp {X Y Z} f g := by
    have h : F.map₂ (s.app (f ≫ g)).hom ▷ t.app Z ≫ (F.mapComp f g).hom ▷ t.app Z =
        (F.mapComp f g).hom ▷ t.app Z ≫ F.map₂ (s.app f).hom ▷ F.map g ▷ t.app Z ≫
          (F.map f ◁ F.map₂ (s.app g).hom) ▷ t.app Z := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight, s.app_comp, F.map₂_comp,
        F.map₂_whisker_right, F.map₂_whisker_left]
      simp
    simp only [Iso.trans_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc,
      reassoc_of% h, Pseudofunctor.StrongTrans.naturality_comp, comp_whiskerRight,
      Bicategory.whiskerLeft_comp, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
      whisker_assoc, associator_naturality_left_assoc, Iso.inv_hom_id_assoc]

end Source

/-! ### Squares -/

section Squares

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {a b c a' b' c' : A} {u : a ⟶ a'} {v : b ⟶ b'}
  {w : c ⟶ c'} {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'}

/-- A square times an automorphism of its first side. -/
def times (e : u ≅ u) (n : u ≫ x' ≅ x ≫ v) : u ≫ x' ≅ x ≫ v :=
  whiskerRightIso e x' ≪≫ n

/-- The automorphism `e` of the first side of a square is moved to the last side. -/
def Passes (n : u ≫ x' ≅ x ≫ v) (e : u ≅ u) (e' : v ≅ v) : Prop :=
  e.hom ▷ x' ≫ n.hom = n.hom ≫ x ◁ e'.hom

theorem passes_idNat {f : a ⟶ b} (e : f ≅ f) : Passes (idNat f) e e := by
  simp only [Passes, idNat, Iso.trans_hom, Iso.symm_hom, Category.assoc, id_whiskerLeft,
    rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

theorem times_refl (n : u ≫ x' ≅ x ≫ v) : times (Iso.refl u) n = n :=
  Iso.ext (by simp only [times, Iso.trans_hom, whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight,
    Category.id_comp])

theorem pasteNat_times {n : u ≫ x' ≅ x ≫ v} {m : v ≫ y' ≅ y ≫ w} {e e₁ : u ≅ u} {e' : v ≅ v}
    (h : Passes n e₁ e') : pasteNat (times e n) (times e' m) = times (e ≪≫ e₁) (pasteNat n m) := by
  have h₁ := congrArg (· ▷ y') h
  simp only [comp_whiskerRight, whisker_assoc] at h₁
  refine Iso.ext ?_
  simp only [times, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc, comp_whiskerRight, Bicategory.whiskerLeft_comp,
    associator_inv_naturality_left_assoc, reassoc_of% h₁, Iso.inv_hom_id_assoc]

theorem pasteNat_times_left (e : u ≅ u) (n : u ≫ x' ≅ x ≫ v) (m : v ≫ y' ≅ y ≫ w) :
    pasteNat (times e n) m = times e (pasteNat n m) := by
  have h : Passes n (Iso.refl u) (Iso.refl v) := by simp [Passes]
  conv_lhs => rw [← times_refl m, pasteNat_times h, Iso.trans_refl]

/-- The law of a modification still holds when both squares are multiplied by an automorphism. -/
theorem times_law {z z' : a ⟶ b} {t t' : a' ⟶ b'} {m : z ≅ z'} {m' : t ≅ t'} {n : u ≫ t ≅ z ≫ v}
    {n' : u ≫ t' ≅ z' ≫ v} (h : u ◁ m'.hom ≫ n'.hom = n.hom ≫ m.hom ▷ v) (e : u ≅ u) :
    u ◁ m'.hom ≫ (times e n').hom = (times e n).hom ≫ m.hom ▷ v := by
  simp only [times, Iso.trans_hom, whiskerRightIso_hom, Category.assoc, ← h, whisker_exchange_assoc]

end Squares

/-! ### Composition -/

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}

section Composition

variable {a b c : Obj} {p q p' q' : Hom a b} {r s r' s' : Hom b c} {u : p ⟶ p'} {u' : q ⟶ q'}
  {x : p ⟶ q} {x' : p' ⟶ q'} {v : r ⟶ r'} {v' : s ⟶ s'} {y : r ⟶ s} {y' : r' ⟶ s'}

theorem compHomIso_refl (x : p ⟶ q) (y : r ⟶ s) :
    compHomIso comp (Iso.refl x) (Iso.refl y) = Iso.refl (compHom comp x y) :=
  Iso.ext ((comp a b c).map₂_id _)

theorem whiskerRight_compTensorator (e : u ≅ u) (e' : v ≅ v) :
    (compHomIso comp e e').hom ▷ compHom comp x' y' ≫ (compTensorator comp u x' v y').hom =
      (compTensorator comp u x' v y').hom ≫
        (compHomIso comp (whiskerRightIso e x') (whiskerRightIso e' y')).hom := by
  have := (comp a b c).map₂_whisker_right (e.hom ×ₘ e'.hom : (u ×ₘ v) ⟶ (u ×ₘ v)) (x' ×ₘ y')
  change _ = _ ≫ (comp a b c).map₂ ((e.hom ×ₘ e'.hom : (u ×ₘ v) ⟶ (u ×ₘ v)) ▷ (x' ×ₘ y'))
  rw [this]
  simp [compTensorator, compHomIso]

theorem whiskerLeft_compTensorator (e : u' ≅ u') (e' : v' ≅ v') :
    (compHomIso comp (whiskerLeftIso x e) (whiskerLeftIso y e')).hom ≫
        (compTensorator comp x u' y v').inv =
      (compTensorator comp x u' y v').inv ≫ compHom comp x y ◁ (compHomIso comp e e').hom := by
  have := (comp a b c).map₂_whisker_left (x ×ₘ y) (e.hom ×ₘ e'.hom : (u' ×ₘ v') ⟶ (u' ×ₘ v'))
  change (comp a b c).map₂ ((x ×ₘ y) ◁ (e.hom ×ₘ e'.hom : (u' ×ₘ v') ⟶ (u' ×ₘ v'))) ≫ _ = _
  rw [this]
  simp [compTensorator, compHomIso]

theorem compNat_times (e : u ≅ u) (σ : u ≫ x' ≅ x ≫ u') (e' : v ≅ v) (τ : v ≫ y' ≅ y ≫ v') :
    compNat comp (times e σ) (times e' τ) = times (compHomIso comp e e') (compNat comp σ τ) := by
  refine Iso.ext ?_
  simp only [compNat, times, compHomIso_trans, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [← reassoc_of% whiskerRight_compTensorator (comp := comp) (x' := x') (y' := y') e e']

theorem compNat_times_left (e : u ≅ u) (σ : u ≫ x' ≅ x ≫ u') (τ : v ≫ y' ≅ y ≫ v') :
    compNat comp (times e σ) τ = times (compHomIso comp e (Iso.refl v)) (compNat comp σ τ) := by
  rw [← compNat_times, times_refl]

theorem compNat_times_right (σ : u ≫ x' ≅ x ≫ u') (e : v ≅ v) (τ : v ≫ y' ≅ y ≫ v') :
    compNat comp σ (times e τ) = times (compHomIso comp (Iso.refl u) e) (compNat comp σ τ) := by
  rw [← compNat_times, times_refl]

theorem Passes.beside {e : u ≅ u} {e' : u' ≅ u'} {σ : u ≫ x' ≅ x ≫ u'} {i : v ≅ v} {i' : v' ≅ v'}
    {τ : v ≫ y' ≅ y ≫ v'} (h : Passes σ e e') (h' : Passes τ i i') :
    Passes (compNat comp σ τ) (compHomIso comp e i) (compHomIso comp e' i') := by
  have h₁ : whiskerRightIso e x' ≪≫ σ = σ ≪≫ whiskerLeftIso x e' := Iso.ext h
  have h₂ : whiskerRightIso i y' ≪≫ τ = τ ≪≫ whiskerLeftIso y i' := Iso.ext h'
  have := congrArg Iso.hom (compHomIso_trans (comp := comp) (whiskerRightIso e x') σ
    (whiskerRightIso i y') τ)
  rw [h₁, h₂, compHomIso_trans] at this
  simp only [Iso.trans_hom] at this
  simp only [Passes, compNat, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    ← whiskerLeft_compTensorator]
  rw [reassoc_of% whiskerRight_compTensorator (comp := comp) (x' := x') (y' := y') e i,
    reassoc_of% this]

end Composition

/-! ### Four 2-morphisms side by side -/

section Four

variable {α : ∀ a b c d : Obj, assocSource comp a b c d ≌ assocTarget comp a b c d}
  {a b c d e : Obj} {A A' : Hom a b} {B B' : Hom b c} {C C' : Hom c d} {D D' : Hom d e}
  {f : A ⟶ A'} {g : B ⟶ B'}

theorem passes_assocNat {h : C ⟶ C'} (e : f ≅ f) (i : g ≅ g) (j : h ≅ h) :
    Passes (assocNat α f g h) (compHomIso comp (compHomIso comp e i) j)
      (compHomIso comp e (compHomIso comp i j)) :=
  (α a b c d).hom.naturality_naturality
    ((e.hom ×ₘ i.hom) ×ₘ j.hom : ((f ×ₘ g) ×ₘ h) ⟶ ((f ×ₘ g) ×ₘ h))

variable (h : C ⟶ C') (k : D ⟶ D') (i : f ≅ f) (j : g ≅ g)

theorem pasteNat_two :
    pasteNat (times (compHomIso comp (compHomIso comp (compHomIso comp i j) (Iso.refl h))
            (Iso.refl k)) (assocNat α (compHom comp f g) h k))
        (times (compHomIso comp (compHomIso comp i (Iso.refl g)) (Iso.refl (compHom comp h k)))
          (assocNat α f g (compHom comp h k))) =
      times (compHomIso comp (compHomIso comp (compHomIso comp (i ≪≫ i) j) (Iso.refl h))
        (Iso.refl k)) (pasteNat (assocNat α (compHom comp f g) h k)
          (assocNat α f g (compHom comp h k))) := by
  rw [← compHomIso_refl, pasteNat_times (passes_assocNat _ _ _)]
  simp only [← compHomIso_trans, Iso.trans_refl]

theorem pasteNat_three :
    pasteNat (compNat comp (times (compHomIso comp (compHomIso comp i (Iso.refl g)) (Iso.refl h))
          (assocNat α f g h)) (idNat k))
        (pasteNat (times (compHomIso comp (compHomIso comp i (Iso.refl (compHom comp g h)))
            (Iso.refl k)) (assocNat α f (compHom comp g h) k))
          (compNat comp (idNat f) (times (compHomIso comp (compHomIso comp j (Iso.refl h))
            (Iso.refl k)) (assocNat α g h k)))) =
      times (compHomIso comp (compHomIso comp (compHomIso comp (i ≪≫ i) j) (Iso.refl h))
        (Iso.refl k)) (pasteNat (compNat comp (assocNat α f g h) (idNat k))
          (pasteNat (assocNat α f (compHom comp g h) k)
            (compNat comp (idNat f) (assocNat α g h k)))) := by
  rw [compNat_times_left, compNat_times_right, pasteNat_times (passes_assocNat _ _ _),
    ← compHomIso_refl g h, ← compHomIso_trans, ← compHomIso_trans, ← compHomIso_trans,
    pasteNat_times ((passes_assocNat _ _ _).beside (passes_idNat _))]
  simp only [← compHomIso_trans, Iso.trans_refl, Iso.refl_trans]

end Four

/-! ### Characters -/

/-- The associators that pseudonatural equivalences give. -/
noncomputable abbrev associators
    {t : ∀ a b c d : Obj, assocSource comp a b c d ⟶ assocTarget comp a b c d}
    (h : ∀ a b c d : Obj, (t a b c d).IsPseudonaturalEquivalence) (a b c d : Obj) :
    assocSource comp a b c d ≌ assocTarget comp a b c d :=
  StatementNotions.equivalenceOfTrans (t a b c d) (h a b c d)

variable {id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a}

/-- The right unitors that pseudonatural equivalences give. -/
noncomputable abbrev rightUnitors {t : ∀ a b : Obj, compId comp id a b ⟶ Pseudofunctor.id (Hom a b)}
    (h : ∀ a b : Obj, (t a b).IsPseudonaturalEquivalence) (a b : Obj) :
    compId comp id a b ≌ Pseudofunctor.id (Hom a b) :=
  StatementNotions.equivalenceOfTrans (t a b) (h a b)

variable (assoc : ∀ a b c d : Obj, assocSource comp a b c d ⟶ assocTarget comp a b c d)
  (right : ∀ a b : Obj, compId comp id a b ⟶ Pseudofunctor.id (Hom a b))

/-- A **character** of a tricategory with the associator `assoc` and the right unitor `right`: a
character of the 2-morphisms between any two 1-morphisms that is multiplicative under composition
along objects, and trivial on the components of `assoc` and `right`. -/
@[ext]
structure Characters where
  /-- The character of the 2-morphisms between the 1-morphisms from `a` to `b`. -/
  on (a b : Obj) : Character (Hom a b)
  on_compHom {a b c : Obj} {f f' : Hom a b} {g g' : Hom b c} (x : f ⟶ f') (y : g ⟶ g') :
    (on a c).app (compHom comp x y) = compHomIso comp ((on a b).app x) ((on b c).app y)
  on_assoc {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d) :
    (on a d).app ((assoc a b c d).app ((f, g), h)) = Iso.refl _
  on_right {a b : Obj} (f : Hom a b) : (on a b).app ((right a b).app f) = Iso.refl _

namespace Characters

/-- The character that changes nothing. -/
def one : Characters assoc right where
  on _ _ := .one
  on_compHom x y := (compHomIso_refl x y).symm
  on_assoc _ _ _ := rfl
  on_right _ := rfl

instance : Inhabited (Characters assoc right) := ⟨one assoc right⟩

variable {assoc right} (s : Characters assoc right)

/-- The associator `assoc`, times the character of the first of three 2-morphisms. -/
def assocTrans (a b c d : Obj) : assocSource comp a b c d ⟶ assocTarget comp a b c d :=
  twist (first (first (s.on a b))) (assoc a b c d)

/-- The right unitor `right`, times the character. -/
def rightTrans (a b : Obj) : compId comp id a b ⟶ Pseudofunctor.id (Hom a b) :=
  twist (s.on a b) (right a b)

theorem on_id {a b : Obj} (f : Hom a b) : (s.on a b).app (𝟙 f) = Iso.refl _ :=
  Iso.ext ((s.on a b).app_id f)

theorem on_idHom (a : Obj) : (s.on a a).app (idHom id a) = Iso.refl _ := by
  refine Iso.ext ?_
  rw [← cancel_mono ((id a).mapId pt).hom, (s.on a a).naturality, s.on_id]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

variable {hassoc : ∀ a b c d : Obj, (assoc a b c d).IsPseudonaturalEquivalence}
  {hright : ∀ a b : Obj, (right a b).IsPseudonaturalEquivalence}

theorem assocNat_of_on_eq_refl {a b c d : Obj} {f f' : Hom a b} {g g' : Hom b c} {h h' : Hom c d}
    {x : f ⟶ f'} (hx : (s.on a b).app x = Iso.refl x) (y : g ⟶ g') (z : h ⟶ h') :
    assocNat (associators (t := s.assocTrans) hassoc) x y z =
      assocNat (associators hassoc) x y z := by
  change times (compHomIso comp (compHomIso comp ((s.on a b).app x) (Iso.refl y))
    (Iso.refl z)) _ = _
  rw [hx, compHomIso_refl, compHomIso_refl]
  exact times_refl _

theorem rNat_rightTrans {a b : Obj} {f f' : Hom a b} (x : f ⟶ f') :
    rNat (rightUnitors (t := s.rightTrans) hright) x =
      times (compHomIso comp ((s.on a b).app x) (Iso.refl (idHom id b)))
        (rNat (rightUnitors hright) x) := by
  refine Iso.ext ?_
  change (comp a b b).map₂ (((s.on a b).app x).hom ×ₘ (id b).map₂ (𝟙 (𝟙 pt)) :
    (x ×ₘ idHom id b) ⟶ (x ×ₘ idHom id b)) ▷ _ ≫ _ = _
  rw [(id b).map₂_id]
  rfl

/-! ### The laws of the modifications -/

/-- **The pentagonator is natural** for the associator times a character. -/
theorem pentagonator_naturality {a b c d e : Obj} {A A' : Hom a b} {B B' : Hom b c}
    {C C' : Hom c d} {D D' : Hom d e} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') (k : D ⟶ D')
    {p : compHom comp (assocApp (associators hassoc) A B C) (𝟙 D) ≫
          assocApp (associators hassoc) A (compObj comp B C) D ≫
          compHom comp (𝟙 A) (assocApp (associators hassoc) B C D) ≅
        assocApp (associators hassoc) (compObj comp A B) C D ≫
          assocApp (associators hassoc) A B (compObj comp C D)}
    {p' : compHom comp (assocApp (associators hassoc) A' B' C') (𝟙 D') ≫
          assocApp (associators hassoc) A' (compObj comp B' C') D' ≫
          compHom comp (𝟙 A') (assocApp (associators hassoc) B' C' D') ≅
        assocApp (associators hassoc) (compObj comp A' B') C' D' ≫
          assocApp (associators hassoc) A' B' (compObj comp C' D')}
    (H : compHom comp (compHom comp (compHom comp f g) h) k ◁ p'.hom ≫
        (pasteNat (assocNat (associators hassoc) (compHom comp f g) h k)
          (assocNat (associators hassoc) f g (compHom comp h k))).hom =
      (pasteNat (compNat comp (assocNat (associators hassoc) f g h) (idNat k))
          (pasteNat (assocNat (associators hassoc) f (compHom comp g h) k)
            (compNat comp (idNat f) (assocNat (associators hassoc) g h k)))).hom ≫
        p.hom ▷ compHom comp f (compHom comp g (compHom comp h k))) :
    compHom comp (compHom comp (compHom comp f g) h) k ◁ p'.hom ≫
        (pasteNat (assocNat (associators (t := s.assocTrans) hassoc) (compHom comp f g) h k)
          (assocNat (associators (t := s.assocTrans) hassoc) f g (compHom comp h k))).hom =
      (pasteNat (compNat comp (assocNat (associators (t := s.assocTrans) hassoc) f g h) (idNat k))
          (pasteNat (assocNat (associators (t := s.assocTrans) hassoc) f (compHom comp g h) k)
            (compNat comp (idNat f)
              (assocNat (associators (t := s.assocTrans) hassoc) g h k)))).hom ≫
        p.hom ▷ compHom comp f (compHom comp g (compHom comp h k)) := by
  have := times_law H (compHomIso comp (compHomIso comp (compHomIso comp ((s.on a b).app f ≪≫
    (s.on a b).app f) ((s.on b c).app g)) (Iso.refl h)) (Iso.refl k))
  rw [← pasteNat_two, ← pasteNat_three, ← s.on_compHom] at this
  exact this

section Units

variable {left : ∀ a b : Obj, idComp comp id a b ≌ Pseudofunctor.id (Hom a b)} {a b c : Obj}
  {A A' : Hom a b} {B B' : Hom b c} (f : A ⟶ A') (g : B ⟶ B')

/-- **The middle unit cells are natural** for the associator and the right unitor times a
character. -/
theorem middleUnit_naturality
    {m : assocApp (associators hassoc) A (idObj id b) B ≫ compHom comp (𝟙 A) (lApp left B) ≅
      compHom comp (rApp (rightUnitors hright) A) (𝟙 B)}
    {m' : assocApp (associators hassoc) A' (idObj id b) B' ≫ compHom comp (𝟙 A') (lApp left B') ≅
      compHom comp (rApp (rightUnitors hright) A') (𝟙 B')}
    (H : compHom comp (compHom comp f (idHom id b)) g ◁ m'.hom ≫
        (compNat comp (rNat (rightUnitors hright) f) (idNat g)).hom =
      (pasteNat (assocNat (associators hassoc) f (idHom id b) g)
          (compNat comp (idNat f) (lNat left g))).hom ≫ m.hom ▷ compHom comp f g) :
    compHom comp (compHom comp f (idHom id b)) g ◁ m'.hom ≫
        (compNat comp (rNat (rightUnitors (t := s.rightTrans) hright) f) (idNat g)).hom =
      (pasteNat (assocNat (associators (t := s.assocTrans) hassoc) f (idHom id b) g)
          (compNat comp (idNat f) (lNat left g))).hom ≫ m.hom ▷ compHom comp f g := by
  have := times_law H (compHomIso comp (compHomIso comp ((s.on a b).app f) (Iso.refl _))
    (Iso.refl g))
  rw [← compNat_times_left, ← rNat_rightTrans, ← pasteNat_times_left] at this
  exact this

/-- **The left unit cells are natural** for the associator times a character. -/
theorem leftUnit_naturality
    {l : assocApp (associators hassoc) (idObj id a) A B ≫ lApp left (compObj comp A B) ≅
      compHom comp (lApp left A) (𝟙 B)}
    {l' : assocApp (associators hassoc) (idObj id a) A' B' ≫ lApp left (compObj comp A' B') ≅
      compHom comp (lApp left A') (𝟙 B')}
    (H : compHom comp (compHom comp (idHom id a) f) g ◁ l'.hom ≫
        (compNat comp (lNat left f) (idNat g)).hom =
      (pasteNat (assocNat (associators hassoc) (idHom id a) f g)
          (lNat left (compHom comp f g))).hom ≫ l.hom ▷ compHom comp f g) :
    compHom comp (compHom comp (idHom id a) f) g ◁ l'.hom ≫
        (compNat comp (lNat left f) (idNat g)).hom =
      (pasteNat (assocNat (associators (t := s.assocTrans) hassoc) (idHom id a) f g)
          (lNat left (compHom comp f g))).hom ≫ l.hom ▷ compHom comp f g := by
  rw [← s.assocNat_of_on_eq_refl (s.on_idHom a)] at H
  exact H

/-- **The right unit cells are natural** for the associator and the right unitor times a
character. -/
theorem rightUnit_naturality
    {r : assocApp (associators hassoc) A B (idObj id c) ≫
        compHom comp (𝟙 A) (rApp (rightUnitors hright) B) ≅
      rApp (rightUnitors hright) (compObj comp A B)}
    {r' : assocApp (associators hassoc) A' B' (idObj id c) ≫
        compHom comp (𝟙 A') (rApp (rightUnitors hright) B') ≅
      rApp (rightUnitors hright) (compObj comp A' B')}
    (H : compHom comp (compHom comp f g) (idHom id c) ◁ r'.hom ≫
        (rNat (rightUnitors hright) (compHom comp f g)).hom =
      (pasteNat (assocNat (associators hassoc) f g (idHom id c))
          (compNat comp (idNat f) (rNat (rightUnitors hright) g))).hom ≫
        r.hom ▷ compHom comp f g) :
    compHom comp (compHom comp f g) (idHom id c) ◁ r'.hom ≫
        (rNat (rightUnitors (t := s.rightTrans) hright) (compHom comp f g)).hom =
      (pasteNat (assocNat (associators (t := s.assocTrans) hassoc) f g (idHom id c))
          (compNat comp (idNat f) (rNat (rightUnitors (t := s.rightTrans) hright) g))).hom ≫
        r.hom ▷ compHom comp f g := by
  have h := times_law H (compHomIso comp (compHomIso comp ((s.on a b).app f) ((s.on b c).app g))
    (Iso.refl _))
  have h' := pasteNat_times (e := compHomIso comp (compHomIso comp ((s.on a b).app f) (Iso.refl g))
    (Iso.refl (idHom id c))) (n := assocNat (associators hassoc) f g (idHom id c))
    (m := compNat comp (idNat f) (rNat (rightUnitors hright) g))
    (passes_assocNat (Iso.refl f) ((s.on b c).app g) (Iso.refl (idHom id c)))
  rw [← compHomIso_trans, ← compHomIso_trans, Iso.trans_refl, Iso.refl_trans, Iso.trans_refl,
    ← compNat_times_right, ← rNat_rightTrans] at h'
  rw [← s.on_compHom, ← rNat_rightTrans, s.on_compHom, ← h'] at h
  exact h

end Units

/-! ### The axioms of a tricategory -/

section Axioms

variable {left : ∀ a b : Obj, idComp comp id a b ≌ Pseudofunctor.id (Hom a b)}
  {π : ∀ {a b c d e : Obj} (A : Hom a b) (B : Hom b c) (C : Hom c d) (D : Hom d e),
      compHom comp (assocApp (associators hassoc) A B C) (𝟙 D) ≫
          assocApp (associators hassoc) A (compObj comp B C) D ≫
          compHom comp (𝟙 A) (assocApp (associators hassoc) B C D) ≅
        assocApp (associators hassoc) (compObj comp A B) C D ≫
          assocApp (associators hassoc) A B (compObj comp C D)}
  {μ : ∀ {a b c : Obj} (A : Hom a b) (B : Hom b c),
      assocApp (associators hassoc) A (idObj id b) B ≫ compHom comp (𝟙 A) (lApp left B) ≅
        compHom comp (rApp (rightUnitors hright) A) (𝟙 B)}
  {ℓ : ∀ {a b c : Obj} (A : Hom a b) (B : Hom b c),
      assocApp (associators hassoc) (idObj id a) A B ≫ lApp left (compObj comp A B) ≅
        compHom comp (lApp left A) (𝟙 B)}
  {ρ : ∀ {a b c : Obj} (A : Hom a b) (B : Hom b c),
      assocApp (associators hassoc) A B (idObj id c) ≫
          compHom comp (𝟙 A) (rApp (rightUnitors hright) B) ≅
        rApp (rightUnitors hright) (compObj comp A B)}

/-- **The axiom on composites of five holds** for the associator times a character. -/
theorem associahedron (h : Associahedron @π) :
    Associahedron (associator := associators (t := s.assocTrans) hassoc) @π := by
  intro a b c d e o A B C D E
  have := h A B C D E
  have h' : (s.on a d).app (assocApp (associators hassoc) A B C) = Iso.refl _ := s.on_assoc A B C
  rw [← s.assocNat_of_on_eq_refl (s.on_id A), ← s.assocNat_of_on_eq_refl (s.on_id A),
    ← s.assocNat_of_on_eq_refl h'] at this
  exact this

/-- **The unit axioms hold** for the associator and the right unitor times a character. -/
theorem unitPrisms (h : UnitPrisms @π @μ @ℓ @ρ) :
    UnitPrisms (associator := associators (t := s.assocTrans) hassoc)
      (rightUnitor := rightUnitors (t := s.rightTrans) hright) @π @μ @ℓ @ρ := by
  refine ⟨fun {a b _ _} A C D => ?_, fun A A' D => ?_⟩
  · have := h.1 A C D
    have h' : (s.on a b).app (rApp (rightUnitors hright) A) = Iso.refl _ := s.on_right A
    rw [← s.assocNat_of_on_eq_refl (s.on_id A), ← s.assocNat_of_on_eq_refl h'] at this
    exact this
  · have := h.2 A A' D
    rw [← s.assocNat_of_on_eq_refl (s.on_id A), ← s.assocNat_of_on_eq_refl (s.on_id A)] at this
    exact this

end Axioms

end Characters

end Supplements.TricategoryCharacter
