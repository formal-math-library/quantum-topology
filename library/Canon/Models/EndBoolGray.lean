import Canon.CategoryTheory.Tricategory.Gray
import Mathlib.Data.ZMod.Basic


open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace EndBoolGray

structure EndB (k : Type) : Type

structure EndHom (k : Type) : Type where
  toFun : Bool → Bool

section
variable (k : Type) [Field k]

scoped instance endHomCategory : Category (EndHom k) where
  Hom _ _ := k
  id _ := (1 : k)
  comp a b := (a * b : k)
  id_comp := one_mul
  comp_id := mul_one
  assoc := mul_assoc

@[scoped simp] theorem end_comp_eq {X Y Z : EndHom k} (a : X ⟶ Y) (b : Y ⟶ Z) :
    a ≫ b = (a * b : k) := rfl

@[scoped simp] theorem end_id_eq (X : EndHom k) : 𝟙 X = (1 : k) := rfl

scoped instance endBicategory : Bicategory (EndB k) where
  Hom _ _ := EndHom k
  id _ := ⟨id⟩
  comp f g := ⟨g.toFun ∘ f.toFun⟩
  homCategory _ _ := endHomCategory k
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by
    intros
    simp only [Function.comp_id, Iso.refl_hom, end_id_eq, Iso.refl_inv, end_comp_eq, mul_one,
      one_mul]
  comp_whiskerLeft := by
    intros
    simp only [Iso.refl_hom, end_id_eq, Iso.refl_inv, end_comp_eq, mul_one, one_mul]
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by
    intros
    simp only [Function.id_comp, Iso.refl_hom, end_id_eq, Iso.refl_inv, end_comp_eq, mul_one,
      one_mul]
  whiskerRight_comp := by
    intros
    simp only [Iso.refl_inv, end_id_eq, Iso.refl_hom, end_comp_eq, mul_one, one_mul]
  whisker_assoc := by
    intros
    simp only [Iso.refl_hom, end_id_eq, Iso.refl_inv, end_comp_eq, mul_one, one_mul]
  whisker_exchange := by intros; exact mul_comm _ _
  pentagon := by
    intros
    simp only [Iso.refl_hom, end_id_eq, end_comp_eq, mul_one]
  triangle := by
    intros
    simp only [Function.id_comp, Function.comp_id, Iso.refl_hom, end_id_eq, end_comp_eq, mul_one]

scoped instance endStrict : Strict (EndB k) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

scoped instance endPreadditive (f g : EndB k) : Preadditive (f ⟶ g) where
  homGroup _ _ := inferInstanceAs (AddCommGroup k)
  add_comp _ _ _ _ _ _ := add_mul _ _ _
  comp_add _ _ _ _ _ _ := mul_add _ _ _

scoped instance endLinear (f g : EndB k) : Linear k (f ⟶ g) where
  homModule _ _ := inferInstanceAs (Module k k)
  smul_comp _ _ _ _ _ _ := mul_assoc _ _ _
  comp_smul _ _ _ _ _ _ := mul_left_comm _ _ _

@[scoped simp] theorem end_comp_eq' {a b : EndB k} {X Y Z : a ⟶ b} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    φ ≫ ψ = (φ * ψ : k) := rfl

@[scoped simp] theorem end_id_eq' {a b : EndB k} (X : a ⟶ b) : 𝟙 X = (1 : k) := rfl

@[scoped simp] theorem end_whiskerLeft {a b c : EndB k} (f : a ⟶ b) {g h : b ⟶ c}
    (η : g ⟶ h) : f ◁ η = η := rfl

@[scoped simp] theorem end_whiskerRight {a b c : EndB k} {f g : a ⟶ b} (η : f ⟶ g)
    (h : b ⟶ c) : η ▷ h = η := rfl

@[scoped simp] theorem end_associator_hom {a b c d : EndB k} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) : (α_ f g h).hom = (1 : k) := rfl

@[scoped simp] theorem end_associator_inv {a b c d : EndB k} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) : (α_ f g h).inv = (1 : k) := rfl

@[scoped simp] theorem end_leftUnitor_hom {a b : EndB k} (f : a ⟶ b) :
    (λ_ f).hom = (1 : k) := rfl

@[scoped simp] theorem end_leftUnitor_inv {a b : EndB k} (f : a ⟶ b) :
    (λ_ f).inv = (1 : k) := rfl

@[scoped simp] theorem end_rightUnitor_hom {a b : EndB k} (f : a ⟶ b) :
    (ρ_ f).hom = (1 : k) := rfl

@[scoped simp] theorem end_rightUnitor_inv {a b : EndB k} (f : a ⟶ b) :
    (ρ_ f).inv = (1 : k) := rfl

@[scoped simp] theorem end_eqToHom {a b : EndB k} {X Y : a ⟶ b} (h : X = Y) :
    eqToHom h = (1 : k) := by
  cases h; rfl

def oneIso {a b : EndB k} (X Y : a ⟶ b) : X ≅ Y where
  hom := (1 : k)
  inv := (1 : k)
  hom_inv_id := mul_one (1 : k)
  inv_hom_id := mul_one (1 : k)

@[scoped simp] theorem oneIso_hom {a b : EndB k} (X Y : a ⟶ b) :
    (oneIso k X Y).hom = (1 : k) := rfl

@[scoped simp] theorem oneIso_inv {a b : EndB k} (X Y : a ⟶ b) :
    (oneIso k X Y).inv = (1 : k) := rfl

def endMul : EndB k × EndB k ⥤ᵖ EndB k where
  obj _ := ⟨⟩
  map f := (⟨f.2.toFun ∘ f.1.toFun⟩ : EndHom k)
  map₂ η := (η.1 * η.2 : k)
  mapId _ := oneIso k _ _
  mapComp _ _ := oneIso k _ _
  map₂_id := by intros; exact mul_one _
  map₂_comp := by intros; exact mul_mul_mul_comm _ _ _ _
  map₂_whisker_left := by intros; exact (mul_one _).symm.trans (one_mul _).symm
  map₂_whisker_right := by intros; exact (mul_one _).symm.trans (one_mul _).symm
  map₂_associator := by
    intros
    simp only [prod_comp, CategoryTheory.prod_Hom, prod_associator_hom_fst, end_associator_hom,
      prod_associator_hom_snd, mul_one, oneIso_hom, end_whiskerRight, oneIso_inv,
      end_whiskerLeft, end_comp_eq']
  map₂_left_unitor := by
    intros
    simp only [prod_comp, CategoryTheory.prod_id_fst, CategoryTheory.prod_id_snd,
      CategoryTheory.prod_Hom, prod_leftUnitor_hom_fst, end_leftUnitor_hom,
      prod_leftUnitor_hom_snd, mul_one, oneIso_hom, end_whiskerRight, end_comp_eq']
  map₂_right_unitor := by
    intros
    simp only [prod_comp, CategoryTheory.prod_id_fst, CategoryTheory.prod_id_snd,
      CategoryTheory.prod_Hom, prod_rightUnitor_hom_fst, end_rightUnitor_hom,
      prod_rightUnitor_hom_snd, mul_one, oneIso_hom, end_whiskerLeft, end_comp_eq']

end

theorem pseudofunctor_ext_of_heq {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]
    {F G : B ⥤ᵖ C} (h : F.toPrelaxFunctor = G.toPrelaxFunctor)
    (hId : ∀ a, HEq (F.mapId a) (G.mapId a))
    (hComp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), HEq (F.mapComp f g) (G.mapComp f g)) :
    F = G := by
  obtain ⟨F, Fid, Fcomp⟩ := F
  obtain ⟨G, Gid, Gcomp⟩ := G
  subst h
  have e₁ : @Fid = @Gid := funext fun a => eq_of_heq (hId a)
  have e₂ : @Fcomp = @Gcomp := by
    funext a b c f g
    exact eq_of_heq (hComp f g)
  subst e₁ e₂
  rfl

theorem end_iso_heq {k : Type} [Field k] {a b : EndB k} {X X' Y Y' : a ⟶ b} (hX : X = X')
    (hY : Y = Y') (e : X ≅ Y) (e' : X' ≅ Y') (h : (e.hom : k) = e'.hom) : HEq e e' := by
  subst hX hY
  exact heq_of_eq (Iso.ext h)

theorem end_map₂_id {k : Type} [Field k] {B : Type*} [Bicategory B] (F : B ⥤ᵖ EndB k)
    {a b : B} (f : a ⟶ b) : F.map₂ (𝟙 f) = (1 : k) :=
  F.map₂_id f

theorem mul_eq_one' {k : Type} [Field k] {a b : k} (ha : a = 1) (hb : b = 1) : a * b = 1 := by
  rw [ha, hb, mul_one]

theorem eq_one_one (k : Type) [Field k] (a b : k) (ha : a = 1) (hb : b = 1) : a = b :=
  ha.trans hb.symm

theorem end_pf_eq {k : Type} [Field k] {B : Type*} [Bicategory B] (F G : B ⥤ᵖ EndB k)
    (h₁ : ∀ {a b : B} (f : a ⟶ b), F.map f = G.map f)
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : k) = G.map₂ η)
    (hId : ∀ a, ((F.mapId a).hom : k) = (G.mapId a).hom)
    (hComp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : k) = (G.mapComp f g).hom) : F = G := by
  have hP : F.toPrelaxFunctor = G.toPrelaxFunctor := by
    rcases F with ⟨⟨⟨⟨Fo, Fm⟩, Fm₂⟩, _, _⟩, _, _⟩
    rcases G with ⟨⟨⟨⟨Go, Gm⟩, Gm₂⟩, _, _⟩, _, _⟩
    have h0 : Fo = Go := funext fun _ => rfl
    subst h0
    have h1' : @Fm = @Gm := by funext a b f; exact h₁ f
    subst h1'
    have h3 : @Fm₂ = @Gm₂ := by funext a b f g η; exact h₂ η
    subst h3
    rfl
  exact pseudofunctor_ext_of_heq hP
    (fun a => end_iso_heq (h₁ (𝟙 a)) rfl _ _ (hId a))
    (fun f g => end_iso_heq (h₁ (f ≫ g)) (by rw [h₁ f, h₁ g]) _ _ (hComp f g))

section
variable (k : Type) [Field k]

abbrev endGray : GrayCategory.{0, 0, 0, 0} where
  Obj := PUnit
  Hom _ _ := EndB k
  id _ := ⟨⟩
  comp _ _ _ := endMul k
  comp_isCubical _ _ _ :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  id_comp _ _ := end_pf_eq _ _ (fun _ => rfl) (fun _ => one_mul _)
    (fun _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      rfl)
    (fun _ _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      rfl)
  comp_id _ _ := end_pf_eq _ _ (fun _ => rfl) (fun _ => mul_one _)
    (fun _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      rfl)
    (fun _ _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      rfl)
  assoc _ _ _ _ := end_pf_eq _ _ (fun _ => rfl) (fun _ => mul_assoc _ _ _)
    (fun _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_))
    (fun _ _ => eq_one_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_)
      (by repeat' first | exact rfl | refine mul_eq_one' ?_ ?_))

end

abbrev endGrayQ : GrayCategory.{0, 0, 0, 0} := endGray ℚ

def notCell : (⟨⟩ : EndB ℚ) ⟶ ⟨⟩ := ⟨not⟩

def trueCell : (⟨⟩ : EndB ℚ) ⟶ ⟨⟩ := ⟨fun _ => true⟩

theorem notCell_ne_trueCell : notCell.toFun ≠ trueCell.toFun :=
  fun h => by simpa [notCell, trueCell] using congrFun h true

theorem not_comm_const :
    (fun b => (fun _ : Bool => true) (!b)) ≠ fun b => !((fun _ : Bool => true) b) :=
  fun h => by simpa using congrFun h true

abbrev VertexCol : Type := {p : ZMod 4 × ZMod 4 // p.1.val % 2 = 1 ∧ p.2.val % 2 = 1}

theorem card_vertexCol : Nat.card VertexCol = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

end EndBoolGray
