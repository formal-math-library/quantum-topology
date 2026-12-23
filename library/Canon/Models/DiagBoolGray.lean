import Canon.CategoryTheory.Tricategory.Gray
import Mathlib.LinearAlgebra.FiniteDimensional.Basic


open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace DiagBoolGray

section
variable (k : Type) [Field k]

def diagSub (p : Prop) : Submodule k k where
  carrier := {x | ¬p → x = 0}
  add_mem' {a b} ha hb := fun hp => by
    rw [show a = 0 from ha hp, show b = 0 from hb hp, add_zero]
  zero_mem' _ := rfl
  smul_mem' c x hx := fun hp => by
    rw [show x = 0 from hx hp, smul_zero]

theorem finrank_diagSub_of {p : Prop} (hp : p) : Module.finrank k (diagSub k p) = 1 := by
  have h : diagSub k p = ⊤ := Submodule.eq_top_iff'.2 fun _ hn => absurd hp hn
  rw [h, finrank_top, Module.finrank_self]

theorem finrank_diagSub_of_not {p : Prop} (hp : ¬p) : Module.finrank k (diagSub k p) = 0 := by
  have h : diagSub k p = ⊥ := (Submodule.eq_bot_iff _).2 fun _ hx => hx hp
  rw [h, finrank_bot]

theorem mul_mem_diagSub {p q r : Prop} {a b : k} (ha : a ∈ diagSub k p) (hb : b ∈ diagSub k q)
    (h : p → q → r) : a * b ∈ diagSub k r := fun hr => by
  by_cases hp : p
  · by_cases hq : q
    · exact absurd (h hp hq) hr
    · rw [show b = 0 from hb hq, mul_zero]
  · rw [show a = 0 from ha hp, zero_mul]

end

structure DiagB (k : Type) : Type

structure FlipHom (k : Type) : Type where
  toFun : Bool → Bool
  comm : ∀ b, toFun (!b) = !toFun b

def FlipHom.comp {k : Type} (X Y : FlipHom k) : FlipHom k :=
  ⟨Y.toFun ∘ X.toFun, fun b => by
    show Y.toFun (X.toFun (!b)) = !Y.toFun (X.toFun b)
    rw [X.comm, Y.comm]⟩

theorem FlipHom.ext' {k : Type} {X Y : FlipHom k} (h : X.toFun = Y.toFun) : X = Y := by
  cases X
  cases Y
  cases h
  rfl

theorem FlipHom.apply_true {k : Type} (X : FlipHom k) : X.toFun true = !X.toFun false :=
  X.comm false

theorem FlipHom.toFun_comm {k : Type} (X Y : FlipHom k) (b : Bool) :
    Y.toFun (X.toFun b) = X.toFun (Y.toFun b) := by
  have hX := X.apply_true
  have hY := Y.apply_true
  cases b <;> cases h1 : X.toFun false <;> cases h2 : Y.toFun false <;>
    simp only [hX, hY, h1, h2, Bool.not_true, Bool.not_false]

section
variable (k : Type) [Field k]

scoped instance flipHomCategory : Category (FlipHom k) where
  Hom X Y := diagSub k (X = Y)
  id _ := ⟨1, fun h => absurd rfl h⟩
  comp a b := ⟨Subtype.val a * Subtype.val b,
    mul_mem_diagSub k a.2 b.2 fun h₁ h₂ => h₁.trans h₂⟩
  id_comp := by intros; apply Subtype.ext; exact one_mul _
  comp_id := by intros; apply Subtype.ext; exact mul_one _
  assoc := by intros; apply Subtype.ext; exact mul_assoc _ _ _

scoped instance diagBicategory : Bicategory (DiagB k) where
  Hom _ _ := FlipHom k
  id _ := ⟨id, fun _ => rfl⟩
  comp f g := f.comp g
  homCategory _ _ := flipHomCategory k
  whiskerLeft f _ _ η := ⟨Subtype.val η, fun hne => η.2 fun e => hne (by rw [e])⟩
  whiskerRight η _ := ⟨Subtype.val η, fun hne => η.2 fun e => hne (by rw [e])⟩
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by
    intros; apply Subtype.ext; exact ((one_mul _).trans (mul_one _)).symm
  comp_whiskerLeft := by
    intros; apply Subtype.ext; exact ((one_mul _).trans (mul_one _)).symm
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by
    intros; apply Subtype.ext; exact ((one_mul _).trans (mul_one _)).symm
  whiskerRight_comp := by
    intros; apply Subtype.ext; exact ((one_mul _).trans (mul_one _)).symm
  whisker_assoc := by
    intros; apply Subtype.ext; exact ((one_mul _).trans (mul_one _)).symm
  whisker_exchange := by intros; apply Subtype.ext; exact mul_comm _ _
  pentagon := by
    intros; apply Subtype.ext
    show (1 : k) * (1 * 1) = 1 * 1
    rw [mul_one, mul_one]
  triangle := by intros; apply Subtype.ext; exact mul_one _

scoped instance diagStrict : Strict (DiagB k) where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

scoped instance diagPreadditive (f g : DiagB k) : Preadditive (f ⟶ g) where
  homGroup X Y := (diagSub k (X = Y)).addCommGroup
  add_comp := by intros; apply Subtype.ext; exact add_mul _ _ _
  comp_add := by intros; apply Subtype.ext; exact mul_add _ _ _

scoped instance diagLinear (f g : DiagB k) : Linear k (f ⟶ g) where
  homModule X Y := (diagSub k (X = Y)).module
  smul_comp := by intros; apply Subtype.ext; exact mul_assoc _ _ _
  comp_smul := by intros; apply Subtype.ext; exact mul_left_comm _ _ _

def diagIso {a b : DiagB k} {X Y : a ⟶ b} (h : X = Y) : X ≅ Y where
  hom := ⟨1, fun hn => absurd h hn⟩
  inv := ⟨1, fun hn => absurd h.symm hn⟩
  hom_inv_id := Subtype.ext (mul_one (1 : k))
  inv_hom_id := Subtype.ext (mul_one (1 : k))

theorem mul_eq_one'' {a b : k} (ha : a = 1) (hb : b = 1) : a * b = 1 := by
  rw [ha, hb, mul_one]

theorem eq_of_eq_one (a b : k) (ha : a = 1) (hb : b = 1) : a = b :=
  ha.trans hb.symm

def diagMul : DiagB k × DiagB k ⥤ᵖ DiagB k where
  obj _ := ⟨⟩
  map f := f.1.comp f.2
  map₂ η := ⟨Subtype.val η.1 * Subtype.val η.2,
    mul_mem_diagSub k η.1.2 η.2.2 fun h₁ h₂ => congrArg₂ FlipHom.comp h₁ h₂⟩
  mapId _ := diagIso k rfl
  mapComp f g := diagIso k (FlipHom.ext' (funext fun b =>
    congrArg g.2.toFun (FlipHom.toFun_comm g.1 f.2 (f.1.toFun b))))
  map₂_id := by intros; apply Subtype.ext; exact mul_one _
  map₂_comp := by intros; apply Subtype.ext; exact mul_mul_mul_comm _ _ _ _
  map₂_whisker_left := by
    intros; apply Subtype.ext; exact (mul_one _).symm.trans (one_mul _).symm
  map₂_whisker_right := by
    intros; apply Subtype.ext; exact (mul_one _).symm.trans (one_mul _).symm
  map₂_associator := by
    intros; apply Subtype.ext
    exact eq_of_eq_one k _ _ (by repeat' first | exact rfl | refine mul_eq_one'' k ?_ ?_)
      (by repeat' first | exact rfl | refine mul_eq_one'' k ?_ ?_)
  map₂_left_unitor := by
    intros; apply Subtype.ext
    exact eq_of_eq_one k _ _ (by repeat' first | exact rfl | refine mul_eq_one'' k ?_ ?_)
      (by repeat' first | exact rfl | refine mul_eq_one'' k ?_ ?_)
  map₂_right_unitor := by
    intros; apply Subtype.ext
    exact eq_of_eq_one k _ _ (by repeat' first | exact rfl | refine mul_eq_one'' k ?_ ?_)
      (by repeat' first | exact rfl | refine mul_eq_one'' k ?_ ?_)

end

theorem pseudofunctor_ext_of_heq' {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]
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

theorem diag_iso_heq {k : Type} [Field k] {a b : DiagB k} {X X' Y Y' : a ⟶ b} (hX : X = X')
    (hY : Y = Y') (e : X ≅ Y) (e' : X' ≅ Y')
    (h : (Subtype.val e.hom : k) = Subtype.val e'.hom) : HEq e e' := by
  subst hX hY
  exact heq_of_eq (Iso.ext (Subtype.ext h))

theorem diag_pf_eq {k : Type} [Field k] {B : Type*} [Bicategory B] (F G : B ⥤ᵖ DiagB k)
    (h₁ : ∀ {a b : B} (f : a ⟶ b), F.map f = G.map f)
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
      (Subtype.val (F.map₂ η) : k) = Subtype.val (G.map₂ η))
    (hId : ∀ a, (Subtype.val (F.mapId a).hom : k) = Subtype.val (G.mapId a).hom)
    (hComp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      (Subtype.val (F.mapComp f g).hom : k) = Subtype.val (G.mapComp f g).hom) : F = G := by
  have hP : F.toPrelaxFunctor = G.toPrelaxFunctor := by
    rcases F with ⟨⟨⟨⟨Fo, Fm⟩, Fm₂⟩, _, _⟩, _, _⟩
    rcases G with ⟨⟨⟨⟨Go, Gm⟩, Gm₂⟩, _, _⟩, _, _⟩
    have h0 : Fo = Go := funext fun _ => rfl
    subst h0
    have h1' : @Fm = @Gm := by funext a b f; exact h₁ f
    subst h1'
    have h3 : @Fm₂ = @Gm₂ := by funext a b f g η; exact Subtype.ext (h₂ η)
    subst h3
    rfl
  exact pseudofunctor_ext_of_heq' hP
    (fun a => diag_iso_heq (h₁ (𝟙 a)) rfl _ _ (hId a))
    (fun f g => diag_iso_heq (h₁ (f ≫ g)) (by rw [h₁ f, h₁ g]) _ _ (hComp f g))

section
variable (k : Type) [Field k]

abbrev diagGray : GrayCategory.{0, 0, 0, 0} where
  Obj := PUnit
  Hom _ _ := DiagB k
  id _ := ⟨⟩
  comp _ _ _ := diagMul k
  comp_isCubical _ _ _ :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  id_comp _ _ := diag_pf_eq _ _ (fun _ => rfl) (fun _ => one_mul _)
    (fun _ => eq_of_eq_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one'' k ?_ ?_)
      rfl)
    (fun _ _ => eq_of_eq_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one'' k ?_ ?_)
      rfl)
  comp_id _ _ := diag_pf_eq _ _ (fun _ => rfl) (fun _ => mul_one _)
    (fun _ => eq_of_eq_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one'' k ?_ ?_)
      rfl)
    (fun _ _ => eq_of_eq_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one'' k ?_ ?_)
      rfl)
  assoc _ _ _ _ := diag_pf_eq _ _ (fun _ => rfl) (fun _ => mul_assoc _ _ _)
    (fun _ => eq_of_eq_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one'' k ?_ ?_)
      (by repeat' first | exact rfl | refine mul_eq_one'' k ?_ ?_))
    (fun _ _ => eq_of_eq_one k _ _
      (by repeat' first | exact rfl | refine mul_eq_one'' k ?_ ?_)
      (by repeat' first | exact rfl | refine mul_eq_one'' k ?_ ?_))

end

abbrev diagGrayQ : GrayCategory.{0, 0, 0, 0} := diagGray ℚ

def idFlip : (⟨⟩ : DiagB ℚ) ⟶ ⟨⟩ := ⟨id, fun _ => rfl⟩

def notFlip : (⟨⟩ : DiagB ℚ) ⟶ ⟨⟩ := ⟨not, fun _ => rfl⟩

theorem notFlip_ne_idFlip : notFlip ≠ idFlip := fun h =>
  Bool.noConfusion (congrArg (fun X : FlipHom ℚ => X.toFun true) h)

theorem finrank_hom_of_eq (k : Type) [Field k] {a b : DiagB k} {X Y : a ⟶ b} (h : X = Y) :
    Module.finrank k (X ⟶ Y) = 1 :=
  finrank_diagSub_of k h

theorem finrank_hom_of_ne (k : Type) [Field k] {a b : DiagB k} {X Y : a ⟶ b} (h : X ≠ Y) :
    Module.finrank k (X ⟶ Y) = 0 :=
  finrank_diagSub_of_not k h

end DiagBoolGray
