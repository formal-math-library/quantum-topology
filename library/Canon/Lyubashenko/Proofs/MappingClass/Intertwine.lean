/-
Automorphisms intertwined by morphisms, and the lantern of twists among automorphisms.
-/
import Canon.Lyubashenko.Proofs.MappingClass.Families
import Canon.Lyubashenko.Proofs.MappingClass.TwistLantern

/-!
# Intertwined automorphisms

A relation between automorphisms may be checked along a jointly epimorphic family of morphisms
that intertwine them with others. The lantern of twists is restated for automorphisms.

## Main definitions

* `Lyubashenko.MappingClass.Intertwines`: a morphism intertwines two automorphisms.
* `Lyubashenko.MappingClass.twistUnit`: the twist of an object as an automorphism.
* `Lyubashenko.MappingClass.swapLast`, `Lyubashenko.MappingClass.swapFirst`: the crossings along
  which a twist is carried past another object.

## Main results

* `Lyubashenko.MappingClass.Intertwines.braids`: braid relations are detected by such a family.
* `Lyubashenko.MappingClass.lantern_units`, `Lyubashenko.MappingClass.lantern_units'`: the
  lantern.
-/

universe w v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory BraidedCategory TensorCat

variable {C : Type u} [Category.{v} C]

/-- The morphism `f` intertwines `x` with `y`. -/
def Intertwines {A B : C} (f : A ⟶ B) (x : (End A)ˣ) (y : (End B)ˣ) : Prop :=
  f ≫ y.1.asHom = x.1.asHom ≫ f

theorem mul_asHom {X : C} (x y : (End X)ˣ) :
    (x * y).1.asHom = y.1.asHom ≫ x.1.asHom := rfl

theorem inv_asHom_comp {X : C} (x : (End X)ˣ) : (x⁻¹).1.asHom ≫ x.1.asHom = 𝟙 X :=
  congrArg End.asHom x.mul_inv

theorem asHom_comp_inv {X : C} (x : (End X)ˣ) : x.1.asHom ≫ (x⁻¹).1.asHom = 𝟙 X :=
  congrArg End.asHom x.inv_mul

/-- A unit of the endomorphisms as an isomorphism. -/
def isoOfUnit {X : C} (x : (End X)ˣ) : X ≅ X :=
  ⟨x.1.asHom, (x⁻¹).1.asHom, asHom_comp_inv x, inv_asHom_comp x⟩

namespace Intertwines

variable {A B B' : C} {f : A ⟶ B} {g : B ⟶ B'} {x x' : (End A)ˣ} {y y' : (End B)ˣ}
  {z : (End B')ˣ}

theorem mul (h : Intertwines f x y) (h' : Intertwines f x' y') :
    Intertwines f (x * x') (y * y') := by
  unfold Intertwines at h h' ⊢
  rw [mul_asHom, mul_asHom, reassoc_of% h', Category.assoc, h]

theorem inv (h : Intertwines f x y) : Intertwines f x⁻¹ y⁻¹ := by
  unfold Intertwines at h ⊢
  calc f ≫ (y⁻¹).1.asHom = (x⁻¹).1.asHom ≫ (x.1.asHom ≫ f) ≫ (y⁻¹).1.asHom := by
        simp only [Category.assoc]; rw [← Category.assoc (x⁻¹).1.asHom, inv_asHom_comp,
          Category.id_comp]
    _ = _ := by rw [← h, Category.assoc, asHom_comp_inv, Category.comp_id]

theorem comp (h : Intertwines f x y) (h' : Intertwines g y z) : Intertwines (f ≫ g) x z := by
  unfold Intertwines at h h' ⊢
  rw [Category.assoc, h', reassoc_of% h]

theorem congr_hom {f' : A ⟶ B} (h : Intertwines f x y) (hf : f' = f) : Intertwines f' x y :=
  hf ▸ h

/-- Intertwining may be checked along a jointly epimorphic family. -/
theorem of_family {ι : Type w} {A' : ι → C} (e : ∀ j, A' j ⟶ A)
    (hext : ∀ {a b : A ⟶ B}, (∀ j, e j ≫ a = e j ≫ b) → a = b) (u : ∀ j, (End (A' j))ˣ)
    (h : ∀ j, Intertwines (e j) (u j) x) (h' : ∀ j, Intertwines (e j ≫ f) (u j) y) :
    Intertwines f x y :=
  hext fun j => by
    have h1 := h j
    have h2 := h' j
    unfold Intertwines at h1 h2
    rw [reassoc_of% h1, ← Category.assoc, h2]

section Family

variable {ι : Type w} {A' : ι → C} (e : ∀ j, A' j ⟶ B)
  (hext : ∀ {a b : B ⟶ B}, (∀ j, e j ≫ a = e j ≫ b) → a = b)

include hext in
/-- Automorphisms intertwined with the same are equal. -/
theorem unique (u : ∀ j, (End (A' j))ˣ) (h : ∀ j, Intertwines (e j) (u j) y)
    (h' : ∀ j, Intertwines (e j) (u j) y') : y = y' :=
  units_ext (hext fun j => (h j).trans (h' j).symm)

include hext in
/-- Braid relations are detected by a jointly epimorphic family. -/
theorem braids {u u' : ∀ j, (End (A' j))ˣ} (h : ∀ j, Intertwines (e j) (u j) y)
    (h' : ∀ j, Intertwines (e j) (u' j) y') (hb : ∀ j, Braids (u j) (u' j)) : Braids y y' :=
  unique e hext (fun j => u j * u' j * u j) (fun j => ((h j).mul (h' j)).mul (h j)) fun j => by
    show Intertwines (e j) (u j * u' j * u j) (y' * y * y')
    rw [hb j]
    exact ((h' j).mul (h j)).mul (h' j)

include hext in
/-- Commutations are detected by a jointly epimorphic family. -/
theorem commute {u u' : ∀ j, (End (A' j))ˣ} (h : ∀ j, Intertwines (e j) (u j) y)
    (h' : ∀ j, Intertwines (e j) (u' j) y') (hb : ∀ j, Commute (u j) (u' j)) : Commute y y' :=
  unique e hext (fun j => u j * u' j) (fun j => (h j).mul (h' j)) fun j => by
    rw [(hb j).eq]
    exact (h' j).mul (h j)

end Family

end Intertwines

/-- An isomorphism intertwines an automorphism with the one carried along it. -/
theorem intertwines_carry {X Y : C} (e : X ≅ Y) (x : (End X)ˣ) :
    Intertwines e.hom x (carry e x) := by
  show e.hom ≫ e.inv ≫ x.1.asHom ≫ e.hom = _
  rw [e.hom_inv_id_assoc]

/-- An isomorphism intertwines an automorphism carried back with the automorphism. -/
theorem intertwines_carry_symm {X Y : C} (e : X ≅ Y) (y : (End Y)ˣ) :
    Intertwines e.hom (carry e.symm y) y := by
  show e.hom ≫ y.1.asHom = (e.hom ≫ y.1.asHom ≫ e.inv) ≫ e.hom
  simp

/-- Carrying back along isomorphisms keeps intertwining. -/
theorem Intertwines.carry_symm {A A' B B' : C} {f : A ⟶ B} {g : A' ⟶ B'} {x : (End A')ˣ}
    {y : (End B')ˣ} (h : Intertwines g x y) (e : A ≅ A') (e' : B ≅ B')
    (hsq : f ≫ e'.hom = e.hom ≫ g) : Intertwines f (carry e.symm x) (carry e'.symm y) := by
  unfold Intertwines at h ⊢
  rw [carry_val, carry_val, Iso.symm_inv, Iso.symm_inv, Iso.symm_hom, Iso.symm_hom,
    reassoc_of% hsq, reassoc_of% h, show g ≫ e'.inv = e.inv ≫ f by
      rw [← cancel_mono e'.hom]; simp [hsq]]
  simp

variable [MonoidalCategory C]

/-- Whiskering on the left keeps intertwining. -/
theorem Intertwines.onRight {A B : C} {f : A ⟶ B} {x : (End A)ˣ} {y : (End B)ˣ}
    (h : Intertwines f x y) (U : C) :
    Intertwines (U ◁ f) (MappingClass.onRight U A x) (MappingClass.onRight U B y) := by
  show U ◁ f ≫ U ◁ y.1.asHom = U ◁ x.1.asHom ≫ U ◁ f
  rw [← MonoidalCategory.whiskerLeft_comp, h, MonoidalCategory.whiskerLeft_comp]

/-- Whiskering on the right keeps intertwining. -/
theorem Intertwines.onLeft {A B : C} {f : A ⟶ B} {x : (End A)ˣ} {y : (End B)ˣ}
    (h : Intertwines f x y) (Z : C) :
    Intertwines (f ▷ Z) (MappingClass.onLeft A Z x) (MappingClass.onLeft B Z y) := by
  show f ▷ Z ≫ y.1.asHom ▷ Z = x.1.asHom ▷ Z ≫ f ▷ Z
  rw [← comp_whiskerRight, h, comp_whiskerRight]

/-- A morphism beside an automorphism. -/
theorem intertwines_exchange {A B Z : C} (f : A ⟶ B) (x : (End Z)ˣ) :
    Intertwines (f ▷ Z) (MappingClass.onRight A Z x) (MappingClass.onRight B Z x) :=
  (whisker_exchange _ _).symm

/-- A morphism beside an automorphism, on the other side. -/
theorem intertwines_exchange' {A B Z : C} (f : A ⟶ B) (x : (End Z)ˣ) :
    Intertwines (Z ◁ f) (MappingClass.onLeft Z A x) (MappingClass.onLeft Z B x) :=
  whisker_exchange _ _

/-- Two automorphisms beside each other, associated. -/
theorem carry_associator_onLeft (A B Z : C) (x : (End A)ˣ) :
    carry (α_ A B Z).symm (onLeft A (B ⊗ Z) x) = onLeft (A ⊗ B) Z (onLeft A B x) :=
  units_ext (by simp [carry_val, onLeft_val])

/-- An automorphism in the middle, associated. -/
theorem carry_associator_middle (A B Z : C) (x : (End B)ˣ) :
    carry (α_ A B Z).symm (onRight A (B ⊗ Z) (onLeft B Z x)) =
      onLeft (A ⊗ B) Z (onRight A B x) :=
  units_ext (by simp [carry_val, onLeft_val, onRight_val])

/-- An automorphism of the last of three factors, associated. -/
theorem carry_associator_onRight (A B Z : C) (x : (End Z)ˣ) :
    carry (α_ A B Z).symm (onRight A (B ⊗ Z) (onRight B Z x)) = onRight (A ⊗ B) Z x :=
  units_ext (by simp [carry_val, onRight_val])

/-- An automorphism carried back, beside an object. -/
theorem onLeft_carry_symm {A B Z : C} (e : A ≅ B) (x : (End B)ˣ) :
    onLeft A Z (carry e.symm x) = carry (whiskerRightIso e Z).symm (onLeft B Z x) :=
  units_ext (by simp [carry_val, onLeft_val])

omit [MonoidalCategory C] in
/-- The twist of an object as an automorphism. -/
def twistUnit (θ : 𝟭 C ≅ 𝟭 C) (X : C) : (End X)ˣ :=
  unitOfIso (θ.app X)

omit [MonoidalCategory C] in
/-- The twist is natural. -/
theorem intertwines_twistUnit (θ : 𝟭 C ≅ 𝟭 C) {A B : C} (f : A ⟶ B) :
    Intertwines f (twistUnit θ A) (twistUnit θ B) :=
  θ.hom.naturality f

omit [MonoidalCategory C] in
/-- The twist is central. -/
theorem commute_twistUnit (θ : 𝟭 C ≅ 𝟭 C) {X : C} (x : (End X)ˣ) :
    Commute x (twistUnit θ X) :=
  commute_of_asHom (θ.hom.naturality x.1.asHom)

omit [MonoidalCategory C] in
/-- Twists are carried to twists. -/
theorem carry_twistUnit (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (e : X ≅ Y) :
    carry e (twistUnit θ X) = twistUnit θ Y := by
  refine units_ext ?_
  rw [carry_val, ← intertwines_twistUnit θ e.hom, e.inv_hom_id_assoc]

variable [BraidedCategory C]

/-- The last of three factors past the middle one. -/
def swapLast (U A B : C) : (U ⊗ A) ⊗ B ≅ (U ⊗ B) ⊗ A :=
  α_ U A B ≪≫ whiskerLeftIso U (β_ A B) ≪≫ (α_ U B A).symm

/-- The first of three factors past the middle one. -/
def swapFirst (P Q S : C) : (P ⊗ Q) ⊗ S ≅ Q ⊗ (P ⊗ S) :=
  whiskerRightIso (β_ P Q) S ≪≫ α_ Q P S

/-- An automorphism of the middle factor, past the last. -/
theorem carry_swapLast_onRight (U A B : C) (x : (End A)ˣ) :
    carry (swapLast U A B).symm (onRight (U ⊗ B) A x) = onLeft (U ⊗ A) B (onRight U A x) := by
  refine units_ext ?_
  simp only [carry_val, onLeft_val, onRight_val, swapLast, Iso.symm_inv, Iso.symm_hom,
    Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc]
  rw [associator_naturality_right_assoc, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← braiding_naturality_left,
    MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_hom_inv_assoc,
    ← associator_naturality_middle_assoc]
  simp

/-- An automorphism of the last factor, past the middle one. -/
theorem carry_swapLast_onLeft (U A B : C) (x : (End B)ˣ) :
    carry (swapLast U A B).symm (onLeft (U ⊗ B) A (onRight U B x)) = onRight (U ⊗ A) B x := by
  refine units_ext ?_
  simp only [carry_val, onLeft_val, onRight_val, swapLast, Iso.symm_inv, Iso.symm_hom,
    Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc]
  rw [associator_naturality_middle_assoc, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← braiding_naturality_right,
    MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_hom_inv_assoc,
    ← associator_naturality_right_assoc]
  simp

/-- The crossing is natural in the first factor. -/
theorem intertwines_swapLast {U : C} (A B : C) (x : (End U)ˣ) :
    Intertwines (swapLast U A B).hom (onLeft (U ⊗ A) B (onLeft U A x))
      (onLeft (U ⊗ B) A (onLeft U B x)) := by
  show _ ≫ x.1.asHom ▷ B ▷ A = x.1.asHom ▷ A ▷ B ≫ _
  simp only [swapLast, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]

section Lantern

variable (θ : 𝟭 C ≅ 𝟭 C) [RigidCategory C] (hθ : IsRibbon θ) (P Q S : C)
include hθ

/-- **The lantern** among automorphisms. -/
theorem lantern_units :
    twistUnit θ ((P ⊗ Q) ⊗ S) * onLeft _ S (onLeft P Q (twistUnit θ P)) *
        onLeft _ S (onRight P Q (twistUnit θ Q)) * onRight (P ⊗ Q) S (twistUnit θ S) =
      onLeft _ S (twistUnit θ (P ⊗ Q)) *
        carry (swapFirst P Q S).symm (onRight Q _ (twistUnit θ (P ⊗ S))) *
        carry (α_ P Q S).symm (onRight P _ (twistUnit θ (Q ⊗ S))) := by
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  have htn : ∀ {X Y : C} (f : X ⟶ Y), f ≫ t Y = t X ≫ f := fun f => by
    subst ht; exact θ.hom.naturality f
  have h := twist_lantern (t := t) htn (fun X Y => by subst ht; exact hθ.1 X Y) P Q S
  have hu : ∀ X : C, (twistUnit θ X).1.asHom = t X := fun X => by subst ht; rfl
  refine units_ext ?_
  simp only [mul_asHom, onLeft_val, onRight_val, carry_val, hu, End.asHom, Category.assoc,
    swapFirst, Iso.symm_inv, Iso.symm_hom, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  rw [show ∀ {T : C} (a : (P ⊗ Q) ⊗ S ⟶ T), (P ⊗ Q) ◁ t S ≫ (P ◁ t Q) ▷ S ≫ (t P ▷ Q) ▷ S ≫ a =
      ((t P ⊗ₘ t Q) ⊗ₘ t S) ≫ a from fun a => by
    rw [MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def' (t P)]
    simp, htn, h]
  simp only [skipUnder, monoidalComp]
  monoidal

/-- **The lantern** among automorphisms, second form. -/
theorem lantern_units' :
    twistUnit θ ((P ⊗ Q) ⊗ S) * onLeft _ S (onLeft P Q (twistUnit θ P)) *
        onLeft _ S (onRight P Q (twistUnit θ Q)) * onRight (P ⊗ Q) S (twistUnit θ S) =
      onLeft _ S (twistUnit θ (P ⊗ Q)) *
        carry (α_ P Q S).symm (onRight P _ (twistUnit θ (Q ⊗ S))) *
        carry (swapLast P Q S).symm (onLeft _ Q (twistUnit θ (P ⊗ S))) := by
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  have htn : ∀ {X Y : C} (f : X ⟶ Y), f ≫ t Y = t X ≫ f := fun f => by
    subst ht; exact θ.hom.naturality f
  have h := twist_lantern' (t := t) htn (fun X Y => by subst ht; exact hθ.1 X Y) P Q S
  have hu : ∀ X : C, (twistUnit θ X).1.asHom = t X := fun X => by subst ht; rfl
  refine units_ext ?_
  simp only [mul_asHom, onLeft_val, onRight_val, carry_val, hu, End.asHom, Category.assoc, swapLast,
    Iso.symm_inv, Iso.symm_hom, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  rw [show ∀ {T : C} (a : (P ⊗ Q) ⊗ S ⟶ T), (P ⊗ Q) ◁ t S ≫ (P ◁ t Q) ▷ S ≫ (t P ▷ Q) ▷ S ≫ a =
      ((t P ⊗ₘ t Q) ⊗ₘ t S) ≫ a from fun a => by
    rw [MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def' (t P)]
    simp, htn, h]
  simp only [skipOver, monoidalComp]
  monoidal

end Lantern

end Lyubashenko.MappingClass
