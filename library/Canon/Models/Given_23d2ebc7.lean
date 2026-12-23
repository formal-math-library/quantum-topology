import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.Algebra.Basic

namespace Given_23d2ebc7

namespace GivenExample

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

end GivenExample

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace GivenExample
namespace Sol

/-- Objects of the hom-2-category: translations of `ℤ`, a monoid under composition
whose associativity and unit laws hold definitionally. -/
structure O : Type where
  f : ℤ → ℤ
  h : ∀ x, f x = x + f 0

def O.one : O := ⟨fun x => x, fun x => by simp⟩

def O.mul (f g : O) : O :=
  ⟨fun x => f.f (g.f x), fun x => by rw [f.h (g.f x), g.h x, f.h (g.f 0)]; ring⟩

def O.shift : O := ⟨fun x => x + 1, fun x => by simp⟩

/-- The degree of a translation. -/
def O.deg (f : O) : ℤ := f.f 0

theorem O.deg_one : O.one.deg = 0 := rfl

theorem O.deg_mul (f g : O) : (f.mul g).deg = f.deg + g.deg := by
  show f.f (g.f 0) = f.f 0 + g.f 0
  rw [f.h (g.f 0)]; ring

theorem O.deg_shift : O.shift.deg = 1 := rfl

/-- 1-cells: self-maps of `Bool`, a monoid under composition with definitional laws. -/
def A : Type := Bool → Bool

def A.one : A := fun b => b
def A.mul (f g : A) : A := fun b => g (f b)
def A.not : A := fun b => !b

theorem A.one_ne_not : A.one ≠ A.not := fun h => by
  have := congrFun h true
  simp [A.one, A.not] at this

/-- The category structure on 1-cells: all hom-spaces are `ℚ`, composed by multiplication. -/
instance catA : Category.{0, 0} A where
  Hom _ _ := ℚ
  id _ := (1 : ℚ)
  comp s t := (s * t : ℚ)
  id_comp := one_mul
  comp_id := mul_one
  assoc := mul_assoc

theorem q1 (η : ℚ) : η = 1 * (η * 1) := by ring

/-- The (strict) 2-category structure on `O`. -/
instance bicat : Bicategory.{0, 0} O where
  Hom _ _ := A
  id _ := A.one
  comp f g := A.mul f g
  homCategory _ _ := catA
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; exact q1 _
  comp_whiskerLeft := by intros; exact q1 _
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; exact q1 _
  whiskerRight_comp := by intros; exact q1 _
  whisker_assoc := by intros; exact q1 _
  whisker_exchange := by intros; exact mul_comm (_ : ℚ) _
  pentagon := by intros; exact (by norm_num : (1 : ℚ) * (1 * 1) = 1 * 1)
  triangle := by intros; exact (by norm_num : (1 : ℚ) * 1 = 1)

instance strictO : Bicategory.Strict O where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- View a 3-morphism as a rational number. -/
abbrev val {a b : A} (η : a ⟶ b) : ℚ := η

theorem eqToHom_val {a b : A} (h : a = b) : val (eqToHom h) = 1 := by
  subst h; rfl

/-- The scalars `2 ^ n`. -/
def sc (n : ℤ) : ℚ := (2 : ℚ) ^ n

theorem sc_zero : sc 0 = 1 := zpow_zero _
theorem sc_add (m n : ℤ) : sc (m + n) = sc m * sc n := zpow_add₀ two_ne_zero m n
theorem sc_mul_neg (n : ℤ) : sc n * sc (-n) = 1 := by rw [← sc_add, add_neg_cancel, sc_zero]
theorem sc_neg_mul (n : ℤ) : sc (-n) * sc n = 1 := by rw [← sc_add, neg_add_cancel, sc_zero]
theorem sc_conj (x : ℚ) (n : ℤ) : x = sc n * (x * sc (-n)) := by
  rw [mul_comm x, ← mul_assoc, sc_mul_neg, one_mul]

/-- The invertible 3-morphism given by the scalar `2 ^ n`. -/
def scIso (a b : A) (n : ℤ) : a ≅ b where
  hom := sc n
  inv := sc (-n)
  hom_inv_id := sc_mul_neg n
  inv_hom_id := sc_neg_mul n

/-- The exponent of the composition cell at `X ⟶ Y ⟶ Z`. -/
def ee (X Y Z : O × O) : ℤ := (Z.1.deg - Y.1.deg) * (Y.2.deg - X.2.deg)

theorem ee_cocycle (P0 P1 P2 P3 : O × O) :
    ee P0 P2 P3 + (ee P0 P1 P2 + (-ee P1 P2 P3 + -ee P0 P1 P3)) = 0 := by
  unfold ee; ring

theorem ee_left (P0 P1 : O × O) : ee P0 P0 P1 = 0 := by unfold ee; ring
theorem ee_right (P0 P1 : O × O) : ee P0 P1 P1 = 0 := by unfold ee; ring

/-- The composition of the Gray category. -/
def compPF : O × O ⥤ᵖ O where
  obj X := X.1.mul X.2
  map f := A.mul f.1 f.2
  map₂ η := val η.1 * val η.2
  map₂_id := by
    intros
    exact (by norm_num : (1 : ℚ) * 1 = 1)
  map₂_comp := by
    intro a b f g h η θ
    exact (mul_mul_mul_comm (val η.1) (val θ.1) (val η.2) (val θ.2))
  mapId _ := Iso.refl _
  mapComp {X Y Z} _ _ := scIso _ _ (ee X Y Z)
  map₂_whisker_left := by
    intro a b c f g h η
    exact sc_conj (val η.1 * val η.2) (ee a b c)
  map₂_whisker_right := by
    intro a b c f g η h
    exact sc_conj (val η.1 * val η.2) (ee a b c)
  map₂_associator := by
    intro a b c d f g h
    show (1 : ℚ) * 1 = sc (ee a c d) * (sc (ee a b c) * (1 * (sc (-ee b c d) * sc (-ee a b d))))
    rw [one_mul, one_mul, ← sc_add, ← sc_add, ← sc_add, ee_cocycle, sc_zero]
  map₂_left_unitor := by
    intro a b f
    show (1 : ℚ) * 1 = sc (ee a a b) * (1 * 1)
    rw [ee_left, sc_zero]; norm_num
  map₂_right_unitor := by
    intro a b f
    show (1 : ℚ) * 1 = sc (ee a b b) * (1 * 1)
    rw [ee_right, sc_zero]; norm_num

theorem compPF_isCubical : compPF.IsCubical := by
  refine ⟨fun x => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro a a' b b' b'' f g₁ g₂
    refine ⟨rfl, Iso.ext ?_⟩
    show sc (ee (a, b) (a', b') (a', b'')) = 1
    have : ee (a, b) (a', b') (a', b'') = 0 := by unfold ee; ring
    rw [this, sc_zero]
  · intro a a' a'' b b' f₁ f₂ g
    refine ⟨rfl, Iso.ext ?_⟩
    show sc (ee (a, b) (a', b) (a'', b')) = 1
    have : ee (a, b) (a', b) (a'', b') = 0 := by unfold ee; ring
    rw [this, sc_zero]

section Ext

universe w₁ w₂ v₁ v₂ u₁ u₂

/-- Two pseudofunctors with the same action on objects and 1-cells are equal as soon as
their actions on 2-cells and their unit and composition cells agree. -/
theorem pseudofunctor_ext {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂}
    [Bicategory.{w₂, v₂} C] (F G : B ⥤ᵖ C)
    (h₁ : F.toPrefunctor = G.toPrefunctor)
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), HEq (F.map₂ η) (G.map₂ η))
    (h₃ : ∀ a : B, HEq (F.mapId a).hom (G.mapId a).hom)
    (h₄ : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), HEq (F.mapComp f g).hom (G.mapComp f g).hom) :
    F = G := by
  rcases F with ⟨⟨⟨⟨Fobj, Fmap⟩, Fmap₂⟩, Fid, Fcomp⟩, FmapId, FmapComp, F1, F2, F3, F4, F5⟩
  rcases G with ⟨⟨⟨⟨Gobj, Gmap⟩, Gmap₂⟩, Gid, Gcomp⟩, GmapId, GmapComp, G1, G2, G3, G4, G5⟩
  cases h₁
  have e₂ : @Fmap₂ = @Gmap₂ := by
    funext a b f g η
    exact eq_of_heq (h₂ η)
  cases e₂
  have e₃ : FmapId = GmapId := by
    funext a
    exact Iso.ext (eq_of_heq (h₃ a))
  cases e₃
  have e₄ : @FmapComp = @GmapComp := by
    funext a b c f g
    exact Iso.ext (eq_of_heq (h₄ f g))
  cases e₄
  rfl

end Ext

theorem compPF_id_comp : (Bicategory.Prod.sectR O.one O).toPseudofunctor.comp compPF =
    Pseudofunctor.id O := by
  apply pseudofunctor_ext
  · rfl
  · intro a b f g η
    refine heq_of_eq ?_
    exact one_mul (val η)
  · intro a
    refine heq_of_eq ?_
    exact (by norm_num : ((1 : ℚ) * 1) * 1 = 1)
  · intro a b c f g
    refine heq_of_eq ?_
    show ((1 : ℚ) * 1) * sc (ee (O.one, a) (O.one, b) (O.one, c)) = 1
    have : ee (O.one, a) (O.one, b) (O.one, c) = 0 := by unfold ee; ring
    rw [this, sc_zero]; norm_num

theorem compPF_comp_id : (Bicategory.Prod.sectL O O.one).toPseudofunctor.comp compPF =
    Pseudofunctor.id O := by
  apply pseudofunctor_ext
  · rfl
  · intro a b f g η
    refine heq_of_eq ?_
    exact mul_one (val η)
  · intro a
    refine heq_of_eq ?_
    exact (by norm_num : ((1 : ℚ) * 1) * 1 = 1)
  · intro a b c f g
    refine heq_of_eq ?_
    show ((1 : ℚ) * 1) * sc (ee (a, O.one) (b, O.one) (c, O.one)) = 1
    have : ee (a, O.one) (b, O.one) (c, O.one) = 0 := by unfold ee; ring
    rw [this, sc_zero]; norm_num

theorem ee_assoc (a b c : (O × O) × O) :
    ee a.1 b.1 c.1 + ee (a.1.1.mul a.1.2, a.2) (b.1.1.mul b.1.2, b.2) (c.1.1.mul c.1.2, c.2) =
      ee (a.1.2, a.2) (b.1.2, b.2) (c.1.2, c.2) +
        ee (a.1.1, a.1.2.mul a.2) (b.1.1, b.1.2.mul b.2) (c.1.1, c.1.2.mul c.2) := by
  unfold ee
  simp only [O.deg_mul]
  ring

theorem compPF_assoc : ((compPF.prod (Pseudofunctor.id O)).comp compPF) =
    (Bicategory.Prod.reassoc O O O).toPseudofunctor.comp
      (((Pseudofunctor.id O).prod compPF).comp compPF) := by
  apply pseudofunctor_ext
  · rfl
  · intro a b f g η
    refine heq_of_eq ?_
    exact mul_assoc (val η.1.1) (val η.1.2) (val η.2)
  · intro a
    refine heq_of_eq ?_
    exact (by norm_num : ((1 : ℚ) * 1) * 1 = (1 * (1 * 1)) * ((1 * 1) * 1))
  · intro a b c f g
    refine heq_of_eq ?_
    show (sc (ee a.1 b.1 c.1) * 1) *
        sc (ee (a.1.1.mul a.1.2, a.2) (b.1.1.mul b.1.2, b.2) (c.1.1.mul c.1.2, c.2)) =
      ((1 : ℚ) * (1 * 1)) * ((1 * sc (ee (a.1.2, a.2) (b.1.2, b.2) (c.1.2, c.2))) *
        sc (ee (a.1.1, a.1.2.mul a.2) (b.1.1, b.1.2.mul b.2) (c.1.1, c.1.2.mul c.2)))
    rw [mul_one, one_mul, one_mul, one_mul, one_mul, ← sc_add, ← sc_add, ee_assoc]

instance preA : Preadditive A where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℚ)
  add_comp := by intros; exact add_mul (_ : ℚ) _ _
  comp_add := by intros; exact mul_add (_ : ℚ) _ _

instance linA : Linear ℚ A where
  homModule _ _ := inferInstanceAs (Module ℚ ℚ)
  smul_comp := by intros; exact smul_mul_assoc (_ : ℚ) (_ : ℚ) (_ : ℚ)
  comp_smul := by intros; exact mul_smul_comm (_ : ℚ) (_ : ℚ) (_ : ℚ)

end Sol

end GivenExample

end Given_23d2ebc7
