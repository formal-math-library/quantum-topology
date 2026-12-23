/-
The tangent space of the variety of constraints at a multifusion point.
-/
import Canon.Lemmas.Ocneanu.Rigidity
import Canon.Lemmas.Ocneanu.Constraint
import Canon.Lemmas.Ocneanu.GaugeSpace

/-!
# Tangent vectors to the constraints are tangent to the gauge orbit

Let `x` be constraints on the tensor product of `C` whose monoidal category `Twisted x` is
multifusion.  A natural family `v = (a, l, r)` that satisfies the pentagon and triangle
identities linearised at `x`, at the representatives of the classes of simple objects, is the
derivative of the gauge action at `x` in the direction of some gauge `η`
(`TensorCat.Ocneanu.exists_gauge_of_linearised`).

The defects of the linearised pentagon and triangle identities of a first-order change of the
constraints are natural in all their variables (`Change.pentagonDefect_naturality`,
`Change.triangleDefect_naturality`).  Natural families on a semisimple locally finite category
that agree at the representatives of the classes of simple objects are equal
(`eq_of_forall_out₄`, `eq_of_forall_out_triangle`), so a change that satisfies the linearised
identities at the representatives is a cocycle (`Change.isCocycle_of_forall_out`).
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

section Defect

omit [Preadditive C] in
/-- A commutative square, tensored on the right with a morphism, in the form used to move a
tensor product of morphisms across a right whiskering. -/
private theorem tensorHom_comp_whiskerRight_of_eq {X X' Y Y' Z Z' : C} {A : X ⟶ X'}
    {g : X' ⟶ Y'} {h : X ⟶ Y} {B : Y ⟶ Y'} (e : A ≫ g = h ≫ B) (f : Z ⟶ Z') :
    (A ⊗ₘ f) ≫ g ▷ Z' = h ▷ Z ≫ (B ⊗ₘ f) := by
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, e,
    Category.comp_id, Category.id_comp]

omit [Preadditive C] in
/-- A commutative square, tensored on the left with a morphism, in the form used to move a
tensor product of morphisms across a left whiskering. -/
private theorem tensorHom_comp_whiskerLeft_of_eq {X X' Y Y' Z Z' : C} {A : X ⟶ X'}
    {g : X' ⟶ Y'} {h : X ⟶ Y} {B : Y ⟶ Y'} (e : A ≫ g = h ≫ B) (f : Z ⟶ Z') :
    (f ⊗ₘ A) ≫ Z' ◁ g = Z ◁ h ≫ (f ⊗ₘ B) := by
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, e,
    Category.comp_id, Category.id_comp]

/-- The defect of the linearised pentagon identity of a first-order change of the constraints:
the difference of the two sides. -/
def Change.pentagonDefect (c : Change C) (W X Y Z : C) :
    ((W ⊗ X) ⊗ Y) ⊗ Z ⟶ W ⊗ (X ⊗ (Y ⊗ Z)) :=
  c.a W X Y ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom +
      (α_ W X Y).hom ▷ Z ≫ c.a W (X ⊗ Y) Z ≫ W ◁ (α_ X Y Z).hom +
      (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ c.a X Y Z -
    (c.a (W ⊗ X) Y Z ≫ (α_ W X (Y ⊗ Z)).hom + (α_ (W ⊗ X) Y Z).hom ≫ c.a W X (Y ⊗ Z))

/-- The defect of the linearised triangle identity of a first-order change of the constraints:
the difference of the two sides. -/
def Change.triangleDefect (c : Change C) (X Y : C) : (X ⊗ 𝟙_ C) ⊗ Y ⟶ X ⊗ Y :=
  c.a X (𝟙_ C) Y ≫ X ◁ (λ_ Y).hom + (α_ X (𝟙_ C) Y).hom ≫ X ◁ c.l Y - c.r X ▷ Y

/-- The defect of the linearised pentagon identity is natural in its four variables. -/
theorem Change.pentagonDefect_naturality (c : Change C) {W W' X X' Y Y' Z Z' : C}
    (f₁ : W ⟶ W') (f₂ : X ⟶ X') (f₃ : Y ⟶ Y') (f₄ : Z ⟶ Z') :
    (((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ⊗ₘ f₄) ≫ c.pentagonDefect W' X' Y' Z' =
      c.pentagonDefect W X Y Z ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ (f₃ ⊗ₘ f₄))) := by
  have ha1 := tensorHom_comp_whiskerRight_of_eq (c.a_naturality f₁ f₂ f₃) f₄
  have hα1 := tensorHom_comp_whiskerRight_of_eq (associator_naturality f₁ f₂ f₃) f₄
  have ha2 := c.a_naturality f₁ (f₂ ⊗ₘ f₃) f₄
  have hα2 := associator_naturality f₁ (f₂ ⊗ₘ f₃) f₄
  have ha3 := tensorHom_comp_whiskerLeft_of_eq (c.a_naturality f₂ f₃ f₄) f₁
  have hα3 := tensorHom_comp_whiskerLeft_of_eq (associator_naturality f₂ f₃ f₄) f₁
  have ha4 := c.a_naturality (f₁ ⊗ₘ f₂) f₃ f₄
  have hα4 := associator_naturality (f₁ ⊗ₘ f₂) f₃ f₄
  have ha5 := c.a_naturality f₁ f₂ (f₃ ⊗ₘ f₄)
  have hα5 := associator_naturality f₁ f₂ (f₃ ⊗ₘ f₄)
  unfold Change.pentagonDefect
  simp only [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.add_comp,
    Preadditive.sub_comp, Category.assoc]
  simp only [reassoc_of% ha1, reassoc_of% hα1, reassoc_of% ha2, reassoc_of% hα2, ha3, hα3,
    reassoc_of% ha4, reassoc_of% hα4, ha5, hα5]

/-- The defect of the linearised triangle identity is natural in its two variables. -/
theorem Change.triangleDefect_naturality (c : Change C) {X X' Y Y' : C} (f : X ⟶ X')
    (g : Y ⟶ Y') :
    ((f ▷ 𝟙_ C) ⊗ₘ g) ≫ c.triangleDefect X' Y' = c.triangleDefect X Y ≫ (f ⊗ₘ g) := by
  rw [← tensorHom_id]
  have hlam : (𝟙 (𝟙_ C) ⊗ₘ g) ≫ (λ_ Y').hom = (λ_ Y).hom ≫ g := by
    rw [id_tensorHom, leftUnitor_naturality]
  have hl : (𝟙 (𝟙_ C) ⊗ₘ g) ≫ c.l Y' = c.l Y ≫ g := by
    rw [id_tensorHom, c.l_naturality]
  have hr : (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ c.r X' = c.r X ≫ f := by
    rw [tensorHom_id, c.r_naturality]
  have h1 := c.a_naturality f (𝟙 (𝟙_ C)) g
  have h2 := tensorHom_comp_whiskerLeft_of_eq hlam f
  have h3 := associator_naturality f (𝟙 (𝟙_ C)) g
  have h4 := tensorHom_comp_whiskerLeft_of_eq hl f
  have h5 := tensorHom_comp_whiskerRight_of_eq hr g
  unfold Change.triangleDefect
  simp only [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.add_comp,
    Preadditive.sub_comp, Category.assoc]
  simp only [reassoc_of% h1, h2, reassoc_of% h3, h4, h5]

end Defect

section Cocycle

variable (k : Type w) [Field k] [Linear k C] [IsLocallyFinite k C] [MonoidalPreadditive C]
  [IsSemisimple C]

include k in
/-- In a semisimple locally finite category a first-order change of the constraints that
satisfies the linearised pentagon and triangle identities at the representatives of the classes
of simple objects is a cocycle. -/
theorem Change.isCocycle_of_forall_out (c : Change C)
    (hpent : ∀ a b c' d : SimpleClass C, c.pentagonDefect a.out b.out c'.out d.out = 0)
    (htri : ∀ a b : SimpleClass C, c.triangleDefect a.out b.out = 0) : c.IsCocycle where
  pentagon W X Y Z := sub_eq_zero.mp
    (eq_of_forall_out₄ k c.pentagonDefect (fun _ _ _ _ => 0) c.pentagonDefect_naturality
      (fun _ _ _ _ => by rw [Limits.comp_zero, Limits.zero_comp]) hpent W X Y Z)
  triangle X Y := sub_eq_zero.mp
    (eq_of_forall_out_triangle k c.triangleDefect (fun _ _ => 0) c.triangleDefect_naturality
      (fun _ _ => by rw [Limits.comp_zero, Limits.zero_comp]) htri X Y)

end Cocycle

/-- A first-order change of the constraints of `C`, read as a first-order change of the
constraints of the category `Twisted x`, which has the same tensor product. -/
def Change.toTwisted (x : Constraint C) (v : Change C) : Change (Twisted x) where
  a := v.a
  l := v.l
  r := v.r
  a_naturality := v.a_naturality
  l_naturality := v.l_naturality
  r_naturality := v.r_naturality

/-- A first-order gauge of the category `Twisted x`, read as a first-order gauge of `C`, which
has the same tensor product. -/
def Gauge.ofTwisted (x : Constraint C) (g : Gauge (Twisted x)) : Gauge C where
  m := g.m
  e := g.e
  m_naturality := g.m_naturality

/-- Right whiskering commutes with negation. -/
private theorem neg_whiskerRight_eq [MonoidalPreadditive C] {X Y : C} (f : X ⟶ Y) (Z : C) :
    (-f) ▷ Z = -(f ▷ Z) :=
  eq_neg_of_add_eq_zero_left (by
    rw [← MonoidalPreadditive.add_whiskerRight, neg_add_cancel,
      MonoidalPreadditive.zero_whiskerRight])

/-- Left whiskering commutes with negation. -/
private theorem whiskerLeft_neg_eq [MonoidalPreadditive C] (Z : C) {X Y : C} (f : X ⟶ Y) :
    Z ◁ (-f) = -(Z ◁ f) :=
  eq_neg_of_add_eq_zero_left (by
    rw [← MonoidalPreadditive.whiskerLeft_add, neg_add_cancel,
      MonoidalPreadditive.whiskerLeft_zero])

/-- **Tangent vectors are tangent to the orbit**: infinitesimal rigidity
of the multifusion category `Twisted x`, for families that are known to satisfy the linearised
identities only at the representatives of the classes of simple objects. -/
theorem exists_gauge_of_linearised (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    [Linear k C] [MonoidalPreadditive C] (x : Constraint C) [IsMultifusion k (Twisted x)]
    (v : Change C)
    (hpent : ∀ a b c d : SimpleClass C,
      v.a a.out b.out c.out ▷ d.out ≫ (x.assoc a.out (b.out ⊗ c.out) d.out).hom ≫
          a.out ◁ (x.assoc b.out c.out d.out).hom +
        (x.assoc a.out b.out c.out).hom ▷ d.out ≫ v.a a.out (b.out ⊗ c.out) d.out ≫
          a.out ◁ (x.assoc b.out c.out d.out).hom +
        (x.assoc a.out b.out c.out).hom ▷ d.out ≫ (x.assoc a.out (b.out ⊗ c.out) d.out).hom ≫
          a.out ◁ v.a b.out c.out d.out =
      v.a (a.out ⊗ b.out) c.out d.out ≫ (x.assoc a.out b.out (c.out ⊗ d.out)).hom +
        (x.assoc (a.out ⊗ b.out) c.out d.out).hom ≫ v.a a.out b.out (c.out ⊗ d.out))
    (htri : ∀ a b : SimpleClass C,
      v.a a.out (𝟙_ C) b.out ≫ a.out ◁ (x.leftUnitor b.out).hom +
        (x.assoc a.out (𝟙_ C) b.out).hom ≫ a.out ◁ v.l b.out = v.r a.out ▷ b.out) :
    ∃ η : Gauge C,
      (∀ X Y Z : C, v.a X Y Z =
        η.m X Y ▷ Z ≫ (x.assoc X Y Z).hom + η.m (X ⊗ Y) Z ≫ (x.assoc X Y Z).hom -
          (x.assoc X Y Z).hom ≫ η.m X (Y ⊗ Z) - (x.assoc X Y Z).hom ≫ X ◁ η.m Y Z) ∧
      (∀ X : C, v.l X =
        η.e ▷ X ≫ (x.leftUnitor X).hom + η.m (𝟙_ C) X ≫ (x.leftUnitor X).hom) ∧
      ∀ X : C, v.r X =
        X ◁ η.e ≫ (x.rightUnitor X).hom + η.m X (𝟙_ C) ≫ (x.rightUnitor X).hom := by
  have hss : IsSemisimple (Twisted x) := IsMultifusion.toIsSemisimple (k := k)
  have hc : (v.toTwisted x).IsCocycle :=
    Change.isCocycle_of_forall_out (C := Twisted x) k (v.toTwisted x)
      (fun a b c d => sub_eq_zero.mpr (hpent a b c d)) (fun a b => sub_eq_zero.mpr (htri a b))
  obtain ⟨g', hg⟩ := exists_gauge_of_isCocycle k (v.toTwisted x) hc
  have ha : ∀ X Y Z : C,
      (Gauge.ofTwisted x g').m X Y ▷ Z ≫ (x.assoc X Y Z).hom +
          (Gauge.ofTwisted x g').m (X ⊗ Y) Z ≫ (x.assoc X Y Z).hom + v.a X Y Z =
        (x.assoc X Y Z).hom ≫ X ◁ (Gauge.ofTwisted x g').m Y Z +
          (x.assoc X Y Z).hom ≫ (Gauge.ofTwisted x g').m X (Y ⊗ Z) := hg.a_eq
  have hl : ∀ X : C,
      (Gauge.ofTwisted x g').e ▷ X ≫ (x.leftUnitor X).hom +
        (Gauge.ofTwisted x g').m (𝟙_ C) X ≫ (x.leftUnitor X).hom + v.l X = 0 := hg.l_eq
  have hr : ∀ X : C,
      X ◁ (Gauge.ofTwisted x g').e ≫ (x.rightUnitor X).hom +
        (Gauge.ofTwisted x g').m X (𝟙_ C) ≫ (x.rightUnitor X).hom + v.r X = 0 := hg.r_eq
  generalize Gauge.ofTwisted x g' = g at ha hl hr
  refine ⟨⟨fun X Y => -g.m X Y, -g.e, fun f f' => ?_⟩, fun X Y Z => ?_, fun X => ?_,
    fun X => ?_⟩
  · rw [Preadditive.comp_neg, g.m_naturality, Preadditive.neg_comp]
  · simp only [neg_whiskerRight_eq, whiskerLeft_neg_eq, Preadditive.neg_comp,
      Preadditive.comp_neg]
    rw [eq_sub_of_add_eq' (ha X Y Z)]
    abel
  · simp only [neg_whiskerRight_eq, Preadditive.neg_comp]
    rw [eq_neg_of_add_eq_zero_right (hl X)]
    abel
  · simp only [whiskerLeft_neg_eq, Preadditive.neg_comp]
    rw [eq_neg_of_add_eq_zero_right (hr X)]
    abel

end TensorCat.Ocneanu
