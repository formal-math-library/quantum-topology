/-
The vector space of first-order changes and the algebra of gauges.
-/
import Canon.Lemmas.Ocneanu.KeyLemma
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# The space of changes of the constraints and the algebra of gauges

For a `k`-linear monoidal category `C` the natural families `(a, l, r)` of
`TensorCat.Ocneanu.Change C` form a `k`-module, and the gauges `(m, e)` of
`TensorCat.Ocneanu.Gauge C` form a `k`-algebra under composition.  A pair of gauges acts on the
changes by `TensorCat.Ocneanu.gaugeAct`; for a unit `u` of the algebra of gauges
`gaugeAct (u, u⁻¹, x)` is the constraint `x` transported along the identity functor with the
tensor structure `u`.
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

namespace Change

/-- The zero change: all its components are zero. -/
instance : Zero (Change C) where
  zero := { a := fun _ _ _ => 0, l := fun _ => 0, r := fun _ => 0
            a_naturality := by simp, l_naturality := by simp, r_naturality := by simp }

/-- The sum of two changes, formed component by component. -/
instance : Add (Change C) where
  add c d :=
    { a := fun X Y Z => c.a X Y Z + d.a X Y Z
      l := fun X => c.l X + d.l X
      r := fun X => c.r X + d.r X
      a_naturality := by
        intros; rw [Preadditive.comp_add, c.a_naturality, d.a_naturality, Preadditive.add_comp]
      l_naturality := by
        intros; rw [Preadditive.comp_add, c.l_naturality, d.l_naturality, Preadditive.add_comp]
      r_naturality := by
        intros; rw [Preadditive.comp_add, c.r_naturality, d.r_naturality, Preadditive.add_comp] }

/-- The negative of a change, formed component by component. -/
instance : Neg (Change C) where
  neg c :=
    { a := fun X Y Z => -c.a X Y Z
      l := fun X => -c.l X
      r := fun X => -c.r X
      a_naturality := by intros; rw [Preadditive.comp_neg, c.a_naturality, Preadditive.neg_comp]
      l_naturality := by intros; rw [Preadditive.comp_neg, c.l_naturality, Preadditive.neg_comp]
      r_naturality := by intros; rw [Preadditive.comp_neg, c.r_naturality, Preadditive.neg_comp] }

/-- The difference of two changes, formed component by component. -/
instance : Sub (Change C) where
  sub c d :=
    { a := fun X Y Z => c.a X Y Z - d.a X Y Z
      l := fun X => c.l X - d.l X
      r := fun X => c.r X - d.r X
      a_naturality := by
        intros; rw [Preadditive.comp_sub, c.a_naturality, d.a_naturality, Preadditive.sub_comp]
      l_naturality := by
        intros; rw [Preadditive.comp_sub, c.l_naturality, d.l_naturality, Preadditive.sub_comp]
      r_naturality := by
        intros; rw [Preadditive.comp_sub, c.r_naturality, d.r_naturality, Preadditive.sub_comp] }

/-- The multiple of a change by a scalar, formed component by component. -/
instance [Linear k C] : SMul k (Change C) where
  smul t c :=
    { a := fun X Y Z => t • c.a X Y Z
      l := fun X => t • c.l X
      r := fun X => t • c.r X
      a_naturality := by intros; rw [Linear.comp_smul, c.a_naturality, Linear.smul_comp]
      l_naturality := by intros; rw [Linear.comp_smul, c.l_naturality, Linear.smul_comp]
      r_naturality := by intros; rw [Linear.comp_smul, c.r_naturality, Linear.smul_comp] }

/-- The associator component of the zero change is zero. -/
@[simp] theorem zero_a (X Y Z : C) : (0 : Change C).a X Y Z = 0 := rfl
/-- The left unitor component of the zero change is zero. -/
@[simp] theorem zero_l (X : C) : (0 : Change C).l X = 0 := rfl
/-- The right unitor component of the zero change is zero. -/
@[simp] theorem zero_r (X : C) : (0 : Change C).r X = 0 := rfl
/-- The associator component of a sum of changes is the sum of the components. -/
@[simp] theorem add_a (c d : Change C) (X Y Z : C) : (c + d).a X Y Z = c.a X Y Z + d.a X Y Z := rfl
/-- The left unitor component of a sum of changes is the sum of the components. -/
@[simp] theorem add_l (c d : Change C) (X : C) : (c + d).l X = c.l X + d.l X := rfl
/-- The right unitor component of a sum of changes is the sum of the components. -/
@[simp] theorem add_r (c d : Change C) (X : C) : (c + d).r X = c.r X + d.r X := rfl
/-- The associator component of the negative of a change is the negative of the component. -/
@[simp] theorem neg_a (c : Change C) (X Y Z : C) : (-c).a X Y Z = -c.a X Y Z := rfl
/-- The left unitor component of the negative of a change is the negative of the component. -/
@[simp] theorem neg_l (c : Change C) (X : C) : (-c).l X = -c.l X := rfl
/-- The right unitor component of the negative of a change is the negative of the component. -/
@[simp] theorem neg_r (c : Change C) (X : C) : (-c).r X = -c.r X := rfl
/-- The associator component of a difference of changes is the difference of the components. -/
@[simp] theorem sub_a (c d : Change C) (X Y Z : C) : (c - d).a X Y Z = c.a X Y Z - d.a X Y Z := rfl
/-- The left unitor component of a difference of changes is the difference of the components. -/
@[simp] theorem sub_l (c d : Change C) (X : C) : (c - d).l X = c.l X - d.l X := rfl
/-- The right unitor component of a difference of changes is the difference of the components. -/
@[simp] theorem sub_r (c d : Change C) (X : C) : (c - d).r X = c.r X - d.r X := rfl
/-- The associator component of a scalar multiple of a change is the multiple of the component. -/
@[simp] theorem smul_a [Linear k C] (t : k) (c : Change C) (X Y Z : C) :
    (t • c).a X Y Z = t • c.a X Y Z := rfl
/-- The left unitor component of a scalar multiple of a change is the multiple of the component. -/
@[simp] theorem smul_l [Linear k C] (t : k) (c : Change C) (X : C) : (t • c).l X = t • c.l X := rfl
/-- The right unitor component of a scalar multiple of a change is the multiple of the component.
-/
@[simp] theorem smul_r [Linear k C] (t : k) (c : Change C) (X : C) : (t • c).r X = t • c.r X := rfl

/-- The changes form an additive commutative group. -/
instance : AddCommGroup (Change C) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The changes form a vector space over the ground field. -/
instance [Linear k C] : Module k (Change C) where
  one_smul c := by ext <;> simp
  mul_smul s t c := by ext <;> simp [mul_smul]
  smul_zero t := by ext <;> simp
  smul_add t c d := by ext <;> simp
  add_smul s t c := by ext <;> simp [add_smul]
  zero_smul c := by ext <;> simp

/-- The component of the change of the associator at three objects, as a linear map. -/
def aHom (k : Type w) [Field k] [Linear k C] (X Y Z : C) :
    Change C →ₗ[k] ((X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)) where
  toFun c := c.a X Y Z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The component of the change of the left unitor at an object, as a linear map. -/
def lHom (k : Type w) [Field k] [Linear k C] (X : C) : Change C →ₗ[k] (𝟙_ C ⊗ X ⟶ X) where
  toFun c := c.l X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The component of the change of the right unitor at an object, as a linear map. -/
def rHom (k : Type w) [Field k] [Linear k C] (X : C) : Change C →ₗ[k] (X ⊗ 𝟙_ C ⟶ X) where
  toFun c := c.r X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Change

namespace Gauge

/-- The zero gauge: all its components are zero. -/
instance : Zero (Gauge C) where
  zero := { m := fun _ _ => 0, e := 0, m_naturality := by simp }

/-- The unit gauge: all its components are identities. -/
instance : One (Gauge C) where
  one := { m := fun _ _ => 𝟙 _, e := 𝟙 _, m_naturality := by simp }

/-- The sum of two gauges, formed component by component. -/
instance : Add (Gauge C) where
  add g h :=
    { m := fun X Y => g.m X Y + h.m X Y
      e := g.e + h.e
      m_naturality := by
        intros; rw [Preadditive.comp_add, g.m_naturality, h.m_naturality, Preadditive.add_comp] }

/-- The negative of a gauge, formed component by component. -/
instance : Neg (Gauge C) where
  neg g :=
    { m := fun X Y => -g.m X Y
      e := -g.e
      m_naturality := by intros; rw [Preadditive.comp_neg, g.m_naturality, Preadditive.neg_comp] }

/-- The difference of two gauges, formed component by component. -/
instance : Sub (Gauge C) where
  sub g h :=
    { m := fun X Y => g.m X Y - h.m X Y
      e := g.e - h.e
      m_naturality := by
        intros; rw [Preadditive.comp_sub, g.m_naturality, h.m_naturality, Preadditive.sub_comp] }

/-- The product of two gauges is their composite, the first factor first. -/
instance : Mul (Gauge C) where
  mul g h :=
    { m := fun X Y => g.m X Y ≫ h.m X Y
      e := g.e ≫ h.e
      m_naturality := by
        intros; rw [reassoc_of% g.m_naturality, h.m_naturality, Category.assoc] }

/-- The multiple of a gauge by a scalar, formed component by component. -/
instance [Linear k C] : SMul k (Gauge C) where
  smul t g :=
    { m := fun X Y => t • g.m X Y
      e := t • g.e
      m_naturality := by intros; rw [Linear.comp_smul, g.m_naturality, Linear.smul_comp] }

/-- The component at two objects of the zero gauge is zero. -/
@[simp] theorem zero_m (X Y : C) : (0 : Gauge C).m X Y = 0 := rfl
/-- The component at the unit object of the zero gauge is zero. -/
@[simp] theorem zero_e : (0 : Gauge C).e = 0 := rfl
omit [Preadditive C] in
/-- The component at two objects of the unit gauge is the identity. -/
@[simp] theorem one_m (X Y : C) : (1 : Gauge C).m X Y = 𝟙 _ := rfl
omit [Preadditive C] in
/-- The component at the unit object of the unit gauge is the identity. -/
@[simp] theorem one_e : (1 : Gauge C).e = 𝟙 _ := rfl
/-- The component at two objects of a sum of gauges is the sum of the components. -/
@[simp] theorem add_m (g h : Gauge C) (X Y : C) : (g + h).m X Y = g.m X Y + h.m X Y := rfl
/-- The component at the unit object of a sum of gauges is the sum of the components. -/
@[simp] theorem add_e (g h : Gauge C) : (g + h).e = g.e + h.e := rfl
/-- The component at two objects of the negative of a gauge is the negative of the component. -/
@[simp] theorem neg_m (g : Gauge C) (X Y : C) : (-g).m X Y = -g.m X Y := rfl
/-- The component at the unit object of the negative of a gauge is the negative of the component.
-/
@[simp] theorem neg_e (g : Gauge C) : (-g).e = -g.e := rfl
/-- The component at two objects of a difference of gauges is the difference of the components. -/
@[simp] theorem sub_m (g h : Gauge C) (X Y : C) : (g - h).m X Y = g.m X Y - h.m X Y := rfl
/-- The component at the unit object of a difference of gauges is the difference of the components.
-/
@[simp] theorem sub_e (g h : Gauge C) : (g - h).e = g.e - h.e := rfl
omit [Preadditive C] in
/-- The component at two objects of a product of gauges is the composite of the components, the
first factor first. -/
@[simp] theorem mul_m (g h : Gauge C) (X Y : C) : (g * h).m X Y = g.m X Y ≫ h.m X Y := rfl
omit [Preadditive C] in
/-- The component at the unit object of a product of gauges is the composite of the components, the
first factor first. -/
@[simp] theorem mul_e (g h : Gauge C) : (g * h).e = g.e ≫ h.e := rfl
/-- The component at two objects of a scalar multiple of a gauge is the multiple of the component.
-/
@[simp] theorem smul_m [Linear k C] (t : k) (g : Gauge C) (X Y : C) :
    (t • g).m X Y = t • g.m X Y := rfl
/-- The component at the unit object of a scalar multiple of a gauge is the multiple of the
component. -/
@[simp] theorem smul_e [Linear k C] (t : k) (g : Gauge C) : (t • g).e = t • g.e := rfl

/-- The gauges form a ring, with composition as the product. -/
instance : Ring (Gauge C) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib a b c := by ext <;> simp
  right_distrib a b c := by ext <;> simp
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp

/-- The gauges form a vector space over the ground field. -/
instance [Linear k C] : Module k (Gauge C) where
  one_smul c := by ext <;> simp
  mul_smul s t c := by ext <;> simp [mul_smul]
  smul_zero t := by ext <;> simp
  smul_add t c d := by ext <;> simp
  add_smul s t c := by ext <;> simp [add_smul]
  zero_smul c := by ext <;> simp

/-- The gauges form an algebra over the ground field. -/
instance [Linear k C] : Algebra k (Gauge C) :=
  Algebra.ofModule (fun t g h => by ext <;> simp) (fun t g h => by ext <;> simp)

/-- The component of a gauge at two objects, as a linear map. -/
def mHom (k : Type w) [Field k] [Linear k C] (X Y : C) : Gauge C →ₗ[k] (X ⊗ Y ⟶ X ⊗ Y) where
  toFun g := g.m X Y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The component of a gauge at the unit object, as a linear map. -/
def eHom (k : Type w) [Field k] [Linear k C] : Gauge C →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) where
  toFun g := g.e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Gauge

omit [Preadditive C] in
/-- A component of a gauge, whiskered on the right, commutes with the tensor product of three
morphisms bracketed on the left. -/
theorem Gauge.tensorHom_comp_m_whiskerRight (g : Gauge C) {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ g.m Y₁ Y₂ ▷ Y₃ = g.m X₁ X₂ ▷ X₃ ≫ ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) := by
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    g.m_naturality, Category.comp_id, Category.id_comp]

omit [Preadditive C] in
/-- A component of a gauge, whiskered on the left, commutes with the tensor product of three
morphisms bracketed on the right. -/
theorem Gauge.tensorHom_comp_whiskerLeft_m (g : Gauge C) {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) ≫ Y₁ ◁ g.m Y₂ Y₃ = X₁ ◁ g.m X₂ X₃ ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    g.m_naturality, Category.comp_id, Category.id_comp]

/-- The action of a pair of gauges `(g, h)` on a change `x`: the associator component becomes
`g.m X Y ▷ Z ≫ g.m (X ⊗ Y) Z ≫ x.a X Y Z ≫ h.m X (Y ⊗ Z) ≫ X ◁ h.m Y Z` and the unitor
components become `g.e ▷ X ≫ g.m 𝟙 X ≫ x.l X` and `X ◁ g.e ≫ g.m X 𝟙 ≫ x.r X`.  For `h` the
inverse of `g` this is the transport of the constraints `x` along the identity functor with
the tensor structure `g`. -/
def gaugeAct (p : Gauge C × Gauge C × Change C) : Change C where
  a X Y Z := p.1.m X Y ▷ Z ≫ p.1.m (X ⊗ Y) Z ≫ p.2.2.a X Y Z ≫ p.2.1.m X (Y ⊗ Z) ≫
    X ◁ p.2.1.m Y Z
  l X := p.1.e ▷ X ≫ p.1.m (𝟙_ C) X ≫ p.2.2.l X
  r X := X ◁ p.1.e ≫ p.1.m X (𝟙_ C) ≫ p.2.2.r X
  a_naturality f₁ f₂ f₃ := by
    rw [reassoc_of% p.1.tensorHom_comp_m_whiskerRight, reassoc_of% p.1.m_naturality,
      reassoc_of% p.2.2.a_naturality, reassoc_of% p.2.1.m_naturality,
      p.2.1.tensorHom_comp_whiskerLeft_m]
    simp only [Category.assoc]
  l_naturality {X Y} f := by
    have h1 : (𝟙_ C ◁ f) ≫ p.1.e ▷ Y = p.1.e ▷ X ≫ (𝟙_ C ◁ f) := whisker_exchange _ _
    have h2 : (𝟙_ C ◁ f) ≫ p.1.m (𝟙_ C) Y = p.1.m (𝟙_ C) X ≫ (𝟙_ C ◁ f) := by
      simpa using p.1.m_naturality (𝟙 (𝟙_ C)) f
    rw [reassoc_of% h1, reassoc_of% h2, p.2.2.l_naturality]
    simp only [Category.assoc]
  r_naturality {X Y} f := by
    have h1 : (f ▷ 𝟙_ C) ≫ Y ◁ p.1.e = X ◁ p.1.e ≫ (f ▷ 𝟙_ C) := (whisker_exchange _ _).symm
    have h2 : (f ▷ 𝟙_ C) ≫ p.1.m Y (𝟙_ C) = p.1.m X (𝟙_ C) ≫ (f ▷ 𝟙_ C) := by
      simpa using p.1.m_naturality f (𝟙 (𝟙_ C))
    rw [reassoc_of% h1, reassoc_of% h2, p.2.2.r_naturality]
    simp only [Category.assoc]

omit [Preadditive C] in
/-- The associator component of the action of a pair of gauges on a change. -/
@[simp] theorem gaugeAct_a (p : Gauge C × Gauge C × Change C) (X Y Z : C) :
    (gaugeAct p).a X Y Z = p.1.m X Y ▷ Z ≫ p.1.m (X ⊗ Y) Z ≫ p.2.2.a X Y Z ≫
      p.2.1.m X (Y ⊗ Z) ≫ X ◁ p.2.1.m Y Z := rfl

omit [Preadditive C] in
/-- The left unitor component of the action of a pair of gauges on a change. -/
@[simp] theorem gaugeAct_l (p : Gauge C × Gauge C × Change C) (X : C) :
    (gaugeAct p).l X = p.1.e ▷ X ≫ p.1.m (𝟙_ C) X ≫ p.2.2.l X := rfl

omit [Preadditive C] in
/-- The right unitor component of the action of a pair of gauges on a change. -/
@[simp] theorem gaugeAct_r (p : Gauge C × Gauge C × Change C) (X : C) :
    (gaugeAct p).r X = X ◁ p.1.e ≫ p.1.m X (𝟙_ C) ≫ p.2.2.r X := rfl

omit [Preadditive C] in
/-- The trivial pair of gauges acts trivially. -/
theorem gaugeAct_one (x : Change C) : gaugeAct (1, 1, x) = x := by
  ext <;> simp

/-- The action of the units of the algebra of gauges is multiplicative. -/
theorem gaugeAct_mul (u v : (Gauge C)ˣ) (x : Change C) :
    gaugeAct (((u * v : (Gauge C)ˣ) : Gauge C), (((u * v)⁻¹ : (Gauge C)ˣ) : Gauge C), x) =
      gaugeAct ((u : Gauge C), ((u⁻¹ : (Gauge C)ˣ) : Gauge C),
        gaugeAct ((v : Gauge C), ((v⁻¹ : (Gauge C)ˣ) : Gauge C), x)) := by
  have hinv : (((u * v)⁻¹ : (Gauge C)ˣ) : Gauge C) =
      ((v⁻¹ : (Gauge C)ˣ) : Gauge C) * ((u⁻¹ : (Gauge C)ˣ) : Gauge C) := by
    rw [mul_inv_rev, Units.val_mul]
  rw [Units.val_mul, hinv]
  refine Change.ext (funext fun X => funext fun Y => funext fun Z => ?_) (funext fun X => ?_)
    (funext fun X => ?_)
  · have h₁ : (v : Gauge C).m X Y ▷ Z ≫ (u : Gauge C).m (X ⊗ Y) Z =
        (u : Gauge C).m (X ⊗ Y) Z ≫ (v : Gauge C).m X Y ▷ Z := by
      simpa only [tensorHom_id] using (u : Gauge C).m_naturality ((v : Gauge C).m X Y) (𝟙 Z)
    have h₂ : ((u⁻¹ : (Gauge C)ˣ) : Gauge C).m X (Y ⊗ Z) ≫
        X ◁ ((v⁻¹ : (Gauge C)ˣ) : Gauge C).m Y Z =
        X ◁ ((v⁻¹ : (Gauge C)ˣ) : Gauge C).m Y Z ≫
          ((u⁻¹ : (Gauge C)ˣ) : Gauge C).m X (Y ⊗ Z) := by
      simpa only [id_tensorHom] using
        (((u⁻¹ : (Gauge C)ˣ) : Gauge C).m_naturality (𝟙 X)
          (((v⁻¹ : (Gauge C)ˣ) : Gauge C).m Y Z)).symm
    simp only [gaugeAct_a, Gauge.mul_m, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [reassoc_of% h₁, reassoc_of% h₂]
  · have h₁ : (v : Gauge C).e ▷ X ≫ (u : Gauge C).m (𝟙_ C) X =
        (u : Gauge C).m (𝟙_ C) X ≫ (v : Gauge C).e ▷ X := by
      simpa only [tensorHom_id] using (u : Gauge C).m_naturality (v : Gauge C).e (𝟙 X)
    simp only [gaugeAct_l, Gauge.mul_m, Gauge.mul_e, comp_whiskerRight, Category.assoc]
    rw [reassoc_of% h₁]
  · have h₁ : X ◁ (v : Gauge C).e ≫ (u : Gauge C).m X (𝟙_ C) =
        (u : Gauge C).m X (𝟙_ C) ≫ X ◁ (v : Gauge C).e := by
      simpa only [id_tensorHom] using (u : Gauge C).m_naturality (𝟙 X) (v : Gauge C).e
    simp only [gaugeAct_r, Gauge.mul_m, Gauge.mul_e, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [reassoc_of% h₁]

section Simples

variable (k) [Linear k C] [IsLocallyFinite k C] [IsSemisimple C]

include k

omit [MonoidalCategory C] in
/-- Two natural transformations out of an additive functor on a semisimple locally finite
category are equal as soon as their components at the chosen representatives of the classes of
simple objects are equal. -/
theorem natTrans_ext_of_app_out {D : Type*} [Category D] [Preadditive D] {F G : C ⥤ D}
    [F.Additive] {τ τ' : F ⟶ G} (h : ∀ a : SimpleClass C, τ.app a.out = τ'.app a.out) :
    τ = τ' := by
  ext X
  obtain ⟨E⟩ := nonempty_decomposition_out k X
  have key : ∀ σ : F ⟶ G,
      σ.app X = ∑ j, F.map (E.π j) ≫ σ.app (E.idx j).out ≫ G.map (E.ι j) := by
    intro σ
    calc σ.app X = F.map (∑ j, E.π j ≫ E.ι j) ≫ σ.app X := by
          rw [E.total, F.map_id, Category.id_comp]
      _ = ∑ j, F.map (E.π j) ≫ σ.app (E.idx j).out ≫ G.map (E.ι j) := by
          rw [F.map_sum, Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [F.map_comp, Category.assoc, σ.naturality]
  rw [key τ, key τ']
  exact Finset.sum_congr rfl fun j _ => by rw [h]

omit [MonoidalCategory C] in
/-- Two families of morphisms `F X ⟶ G X`, natural in `X`, out of an additive functor `F` on a
semisimple locally finite category are equal as soon as they agree at the chosen representatives
of the classes of simple objects. -/
theorem eq_of_forall_out {D : Type*} [Category D] [Preadditive D] (F G : C ⥤ D) [F.Additive]
    (s t : ∀ X : C, F.obj X ⟶ G.obj X)
    (hs : ∀ {X Y : C} (f : X ⟶ Y), F.map f ≫ s Y = s X ≫ G.map f)
    (ht : ∀ {X Y : C} (f : X ⟶ Y), F.map f ≫ t Y = t X ≫ G.map f)
    (h : ∀ a : SimpleClass C, s a.out = t a.out) (X : C) : s X = t X :=
  congrArg (fun τ : F ⟶ G => τ.app X)
    (natTrans_ext_of_app_out k (τ := ⟨s, fun _ _ f => hs f⟩) (τ' := ⟨t, fun _ _ f => ht f⟩)
      h)

variable [MonoidalPreadditive C]

/-- Two natural families `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)` on a semisimple locally finite category
that agree at the chosen representatives of the classes of simple objects are equal. -/
theorem eq_of_forall_out₃ (s t : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z))
    (hs : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃),
      ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ s Y₁ Y₂ Y₃ = s X₁ X₂ X₃ ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)))
    (ht : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃),
      ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ t Y₁ Y₂ Y₃ = t X₁ X₂ X₃ ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)))
    (h : ∀ a b c : SimpleClass C, s a.out b.out c.out = t a.out b.out c.out) (X Y Z : C) :
    s X Y Z = t X Y Z := by
  have h₃ : ∀ (a b : SimpleClass C) (Z : C), s a.out b.out Z = t a.out b.out Z := fun a b =>
    eq_of_forall_out k (tensorLeft (a.out ⊗ b.out)) (tensorLeft b.out ⋙ tensorLeft a.out)
      (fun Z => s a.out b.out Z) (fun Z => t a.out b.out Z)
      (fun f => by
        have := hs (𝟙 a.out) (𝟙 b.out) f
        simp only [id_tensorHom, tensorHom_id, id_whiskerRight] at this
        exact this)
      (fun f => by
        have := ht (𝟙 a.out) (𝟙 b.out) f
        simp only [id_tensorHom, tensorHom_id, id_whiskerRight] at this
        exact this)
      (fun c => h a b c)
  have h₂ : ∀ (a : SimpleClass C) (Y Z : C), s a.out Y Z = t a.out Y Z := fun a Y Z =>
    eq_of_forall_out k (tensorLeft a.out ⋙ tensorRight Z) (tensorRight Z ⋙ tensorLeft a.out)
      (fun Y => s a.out Y Z) (fun Y => t a.out Y Z)
      (fun f => by
        have := hs (𝟙 a.out) f (𝟙 Z)
        simp only [id_tensorHom, tensorHom_id] at this
        exact this)
      (fun f => by
        have := ht (𝟙 a.out) f (𝟙 Z)
        simp only [id_tensorHom, tensorHom_id] at this
        exact this)
      (fun b => h₃ a b Z) Y
  exact eq_of_forall_out k (tensorRight Y ⋙ tensorRight Z) (tensorRight (Y ⊗ Z))
    (fun X => s X Y Z) (fun X => t X Y Z)
    (fun f => by
        have := hs f (𝟙 Y) (𝟙 Z)
        simp only [tensorHom_id, id_whiskerRight] at this
        exact this)
    (fun f => by
        have := ht f (𝟙 Y) (𝟙 Z)
        simp only [tensorHom_id, id_whiskerRight] at this
        exact this)
    (fun a => h₂ a Y Z) X

/-- Two natural families `X ⊗ Y ⟶ X ⊗ Y` on a semisimple locally finite category that agree at
the chosen representatives of the classes of simple objects are equal. -/
theorem eq_of_forall_out₂ (s t : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    (hs : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      (f ⊗ₘ g) ≫ s Y₁ Y₂ = s X₁ X₂ ≫ (f ⊗ₘ g))
    (ht : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      (f ⊗ₘ g) ≫ t Y₁ Y₂ = t X₁ X₂ ≫ (f ⊗ₘ g))
    (h : ∀ a b : SimpleClass C, s a.out b.out = t a.out b.out) (X Y : C) : s X Y = t X Y := by
  have h₂ : ∀ (a : SimpleClass C) (Y : C), s a.out Y = t a.out Y := fun a =>
    eq_of_forall_out k (tensorLeft a.out) (tensorLeft a.out) (fun Y => s a.out Y)
      (fun Y => t a.out Y)
      (fun f => by
        have := hs (𝟙 a.out) f
        simp only [id_tensorHom] at this
        exact this)
      (fun f => by
        have := ht (𝟙 a.out) f
        simp only [id_tensorHom] at this
        exact this)
      (fun b => h a b)
  exact eq_of_forall_out k (tensorRight Y) (tensorRight Y) (fun X => s X Y) (fun X => t X Y)
    (fun f => by
      have := hs f (𝟙 Y)
      simp only [tensorHom_id] at this
      exact this)
    (fun f => by
      have := ht f (𝟙 Y)
      simp only [tensorHom_id] at this
      exact this)
    (fun a => h₂ a Y) X

/-- Two natural families `(X ⊗ 𝟙) ⊗ Y ⟶ X ⊗ Y` (the shape of the triangle identity) on a
semisimple locally finite category that agree at the chosen representatives of the classes of
simple objects are equal. -/
theorem eq_of_forall_out_triangle (s t : ∀ X Y : C, (X ⊗ 𝟙_ C) ⊗ Y ⟶ X ⊗ Y)
    (hs : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      ((f ▷ 𝟙_ C) ⊗ₘ g) ≫ s Y₁ Y₂ = s X₁ X₂ ≫ (f ⊗ₘ g))
    (ht : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      ((f ▷ 𝟙_ C) ⊗ₘ g) ≫ t Y₁ Y₂ = t X₁ X₂ ≫ (f ⊗ₘ g))
    (h : ∀ a b : SimpleClass C, s a.out b.out = t a.out b.out) (X Y : C) : s X Y = t X Y := by
  have h₂ : ∀ (a : SimpleClass C) (Y : C), s a.out Y = t a.out Y := fun a =>
    eq_of_forall_out k (tensorLeft (a.out ⊗ 𝟙_ C)) (tensorLeft a.out) (fun Y => s a.out Y)
      (fun Y => t a.out Y)
      (fun f => by
        have := hs (𝟙 a.out) f
        simp only [id_tensorHom, id_whiskerRight] at this
        exact this)
      (fun f => by
        have := ht (𝟙 a.out) f
        simp only [id_tensorHom, id_whiskerRight] at this
        exact this)
      (fun b => h a b)
  exact eq_of_forall_out k (tensorRight (𝟙_ C) ⋙ tensorRight Y) (tensorRight Y)
    (fun X => s X Y) (fun X => t X Y)
    (fun f => by
      have := hs f (𝟙 Y)
      simp only [tensorHom_id] at this
      exact this)
    (fun f => by
      have := ht f (𝟙 Y)
      simp only [tensorHom_id] at this
      exact this)
    (fun a => h₂ a Y) X

/-- Two natural families `((W ⊗ X) ⊗ Y) ⊗ Z ⟶ W ⊗ (X ⊗ (Y ⊗ Z))` (the shape of the pentagon
identity) on a semisimple locally finite category that agree at the chosen representatives of
the classes of simple objects are equal. -/
theorem eq_of_forall_out₄ (s t : ∀ W X Y Z : C, ((W ⊗ X) ⊗ Y) ⊗ Z ⟶ W ⊗ (X ⊗ (Y ⊗ Z)))
    (hs : ∀ {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃)
      (f₄ : X₄ ⟶ Y₄), (((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ⊗ₘ f₄) ≫ s Y₁ Y₂ Y₃ Y₄ =
        s X₁ X₂ X₃ X₄ ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ (f₃ ⊗ₘ f₄))))
    (ht : ∀ {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃)
      (f₄ : X₄ ⟶ Y₄), (((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ⊗ₘ f₄) ≫ t Y₁ Y₂ Y₃ Y₄ =
        t X₁ X₂ X₃ X₄ ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ (f₃ ⊗ₘ f₄))))
    (h : ∀ a b c d : SimpleClass C, s a.out b.out c.out d.out = t a.out b.out c.out d.out)
    (W X Y Z : C) : s W X Y Z = t W X Y Z := by
  have h₄ : ∀ (a b c : SimpleClass C) (Z : C), s a.out b.out c.out Z = t a.out b.out c.out Z :=
    fun a b c =>
    eq_of_forall_out k (tensorLeft ((a.out ⊗ b.out) ⊗ c.out))
      (tensorLeft c.out ⋙ tensorLeft b.out ⋙ tensorLeft a.out)
      (fun Z => s a.out b.out c.out Z) (fun Z => t a.out b.out c.out Z)
      (fun f => by
        have := hs (𝟙 a.out) (𝟙 b.out) (𝟙 c.out) f
        simp only [id_tensorHom, tensorHom_id, id_whiskerRight] at this
        exact this)
      (fun f => by
        have := ht (𝟙 a.out) (𝟙 b.out) (𝟙 c.out) f
        simp only [id_tensorHom, tensorHom_id, id_whiskerRight] at this
        exact this)
      (fun d => h a b c d)
  have h₃ : ∀ (a b : SimpleClass C) (Y Z : C), s a.out b.out Y Z = t a.out b.out Y Z :=
    fun a b Y Z =>
    eq_of_forall_out k (tensorLeft (a.out ⊗ b.out) ⋙ tensorRight Z)
      (tensorRight Z ⋙ tensorLeft b.out ⋙ tensorLeft a.out)
      (fun Y => s a.out b.out Y Z) (fun Y => t a.out b.out Y Z)
      (fun f => by
        have := hs (𝟙 a.out) (𝟙 b.out) f (𝟙 Z)
        simp only [id_tensorHom, tensorHom_id, id_whiskerRight] at this
        exact this)
      (fun f => by
        have := ht (𝟙 a.out) (𝟙 b.out) f (𝟙 Z)
        simp only [id_tensorHom, tensorHom_id, id_whiskerRight] at this
        exact this)
      (fun c => h₄ a b c Z) Y
  have h₂ : ∀ (a : SimpleClass C) (X Y Z : C), s a.out X Y Z = t a.out X Y Z :=
    fun a X Y Z =>
    eq_of_forall_out k (tensorLeft a.out ⋙ tensorRight Y ⋙ tensorRight Z)
      (tensorRight (Y ⊗ Z) ⋙ tensorLeft a.out)
      (fun X => s a.out X Y Z) (fun X => t a.out X Y Z)
      (fun f => by
        have := hs (𝟙 a.out) f (𝟙 Y) (𝟙 Z)
        simp only [id_tensorHom, tensorHom_id, id_whiskerRight] at this
        exact this)
      (fun f => by
        have := ht (𝟙 a.out) f (𝟙 Y) (𝟙 Z)
        simp only [id_tensorHom, tensorHom_id, id_whiskerRight] at this
        exact this)
      (fun b => h₃ a b Y Z) X
  exact eq_of_forall_out k (tensorRight X ⋙ tensorRight Y ⋙ tensorRight Z)
    (tensorRight (X ⊗ (Y ⊗ Z))) (fun W => s W X Y Z) (fun W => t W X Y Z)
    (fun f => by
      have := hs f (𝟙 X) (𝟙 Y) (𝟙 Z)
      simp only [tensorHom_id, id_whiskerRight] at this
      exact this)
    (fun f => by
      have := ht f (𝟙 X) (𝟙 Y) (𝟙 Z)
      simp only [tensorHom_id, id_whiskerRight] at this
      exact this)
    (fun a => h₂ a X Y Z) W

/-- Two changes of the constraints of a semisimple locally finite monoidal category that agree
at the chosen representatives of the classes of simple objects are equal. -/
theorem Change.ext_of_simples {c d : Change C}
    (ha : ∀ x y z : SimpleClass C, c.a x.out y.out z.out = d.a x.out y.out z.out)
    (hl : ∀ x : SimpleClass C, c.l x.out = d.l x.out)
    (hr : ∀ x : SimpleClass C, c.r x.out = d.r x.out) : c = d :=
  Change.ext
    (funext fun X => funext fun Y => funext fun Z =>
      eq_of_forall_out₃ k c.a d.a c.a_naturality d.a_naturality ha X Y Z)
    (funext fun X =>
      eq_of_forall_out k (tensorLeft (𝟙_ C)) (𝟭 C) c.l d.l c.l_naturality d.l_naturality hl X)
    (funext fun X =>
      eq_of_forall_out k (tensorRight (𝟙_ C)) (𝟭 C) c.r d.r c.r_naturality d.r_naturality hr X)

/-- Two gauges of a semisimple locally finite monoidal category that agree at the chosen
representatives of the classes of simple objects are equal. -/
theorem Gauge.ext_of_simples {g h : Gauge C}
    (hm : ∀ x y : SimpleClass C, g.m x.out y.out = h.m x.out y.out) (he : g.e = h.e) : g = h :=
  Gauge.ext
    (funext fun X => funext fun Y =>
      eq_of_forall_out₂ k g.m h.m g.m_naturality h.m_naturality hm X Y) he

end Simples

section Finite

variable (k) [Linear k C] [MonoidalPreadditive C] [IsMultifusion k C]

/-- The components of a change of the constraints at the chosen representatives of the classes
of simple objects, as a linear map. -/
noncomputable def Change.evalOut : Change C →ₗ[k]
    ((∀ x y z : SimpleClass C, ((x.out ⊗ y.out) ⊗ z.out ⟶ x.out ⊗ (y.out ⊗ z.out))) ×
      (∀ x : SimpleClass C, (𝟙_ C ⊗ x.out ⟶ x.out)) ×
        (∀ x : SimpleClass C, (x.out ⊗ 𝟙_ C ⟶ x.out))) :=
  LinearMap.prod
    (LinearMap.pi fun x => LinearMap.pi fun y => LinearMap.pi fun z =>
      Change.aHom k x.out y.out z.out)
    (LinearMap.prod (LinearMap.pi fun x => Change.lHom k x.out)
      (LinearMap.pi fun x => Change.rHom k x.out))

/-- The components of a gauge at the chosen representatives of the classes of simple objects,
as a linear map. -/
noncomputable def Gauge.evalOut : Gauge C →ₗ[k]
    ((∀ x y : SimpleClass C, (x.out ⊗ y.out ⟶ x.out ⊗ y.out)) × (𝟙_ C ⟶ 𝟙_ C)) :=
  LinearMap.prod (LinearMap.pi fun x => LinearMap.pi fun y => Gauge.mHom k x.out y.out)
    (Gauge.eHom k)

/-- A change of the constraints of a multifusion category is determined by its components at
the chosen representatives of the classes of simple objects. -/
theorem Change.evalOut_injective : Function.Injective (Change.evalOut k (C := C)) := by
  intro c d hcd
  have h₁ := congrArg Prod.fst hcd
  have h₂ := congrArg (fun p => p.2.1) hcd
  have h₃ := congrArg (fun p => p.2.2) hcd
  exact Change.ext_of_simples k (fun x y z => congrFun (congrFun (congrFun h₁ x) y) z)
    (fun x => congrFun h₂ x) (fun x => congrFun h₃ x)

/-- A gauge of a multifusion category is determined by its components at the chosen
representatives of the classes of simple objects. -/
theorem Gauge.evalOut_injective : Function.Injective (Gauge.evalOut k (C := C)) := by
  intro g h hgh
  have h₁ := congrArg Prod.fst hgh
  have h₂ := congrArg Prod.snd hgh
  exact Gauge.ext_of_simples k (fun x y => congrFun (congrFun h₁ x) y) h₂

/-- **Finiteness of the space of changes**.  In a multifusion category a natural family is
determined by its components at the representatives of the classes of simple objects, so the
changes of the constraints form a finite-dimensional space. -/
theorem Change.finite : Module.Finite k (Change C) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  exact Module.Finite.of_injective (Change.evalOut k) (Change.evalOut_injective k)

/-- **Finiteness of the algebra of gauges**. -/
theorem Gauge.finite : Module.Finite k (Gauge C) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  exact Module.Finite.of_injective (Gauge.evalOut k) (Gauge.evalOut_injective k)

end Finite

end TensorCat.Ocneanu
