/-
Tensor structures on the identity functor, as gauges, and their rescalings.
-/
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Canon.Lemmas.Ocneanu.Twist

/-!
# Tensor structures on the identity functor

A gauge `u` of a monoidal category `C` is *monoidal* (`TensorCat.Ocneanu.Gauge.IsMonoidal`) when
its components `u.m X Y : X ⊗ Y ⟶ X ⊗ Y` and `u.e : 𝟙 ⟶ 𝟙` satisfy the associativity and the
unit axioms of a tensor structure on the identity functor of `C`.

The natural endomorphisms of the identity functor, Mathlib's `End (𝟭 C)`, act on the gauges:
`TensorCat.Ocneanu.rescaleAct (s, t, u)` has the components
`(t X ⊗ t Y) ≫ u.m X Y ≫ s (X ⊗ Y)` and `u.e ≫ s 𝟙`.  For a unit `s` with inverse `t` and a
monoidal gauge `u` this is the tensor structure for which `s` is a monoidal isomorphism from
the identity functor with the tensor structure `u`.

* `TensorCat.Ocneanu.idApp`: the component of an endomorphism of the identity functor.
* `TensorCat.Ocneanu.finite_end_id`: in a multifusion category the endomorphisms of the
  identity functor form a finite-dimensional algebra.
* `TensorCat.Ocneanu.rescaleAct_mul_rescaleAct`, `rescaleAct_one`, `rescaleAct_mul`: the action
  is multiplicative.
* `TensorCat.Ocneanu.Gauge.IsMonoidal.rescaleAct`: rescaling by a unit preserves the monoidal
  gauges.
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C]

section IdApp

/-- The component at `X` of a natural endomorphism of the identity functor, as an endomorphism
of `X`. -/
def idApp (s : End (𝟭 C)) (X : C) : X ⟶ X :=
  s.app X

/-- The components of a natural endomorphism of the identity functor commute with every
morphism. -/
@[reassoc]
theorem idApp_naturality (s : End (𝟭 C)) {X Y : C} (f : X ⟶ Y) :
    f ≫ idApp s Y = idApp s X ≫ f :=
  s.naturality f

/-- The component of the unit is the identity. -/
@[simp] theorem idApp_one (X : C) : idApp (1 : End (𝟭 C)) X = 𝟙 X := rfl

/-- The component of the identity transformation is the identity. -/
@[simp] theorem idApp_id (X : C) : idApp (𝟙 (𝟭 C)) X = 𝟙 X := rfl

/-- The component of a product is the composite of the components, the second factor first. -/
theorem idApp_mul (s t : End (𝟭 C)) (X : C) : idApp (s * t) X = idApp t X ≫ idApp s X := rfl

/-- The components of two natural endomorphisms of the identity functor commute. -/
theorem idApp_comm (s t : End (𝟭 C)) (X : C) : idApp s X ≫ idApp t X = idApp t X ≫ idApp s X :=
  idApp_naturality t (idApp s X)

/-- The component of a product is the composite of the components, in either order. -/
theorem idApp_mul' (s t : End (𝟭 C)) (X : C) : idApp (s * t) X = idApp s X ≫ idApp t X := by
  rw [idApp_mul, idApp_comm]

/-- The component of a unit, followed by the component of its inverse, is the identity. -/
@[reassoc (attr := simp)]
theorem idApp_units_comp_inv (s : (End (𝟭 C))ˣ) (X : C) :
    idApp (s : End (𝟭 C)) X ≫ idApp ((s⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)) X = 𝟙 X := by
  rw [← idApp_mul, Units.inv_mul, idApp_one]

/-- The component of the inverse of a unit, followed by the component of the unit, is the
identity. -/
@[reassoc (attr := simp)]
theorem idApp_units_inv_comp (s : (End (𝟭 C))ˣ) (X : C) :
    idApp ((s⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)) X ≫ idApp (s : End (𝟭 C)) X = 𝟙 X := by
  rw [← idApp_mul, Units.mul_inv, idApp_one]

variable [Preadditive C]

/-- The component of a sum is the sum of the components. -/
@[simp] theorem idApp_add (s t : End (𝟭 C)) (X : C) : idApp (s + t) X = idApp s X + idApp t X :=
  rfl

/-- The component of a negative is the negative of the component. -/
@[simp] theorem idApp_neg (s : End (𝟭 C)) (X : C) : idApp (-s) X = -idApp s X := rfl

/-- The component of a scalar multiple is the multiple of the component. -/
@[simp] theorem idApp_smul {k : Type w} [Field k] [Linear k C] (a : k) (s : End (𝟭 C)) (X : C) :
    idApp (a • s) X = a • idApp s X := rfl

/-- The component at an object, as a linear map. -/
def idAppHom (k : Type w) [Field k] [Linear k C] (X : C) : End (𝟭 C) →ₗ[k] (X ⟶ X) where
  toFun s := idApp s X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The linear map of the component at an object is the component. -/
@[simp] theorem idAppHom_apply (k : Type w) [Field k] [Linear k C] (X : C) (s : End (𝟭 C)) :
    idAppHom k X s = idApp s X := rfl

/-- In a semisimple locally finite category, in particular in a multifusion category, whose
simple objects fall into finitely many classes, the natural endomorphisms of the identity
functor form a finite-dimensional space: such an endomorphism is determined by its components
at the representatives of the classes of simple objects. -/
theorem finite_end_id (k : Type w) [Field k] [Linear k C] [IsLocallyFinite k C]
    [IsSemisimple C] [Finite (SimpleClass C)] : Module.Finite k (End (𝟭 C)) := by
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  refine Module.Finite.of_injective
    (LinearMap.pi fun a : SimpleClass C => idAppHom k a.out) fun s t h => ?_
  exact natTrans_ext_of_app_out k fun a => congrFun h a

end IdApp

variable [Preadditive C] [MonoidalCategory C]

/-- The gauge `u` is a tensor structure on the identity functor: its components
`u.m X Y : X ⊗ Y ⟶ X ⊗ Y` and `u.e : 𝟙 ⟶ 𝟙` satisfy the associativity and the two unit axioms of
a (lax) monoidal functor. -/
structure Gauge.IsMonoidal (u : Gauge C) : Prop where
  associativity : ∀ X Y Z : C, u.m X Y ▷ Z ≫ u.m (X ⊗ Y) Z ≫ (α_ X Y Z).hom =
    (α_ X Y Z).hom ≫ X ◁ u.m Y Z ≫ u.m X (Y ⊗ Z)
  left_unitality : ∀ X : C, u.e ▷ X ≫ u.m (𝟙_ C) X ≫ (λ_ X).hom = (λ_ X).hom
  right_unitality : ∀ X : C, X ◁ u.e ≫ u.m X (𝟙_ C) ≫ (ρ_ X).hom = (ρ_ X).hom

/-- The action of a pair `(s, t)` of natural endomorphisms of the identity functor on a gauge
`u`: the components become `(t X ⊗ t Y) ≫ u.m X Y ≫ s (X ⊗ Y)` and `u.e ≫ s 𝟙`.  For `t` the
inverse of `s` this is the tensor structure on the identity functor to which `s` is a monoidal
isomorphism from the tensor structure `u`. -/
def rescaleAct (p : End (𝟭 C) × End (𝟭 C) × Gauge C) : Gauge C where
  m X Y := idApp p.2.1 X ▷ Y ≫ X ◁ idApp p.2.1 Y ≫ p.2.2.m X Y ≫ idApp p.1 (X ⊗ Y)
  e := p.2.2.e ≫ idApp p.1 (𝟙_ C)
  m_naturality {X₁ X₂ Y₁ Y₂} f g := by
    have h : (f ⊗ₘ g) ≫ idApp p.2.1 Y₁ ▷ Y₂ ≫ Y₁ ◁ idApp p.2.1 Y₂ =
        idApp p.2.1 X₁ ▷ X₂ ≫ X₁ ◁ idApp p.2.1 X₂ ≫ (f ⊗ₘ g) := by
      rw [← tensorHom_def, tensorHom_comp_tensorHom, idApp_naturality, idApp_naturality,
        ← tensorHom_comp_tensorHom, tensorHom_def, Category.assoc]
    rw [reassoc_of% h, reassoc_of% p.2.2.m_naturality, idApp_naturality]
    simp only [Category.assoc]

omit [Preadditive C] in
/-- The component at two objects of the action on a gauge. -/
theorem rescaleAct_m (p : End (𝟭 C) × End (𝟭 C) × Gauge C) (X Y : C) :
    (rescaleAct p).m X Y =
      idApp p.2.1 X ▷ Y ≫ X ◁ idApp p.2.1 Y ≫ p.2.2.m X Y ≫ idApp p.1 (X ⊗ Y) := rfl

omit [Preadditive C] in
/-- The component at the unit object of the action on a gauge. -/
theorem rescaleAct_e (p : End (𝟭 C) × End (𝟭 C) × Gauge C) :
    (rescaleAct p).e = p.2.2.e ≫ idApp p.1 (𝟙_ C) := rfl

omit [Preadditive C] in
/-- The trivial pair acts trivially. -/
theorem rescaleAct_one (x : Gauge C) : rescaleAct (1, 1, x) = x := by
  ext <;> simp [rescaleAct_m, rescaleAct_e]

omit [Preadditive C] in
/-- The action is multiplicative in all three arguments: the components of natural
endomorphisms of the identity functor commute with everything. -/
theorem rescaleAct_mul_rescaleAct (s t s' t' : End (𝟭 C)) (x x' : Gauge C) :
    rescaleAct (s, t, x) * rescaleAct (s', t', x') = rescaleAct (s * s', t * t', x * x') := by
  refine Gauge.ext (funext fun X => funext fun Y => ?_) ?_
  · simp only [Gauge.mul_m, rescaleAct_m, Category.assoc]
    rw [idApp_mul' s s', idApp_mul' t t' X, idApp_mul' t t' Y, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    congr 1
    rw [← idApp_naturality_assoc s (idApp t' X ▷ Y), ← idApp_naturality_assoc s (X ◁ idApp t' Y),
      ← idApp_naturality_assoc s (x'.m X Y), ← Gauge.whiskerRight_comp_m_assoc,
      ← Gauge.whiskerLeft_comp_m_assoc, whisker_exchange_assoc]
  · simp only [Gauge.mul_e, rescaleAct_e, Category.assoc]
    rw [idApp_mul' s s', ← idApp_naturality_assoc s x'.e]

omit [Preadditive C] [MonoidalCategory C] in
/-- The natural endomorphisms of the identity functor commute. -/
theorem end_id_mul_comm (s t : End (𝟭 C)) : s * t = t * s :=
  NatTrans.ext (funext fun X => idApp_comm t s X)

/-- The action of the units of the algebra of natural endomorphisms of the identity functor is
multiplicative. -/
theorem rescaleAct_mul (s t : (End (𝟭 C))ˣ) (x : Gauge C) :
    rescaleAct (((s * t : (End (𝟭 C))ˣ) : End (𝟭 C)),
        (((s * t)⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)), x) =
      rescaleAct ((s : End (𝟭 C)), ((s⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)),
        rescaleAct ((t : End (𝟭 C)), ((t⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)), x)) := by
  have h := rescaleAct_mul_rescaleAct (s : End (𝟭 C)) ((s⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)) 1 1 1
    (rescaleAct ((t : End (𝟭 C)), ((t⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)), x))
  rw [rescaleAct_one, mul_one, mul_one, one_mul] at h
  rw [← h, rescaleAct_mul_rescaleAct, one_mul, mul_inv_rev, Units.val_mul, Units.val_mul,
    end_id_mul_comm ((t⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C))]

/-- The rescaling of the trivial gauge by a unit is a unit of the algebra of gauges. -/
theorem isUnit_rescaleAct_one (s : (End (𝟭 C))ˣ) :
    IsUnit (rescaleAct ((s : End (𝟭 C)), ((s⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)), (1 : Gauge C))) := by
  refine ⟨⟨rescaleAct ((s : End (𝟭 C)), ((s⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)), (1 : Gauge C)),
    rescaleAct (((s⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)), (s : End (𝟭 C)), (1 : Gauge C)), ?_, ?_⟩, rfl⟩
  · rw [rescaleAct_mul_rescaleAct, Units.mul_inv, Units.inv_mul, mul_one, rescaleAct_one]
  · rw [rescaleAct_mul_rescaleAct, Units.mul_inv, Units.inv_mul, mul_one, rescaleAct_one]

/-- A rescaling is the product with the rescaling of the trivial gauge. -/
theorem rescaleAct_eq_mul (s t : End (𝟭 C)) (x : Gauge C) :
    rescaleAct (s, t, x) = x * rescaleAct (s, t, (1 : Gauge C)) := by
  have h := rescaleAct_mul_rescaleAct 1 1 s t x 1
  rw [rescaleAct_one, one_mul, one_mul, mul_one] at h
  exact h.symm

/-- The rescaling of a unit of the algebra of gauges by a unit is a unit. -/
theorem isUnit_rescaleAct (s : (End (𝟭 C))ˣ) {x : Gauge C} (hx : IsUnit x) :
    IsUnit (rescaleAct ((s : End (𝟭 C)), ((s⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)), x)) := by
  rw [rescaleAct_eq_mul]
  exact hx.mul (isUnit_rescaleAct_one s)

omit [Preadditive C] in
/-- The product of two monoidal gauges is monoidal: the composite of two tensor structures on
the identity functor. -/
theorem Gauge.IsMonoidal.mul {u c : Gauge C} (hu : u.IsMonoidal) (hc : c.IsMonoidal) :
    (u * c).IsMonoidal where
  associativity X Y Z := by
    simp only [Gauge.mul_m, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [Gauge.whiskerRight_comp_m_assoc u (c.m X Y) Z, hc.associativity,
      reassoc_of% hu.associativity, Gauge.whiskerLeft_comp_m_assoc u X (c.m Y Z)]
  left_unitality X := by
    simp only [Gauge.mul_m, Gauge.mul_e, comp_whiskerRight, Category.assoc]
    rw [Gauge.whiskerRight_comp_m_assoc u c.e X, hc.left_unitality, hu.left_unitality]
  right_unitality X := by
    simp only [Gauge.mul_m, Gauge.mul_e, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [Gauge.whiskerLeft_comp_m_assoc u X c.e, hc.right_unitality, hu.right_unitality]

omit [Preadditive C] in
/-- The rescaling of the trivial gauge by a unit is monoidal: the tensor structure on the
identity functor transported from the trivial one. -/
theorem isMonoidal_rescaleAct_one (s : (End (𝟭 C))ˣ) :
    (rescaleAct ((s : End (𝟭 C)), ((s⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)),
      (1 : Gauge C))).IsMonoidal where
  associativity X Y Z := by
    simp only [rescaleAct_m, Gauge.one_m, Category.id_comp, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← comp_whiskerRight_assoc (idApp (s : End (𝟭 C)) (X ⊗ Y)), idApp_units_comp_inv,
      id_whiskerRight, Category.id_comp, ← idApp_naturality (s : End (𝟭 C)) (α_ X Y Z).hom,
      associator_naturality_right_assoc, associator_naturality_middle_assoc,
      associator_naturality_left_assoc,
      whisker_exchange_assoc (idApp ((s⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)) X)
        (idApp (s : End (𝟭 C)) (Y ⊗ Z)),
      ← MonoidalCategory.whiskerLeft_comp_assoc X (idApp (s : End (𝟭 C)) (Y ⊗ Z)),
      idApp_units_comp_inv, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      whisker_exchange_assoc, whisker_exchange_assoc]
  left_unitality X := by
    simp only [rescaleAct_m, rescaleAct_e, Gauge.one_m, Gauge.one_e, Category.id_comp,
      Category.assoc]
    rw [← comp_whiskerRight_assoc, idApp_units_comp_inv, id_whiskerRight, Category.id_comp,
      ← idApp_naturality (s : End (𝟭 C)) (λ_ X).hom, leftUnitor_naturality_assoc,
      idApp_units_inv_comp, Category.comp_id]
  right_unitality X := by
    simp only [rescaleAct_m, rescaleAct_e, Gauge.one_m, Gauge.one_e, Category.id_comp,
      Category.assoc]
    rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, idApp_units_comp_inv,
      MonoidalCategory.whiskerLeft_id, Category.id_comp,
      ← idApp_naturality (s : End (𝟭 C)) (ρ_ X).hom, rightUnitor_naturality_assoc,
      idApp_units_inv_comp, Category.comp_id]

/-- Rescaling by a unit preserves the monoidal gauges. -/
theorem Gauge.IsMonoidal.rescaleAct {x : Gauge C} (hx : x.IsMonoidal) (s : (End (𝟭 C))ˣ) :
    (rescaleAct ((s : End (𝟭 C)), ((s⁻¹ : (End (𝟭 C))ˣ) : End (𝟭 C)), x)).IsMonoidal := by
  rw [rescaleAct_eq_mul]
  exact hx.mul (isMonoidal_rescaleAct_one s)

end TensorCat.Ocneanu
