import Canon.AlgebraicTopology.TQFT.Frobenius
import Canon.CategoryTheory.Dagger.Basic
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.SingleObj

namespace CategoryTheory.SuperHilbert

open MonoidalCategory UniformSpace

universe u

/-- A representation `ρ` of `ℤˣ` on a Hilbert space is unitary: the adjoint of `ρ(g)` is
`ρ(g⁻¹)`. -/
def IsUnitaryRep : ObjectProperty (SingleObj ℤˣ ⥤ Hil.{u}) := fun F =>
  ∀ g : ℤˣ, ContinuousLinearMap.adjoint (F.map (X := SingleObj.star ℤˣ)
    (Y := SingleObj.star ℤˣ) g) = F.map (X := SingleObj.star ℤˣ) (Y := SingleObj.star ℤˣ)
      (g⁻¹ : ℤˣ)

/-- The adjoint of the completed tensor product of bounded maps is the completed tensor product
of the adjoints, checked on elementary tensors and extended by density. -/
theorem completion_mapL_adjoint {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [InnerProductSpace ℂ F₁]
    [CompleteSpace F₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    (f : E₁ →L[ℂ] F₁) (g : E₂ →L[ℂ] F₂) :
    (TensorProduct.mapL (ContinuousLinearMap.adjoint f) (ContinuousLinearMap.adjoint g)).completion
      = ContinuousLinearMap.adjoint (TensorProduct.mapL f g).completion := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro a b
  induction a using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih s =>
  induction b using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih t =>
  rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
    Completion.inner_coe, Completion.inner_coe]
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, inner_zero_left]
  | add s s' hs hs' => simp only [map_add, inner_add_left, hs, hs']
  | tmul y₁ y₂ =>
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, inner_zero_right]
  | add t t' ht ht' => simp only [map_add, inner_add_right, ht, ht']
  | tmul x₁ x₂ =>
  simp only [TensorProduct.mapL_tmul, TensorProduct.inner_tmul,
    ContinuousLinearMap.adjoint_inner_left]

/-- In `Hil`, the adjoint of a tensor product of bounded maps is the tensor product of the
adjoints. -/
theorem adjoint_tensorHom {X₁ Y₁ X₂ Y₂ : Hil.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    ContinuousLinearMap.adjoint (f ⊗ₘ g : X₁ ⊗ X₂ ⟶ Y₁ ⊗ Y₂) =
      ((ContinuousLinearMap.adjoint f : Y₁ ⟶ X₁) ⊗ₘ (ContinuousLinearMap.adjoint g : Y₂ ⟶ X₂) :
        Y₁ ⊗ Y₂ ⟶ X₁ ⊗ X₂) :=
  (completion_mapL_adjoint f g).symm

/-- Unitary representations are closed under the pointwise tensor product and contain the
trivial representation on `ℂ`. Scoped instance. -/
scoped instance isMonoidal : (IsUnitaryRep.{u}).IsMonoidal :=
  { prop_unit _ := ContinuousLinearMap.adjoint_id
    prop_tensor F G hF hG g := by
      change ContinuousLinearMap.adjoint (F.map (X := SingleObj.star ℤˣ)
        (Y := SingleObj.star ℤˣ) g ⊗ₘ G.map (X := SingleObj.star ℤˣ) (Y := SingleObj.star ℤˣ) g) = _
      rw [adjoint_tensorHom, hF, hG]
      rfl }

/-- `SHil`: the unitary representations of `ℤˣ` on Hilbert spaces. -/
abbrev SHil := (IsUnitaryRep.{u}).FullSubcategory

/-- The action of the sign `g` on a ℤ/2-graded Hilbert space. -/
abbrev act (X : SHil.{u}) (g : ℤˣ) :
    X.obj.obj (SingleObj.star ℤˣ) ⟶ X.obj.obj (SingleObj.star ℤˣ) :=
  X.obj.map (X := SingleObj.star ℤˣ) (Y := SingleObj.star ℤˣ) g

/-- The component of a morphism of ℤ/2-graded Hilbert spaces: a bounded map. -/
abbrev comp {X Y : SHil.{u}} (f : X ⟶ Y) :
    X.obj.obj (SingleObj.star ℤˣ) ⟶ Y.obj.obj (SingleObj.star ℤˣ) :=
  f.hom.app (SingleObj.star ℤˣ)

/-- Morphisms of ℤ/2-graded Hilbert spaces agree when their bounded maps agree. -/
theorem hom_ext' {X Y : SHil.{u}} {f g : X ⟶ Y} (h : comp f = comp g) : f = g :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x => by cases x; exact h))

/-- The adjoint of a morphism of ℤ/2-graded Hilbert spaces commutes with the parities. -/
noncomputable def daggerHom {X Y : SHil.{u}} (f : X ⟶ Y) : Y ⟶ X :=
  ObjectProperty.homMk
    { app := fun _ => ContinuousLinearMap.adjoint (comp f)
      naturality := fun a b g => by
        cases a; cases b
        have h := congrArg ContinuousLinearMap.adjoint (f.hom.naturality (X := SingleObj.star ℤˣ)
          (Y := SingleObj.star ℤˣ) (g⁻¹ : ℤˣ))
        change ContinuousLinearMap.adjoint ((comp f).comp (act X g⁻¹)) =
          ContinuousLinearMap.adjoint ((act Y g⁻¹).comp (comp f)) at h
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, X.property,
          Y.property, inv_inv] at h
        exact h.symm }

/-- Scoped: the dagger of `SHil` is the Hermitian adjoint. -/
noncomputable scoped instance instDagger : DaggerCategory SHil.{u} where
  dagger f := daggerHom f
  dagger_id _ := hom_ext' ContinuousLinearMap.adjoint_id
  dagger_comp f g := hom_ext' (ContinuousLinearMap.adjoint_comp (comp g) (comp f))
  dagger_dagger f := hom_ext' (ContinuousLinearMap.adjoint_adjoint (comp f))

/-- The bounded map of `f†` is the Hermitian adjoint of that of `f`. -/
theorem comp_dagger {X Y : SHil.{u}} (f : X ⟶ Y) :
    comp f† = ContinuousLinearMap.adjoint (comp f) := rfl

/-- An isomorphism of ℤ/2-graded Hilbert spaces whose adjoint is its inverse is unitary. -/
theorem isUnitary_of_adjoint {X Y : SHil.{u}} (e : X ≅ Y)
    (h : ContinuousLinearMap.adjoint (comp e.hom) = comp e.inv) : IsUnitary e.hom := by
  have h' : e.hom† = e.inv := hom_ext' h
  exact ⟨by rw [h', Iso.hom_inv_id], by rw [h', Iso.inv_hom_id]⟩

/-- Axiom (a): `(f ⊗ g)† = f† ⊗ g†` in `SHil`. -/
theorem dagger_tensorHom {X₁ Y₁ X₂ Y₂ : SHil.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g)† = f† ⊗ₘ g† :=
  hom_ext' (adjoint_tensorHom (comp f) (comp g))

/-- Axiom (b): the associator of `SHil` is unitary. -/
theorem isUnitary_associator (X Y Z : SHil.{u}) : IsUnitary (α_ X Y Z).hom :=
  isUnitary_of_adjoint _ (LinearIsometryEquiv.adjoint_eq_symm
    (Hil.associatorEquiv (X.obj.obj _) (Y.obj.obj _) (Z.obj.obj _)))

/-- Axiom (b): the left unitor of `SHil` is unitary. -/
theorem isUnitary_leftUnitor (X : SHil.{u}) : IsUnitary (λ_ X).hom :=
  isUnitary_of_adjoint _ (LinearIsometryEquiv.adjoint_eq_symm
    (Hil.leftUnitorEquiv (X.obj.obj _)))

/-- Axiom (b): the right unitor of `SHil` is unitary. -/
theorem isUnitary_rightUnitor (X : SHil.{u}) : IsUnitary (ρ_ X).hom :=
  isUnitary_of_adjoint _ (LinearIsometryEquiv.adjoint_eq_symm
    (Hil.rightUnitorEquiv (X.obj.obj _)))

/-- The swap braiding of `SHil` is unitary. -/
theorem isUnitary_braiding (X Y : SHil.{u}) : IsUnitary (β_ X Y).hom :=
  isUnitary_of_adjoint _ (LinearIsometryEquiv.adjoint_eq_symm
    (Hil.braidingEquiv (X.obj.obj _) (Y.obj.obj _)))

/-- The parity `ρ(-1)` squares to the identity. -/
theorem act_neg_one_comp (X : SHil.{u}) : act X (-1) ≫ act X (-1) = 𝟙 _ := by
  rw [← Functor.map_comp, SingleObj.comp_as_mul]
  exact (X.obj.map_id (SingleObj.star ℤˣ))

/-- The twist of `SHil`: the parity `θ_X = ρ_X(-1)`, a natural involution. -/
def twist (X : SHil.{u}) : X ≅ X where
  hom := ObjectProperty.homMk
    { app := fun _ => act X (-1)
      naturality := fun a b g => by
        cases a; cases b
        change X.obj.map g ≫ X.obj.map (-1 : ℤˣ) = X.obj.map (-1 : ℤˣ) ≫ X.obj.map g
        rw [← Functor.map_comp, ← Functor.map_comp, SingleObj.comp_as_mul,
          SingleObj.comp_as_mul]
        exact congrArg (X.obj.map (X := SingleObj.star ℤˣ) (Y := SingleObj.star ℤˣ))
          (mul_comm (-1 : ℤˣ) g) }
  inv := ObjectProperty.homMk
    { app := fun _ => act X (-1)
      naturality := fun a b g => by
        cases a; cases b
        change X.obj.map g ≫ X.obj.map (-1 : ℤˣ) = X.obj.map (-1 : ℤˣ) ≫ X.obj.map g
        rw [← Functor.map_comp, ← Functor.map_comp, SingleObj.comp_as_mul,
          SingleObj.comp_as_mul]
        exact congrArg (X.obj.map (X := SingleObj.star ℤˣ) (Y := SingleObj.star ℤˣ))
          (mul_comm (-1 : ℤˣ) g) }
  hom_inv_id := hom_ext' (act_neg_one_comp X)
  inv_hom_id := hom_ext' (act_neg_one_comp X)

/-- The bounded map of the twist is the parity `ρ(-1)`. -/
theorem comp_twist_hom (X : SHil.{u}) : comp (twist X).hom = act X (-1) := rfl

/-- Scoped: `SHil` is balanced with the parity as twist. -/
scoped instance instBalanced : BalancedCategory SHil.{u} where
  twist := twist
  twist_naturality f := hom_ext' (f.hom.naturality (X := SingleObj.star ℤˣ)
    (Y := SingleObj.star ℤˣ) (-1 : ℤˣ)).symm
  twist_tensor X Y := by
    rw [SymmetricCategory.symmetry_assoc]
    exact hom_ext' rfl

/-- The parity twist of `SHil` is unitary: its adjoint `ρ(-1)* = ρ((-1)⁻¹)` is its inverse. -/
theorem isUnitary_twist (X : SHil.{u}) : IsUnitary (BalancedCategory.twist X).hom :=
  isUnitary_of_adjoint _ (X.property (-1))

/-- The sign character of `ℤˣ` on `ℂ`: `g ↦ g · id`. -/
noncomputable def signHom : ℤˣ →* End (Hil.tensorUnit.{u}) where
  toFun g := ((g : ℤ) : ℂ) • ContinuousLinearMap.id ℂ _
  map_one' := by
    rw [Units.val_one, Int.cast_one, one_smul]
    rfl
  map_mul' g h := ContinuousLinearMap.ext fun x => by
    change (((g * h : ℤˣ) : ℤ) : ℂ) • x = ((g : ℤ) : ℂ) • (((h : ℤ) : ℂ) • x)
    rw [Units.val_mul, Int.cast_mul, mul_smul]

/-- The sign action on `ℂ` is unitary: `g · id` is self-adjoint and `g = g⁻¹`. -/
theorem adjoint_sign (g : ℤˣ) :
    ContinuousLinearMap.adjoint (((g : ℤ) : ℂ) • ContinuousLinearMap.id ℂ
      (Hil.tensorUnit.{u})) =
      (((g⁻¹ : ℤˣ) : ℤ) : ℂ) • ContinuousLinearMap.id ℂ (Hil.tensorUnit.{u}) := by
  rw [map_smulₛₗ, ContinuousLinearMap.adjoint_id, Int.units_inv_eq_self, map_intCast]

/-- The odd line `ℂ⁻`: `ℂ` with parity `-1`. -/
noncomputable def oddLine : SHil.{u} :=
  ⟨SingleObj.functor signHom, fun g => adjoint_sign g⟩

/-- The twist of the odd line is `-1`, not the identity. -/
theorem twist_oddLine_ne_id : (twist oddLine.{u}).hom ≠ 𝟙 oddLine := fun h => by
  have e := congrArg (fun f : oddLine.{u} ⟶ oddLine => (show Hil.tensorUnit.{u} →L[ℂ]
    Hil.tensorUnit.{u} from comp f) (ULift.up (1 : ℂ))) h
  change ((((-1 : ℤˣ) : ℤ) : ℂ) • ULift.up (1 : ℂ) : ULift ℂ) = ULift.up 1 at e
  have e' := congrArg ULift.down e
  norm_num at e'

end CategoryTheory.SuperHilbert

namespace CategoryTheory.PhaseHilbert

open MonoidalCategory

universe u

/-- The cyclic group of order four, written multiplicatively. -/
abbrev Z4 := Multiplicative (ZMod 4)

/-- The generator `z` of `Z4`. -/
abbrev gen : Z4 := Multiplicative.ofAdd 1

/-- A representation `ρ` of `Z4` on a Hilbert space is unitary: the adjoint of `ρ(g)` is
`ρ(g⁻¹)`. -/
def IsUnitaryRep : ObjectProperty (SingleObj Z4 ⥤ Hil.{u}) := fun F =>
  ∀ g : Z4, ContinuousLinearMap.adjoint (F.map (X := SingleObj.star Z4)
    (Y := SingleObj.star Z4) g) = F.map (X := SingleObj.star Z4) (Y := SingleObj.star Z4)
      (g⁻¹ : Z4)

/-- Unitary representations of `Z4` are closed under the pointwise tensor product and contain
the trivial representation on `ℂ`. Scoped instance. -/
scoped instance isMonoidal : (IsUnitaryRep.{u}).IsMonoidal :=
  { prop_unit _ := ContinuousLinearMap.adjoint_id
    prop_tensor F G hF hG g := by
      change ContinuousLinearMap.adjoint (F.map (X := SingleObj.star Z4)
        (Y := SingleObj.star Z4) g ⊗ₘ G.map (X := SingleObj.star Z4) (Y := SingleObj.star Z4) g) = _
      rw [SuperHilbert.adjoint_tensorHom, hF, hG]
      rfl }

/-- `PHil`: the unitary representations of `ℤ/4` on Hilbert spaces. -/
abbrev PHil := (IsUnitaryRep.{u}).FullSubcategory

/-- The action of `g ∈ ℤ/4` on an object of `PHil`. -/
abbrev act (X : PHil.{u}) (g : Z4) :
    X.obj.obj (SingleObj.star Z4) ⟶ X.obj.obj (SingleObj.star Z4) :=
  X.obj.map (X := SingleObj.star Z4) (Y := SingleObj.star Z4) g

/-- The component of a morphism of `PHil`: a bounded map. -/
abbrev comp {X Y : PHil.{u}} (f : X ⟶ Y) :
    X.obj.obj (SingleObj.star Z4) ⟶ Y.obj.obj (SingleObj.star Z4) :=
  f.hom.app (SingleObj.star Z4)

/-- Morphisms of `PHil` agree when their bounded maps agree. -/
theorem hom_ext' {X Y : PHil.{u}} {f g : X ⟶ Y} (h : comp f = comp g) : f = g :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x => by cases x; exact h))

/-- The adjoint of a morphism of `PHil` commutes with the actions. -/
noncomputable def daggerHom {X Y : PHil.{u}} (f : X ⟶ Y) : Y ⟶ X :=
  ObjectProperty.homMk
    { app := fun _ => ContinuousLinearMap.adjoint (comp f)
      naturality := fun a b g => by
        cases a; cases b
        have h := congrArg ContinuousLinearMap.adjoint (f.hom.naturality (X := SingleObj.star Z4)
          (Y := SingleObj.star Z4) (g⁻¹ : Z4))
        change ContinuousLinearMap.adjoint ((comp f).comp (act X g⁻¹)) =
          ContinuousLinearMap.adjoint ((act Y g⁻¹).comp (comp f)) at h
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, X.property,
          Y.property, inv_inv] at h
        exact h.symm }

/-- Scoped: the dagger of `PHil` is the Hermitian adjoint. -/
noncomputable scoped instance instDagger : DaggerCategory PHil.{u} where
  dagger f := daggerHom f
  dagger_id _ := hom_ext' ContinuousLinearMap.adjoint_id
  dagger_comp f g := hom_ext' (ContinuousLinearMap.adjoint_comp (comp g) (comp f))
  dagger_dagger f := hom_ext' (ContinuousLinearMap.adjoint_adjoint (comp f))

/-- The bounded map of `f†` is the Hermitian adjoint of that of `f`. -/
theorem comp_dagger {X Y : PHil.{u}} (f : X ⟶ Y) :
    comp f† = ContinuousLinearMap.adjoint (comp f) := rfl

/-- An isomorphism of `PHil` whose adjoint is its inverse is unitary. -/
theorem isUnitary_of_adjoint {X Y : PHil.{u}} (e : X ≅ Y)
    (h : ContinuousLinearMap.adjoint (comp e.hom) = comp e.inv) : IsUnitary e.hom := by
  have h' : e.hom† = e.inv := hom_ext' h
  exact ⟨by rw [h', Iso.hom_inv_id], by rw [h', Iso.inv_hom_id]⟩

/-- Axiom (a): `(f ⊗ g)† = f† ⊗ g†` in `PHil`. -/
theorem dagger_tensorHom {X₁ Y₁ X₂ Y₂ : PHil.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g)† = f† ⊗ₘ g† :=
  hom_ext' (SuperHilbert.adjoint_tensorHom (comp f) (comp g))

/-- Axiom (b): the associator of `PHil` is unitary. -/
theorem isUnitary_associator (X Y Z : PHil.{u}) : IsUnitary (α_ X Y Z).hom :=
  isUnitary_of_adjoint _ (LinearIsometryEquiv.adjoint_eq_symm
    (Hil.associatorEquiv (X.obj.obj _) (Y.obj.obj _) (Z.obj.obj _)))

/-- Axiom (b): the left unitor of `PHil` is unitary. -/
theorem isUnitary_leftUnitor (X : PHil.{u}) : IsUnitary (λ_ X).hom :=
  isUnitary_of_adjoint _ (LinearIsometryEquiv.adjoint_eq_symm
    (Hil.leftUnitorEquiv (X.obj.obj _)))

/-- Axiom (b): the right unitor of `PHil` is unitary. -/
theorem isUnitary_rightUnitor (X : PHil.{u}) : IsUnitary (ρ_ X).hom :=
  isUnitary_of_adjoint _ (LinearIsometryEquiv.adjoint_eq_symm
    (Hil.rightUnitorEquiv (X.obj.obj _)))

/-- The swap braiding of `PHil` is unitary. -/
theorem isUnitary_braiding (X Y : PHil.{u}) : IsUnitary (β_ X Y).hom :=
  isUnitary_of_adjoint _ (LinearIsometryEquiv.adjoint_eq_symm
    (Hil.braidingEquiv (X.obj.obj _) (Y.obj.obj _)))

/-- The action of `g` followed by that of `g⁻¹` is the identity. -/
theorem act_comp_act_inv (X : PHil.{u}) (g : Z4) : act X g ≫ act X g⁻¹ = 𝟙 _ := by
  rw [← Functor.map_comp, SingleObj.comp_as_mul]
  exact (congrArg (X.obj.map (X := SingleObj.star Z4) (Y := SingleObj.star Z4))
    (inv_mul_cancel g)).trans (X.obj.map_id (SingleObj.star Z4))

/-- The action of `g⁻¹` followed by that of `g` is the identity. -/
theorem act_inv_comp_act (X : PHil.{u}) (g : Z4) : act X g⁻¹ ≫ act X g = 𝟙 _ := by
  rw [← Functor.map_comp, SingleObj.comp_as_mul]
  exact (congrArg (X.obj.map (X := SingleObj.star Z4) (Y := SingleObj.star Z4))
    (mul_inv_cancel g)).trans (X.obj.map_id (SingleObj.star Z4))

/-- The action of a fixed `g` on `X` is a morphism of `PHil`: it commutes with the action of every
`k`, the group being commutative. -/
noncomputable def actHom (X : PHil.{u}) (g : Z4) : X ⟶ X :=
  ObjectProperty.homMk
    { app := fun _ => act X g
      naturality := fun a b k => by
        cases a; cases b
        change X.obj.map k ≫ X.obj.map g = X.obj.map g ≫ X.obj.map k
        rw [← Functor.map_comp, ← Functor.map_comp, SingleObj.comp_as_mul,
          SingleObj.comp_as_mul]
        exact congrArg (X.obj.map (X := SingleObj.star Z4) (Y := SingleObj.star Z4))
          (mul_comm g k) }

/-- The twist of `PHil`: the action of the generator, `θ_X = ρ_X(z)`, with inverse `ρ_X(z⁻¹)`. -/
noncomputable def twist (X : PHil.{u}) : X ≅ X where
  hom := actHom X gen
  inv := actHom X gen⁻¹
  hom_inv_id := hom_ext' (act_comp_act_inv X gen)
  inv_hom_id := hom_ext' (act_inv_comp_act X gen)

/-- The bounded map of the twist is the action `ρ(z)` of the generator. -/
theorem comp_twist_hom (X : PHil.{u}) : comp (twist X).hom = act X gen := rfl

/-- Scoped: `PHil` is balanced with the action of the generator as twist. -/
noncomputable scoped instance instBalanced : BalancedCategory PHil.{u} where
  twist := twist
  twist_naturality f := hom_ext' (f.hom.naturality (X := SingleObj.star Z4)
    (Y := SingleObj.star Z4) gen).symm
  twist_tensor X Y := by
    rw [SymmetricCategory.symmetry_assoc]
    exact hom_ext' rfl

/-- The twist of `PHil` is unitary: its adjoint `ρ(z)* = ρ(z⁻¹)` is its inverse, by unitarity
of the representation. -/
theorem isUnitary_twist (X : PHil.{u}) : IsUnitary (BalancedCategory.twist X).hom :=
  isUnitary_of_adjoint _ (X.property gen)

/-- `i⁴ = 1`. -/
theorem I_pow_four : Complex.I ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
  norm_num

/-- Powers of `i` depend only on the exponent modulo `4`. -/
theorem I_pow_mod (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, I_pow_four, one_pow, mul_one]

/-- The character of `ℤ/4` of weight `1`: `g ↦ i^g`. -/
noncomputable def chi : Z4 →* ℂ where
  toFun g := Complex.I ^ (Multiplicative.toAdd g).val
  map_one' := by
    change Complex.I ^ (0 : ZMod 4).val = 1
    rw [ZMod.val_zero, pow_zero]
  map_mul' a b := by
    change Complex.I ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val = _
    rw [ZMod.val_add, I_pow_mod, pow_add]

/-- The character takes the generator to `i`. -/
theorem chi_gen : chi gen = Complex.I := pow_one Complex.I

/-- The values of the character have modulus one: `i^g · conj (i^g) = 1`. -/
theorem chi_mul_conj (g : Z4) : chi g * (starRingEnd ℂ) (chi g) = 1 := by
  change Complex.I ^ _ * (starRingEnd ℂ) (Complex.I ^ _) = 1
  rw [map_pow, Complex.conj_I, ← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow]

/-- The conjugate of a value of the character is its value at the inverse. -/
theorem conj_chi (g : Z4) : (starRingEnd ℂ) (chi g) = chi g⁻¹ := by
  have h : chi g * chi g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h0 : chi g ≠ 0 := left_ne_zero_of_mul_eq_one h
  exact mul_left_cancel₀ h0 ((chi_mul_conj g).trans h.symm)

/-- The character of weight `1` acting on `ℂ`: `g ↦ i^g · id`. -/
noncomputable def charHom : Z4 →* End (Hil.tensorUnit.{u}) where
  toFun g := chi g • ContinuousLinearMap.id ℂ _
  map_one' := by
    rw [map_one, one_smul]
    rfl
  map_mul' g h := ContinuousLinearMap.ext fun x => by
    change chi (g * h) • x = chi g • (chi h • x)
    rw [map_mul, mul_smul]

/-- The action of the character on `ℂ` is unitary: the adjoint of `i^g · id` is `i^{-g} · id`. -/
theorem adjoint_char (g : Z4) :
    ContinuousLinearMap.adjoint (chi g • ContinuousLinearMap.id ℂ
      (Hil.tensorUnit.{u})) =
      chi g⁻¹ • ContinuousLinearMap.id ℂ (Hil.tensorUnit.{u}) := by
  rw [map_smulₛₗ, ContinuousLinearMap.adjoint_id, conj_chi]

/-- The line of weight `1`: `ℂ` on which the generator acts by `i`. -/
noncomputable def line : PHil.{u} :=
  ⟨SingleObj.functor charHom, fun g => adjoint_char g⟩

/-- The bounded map of the twist of the line of weight `1` is multiplication by `i^z`. -/
theorem comp_twist_line :
    comp (twist line.{u}).hom = chi gen • ContinuousLinearMap.id ℂ Hil.tensorUnit.{u} :=
  rfl

/-- On the line of weight `1` the adjoint of the twist `θ = i` is `-i`, not the twist. -/
theorem dagger_twist_line_ne : (twist line.{u}).hom† ≠ (twist line.{u}).hom := fun h => by
  have e := congrArg comp h
  rw [comp_dagger, comp_twist_line] at e
  have e2 : ContinuousLinearMap.adjoint (chi gen • ContinuousLinearMap.id ℂ
      (Hil.tensorUnit.{u})) = chi gen • ContinuousLinearMap.id ℂ _ := e
  rw [map_smulₛₗ, ContinuousLinearMap.adjoint_id, chi_gen, Complex.conj_I] at e2
  have e' := congrArg (fun f : Hil.tensorUnit.{u} →L[ℂ]
    Hil.tensorUnit.{u} => (ULift.down (f (ULift.up (1 : ℂ)))).im) e2
  change (-Complex.I * 1).im = (Complex.I * 1).im at e'
  norm_num at e'

end CategoryTheory.PhaseHilbert
