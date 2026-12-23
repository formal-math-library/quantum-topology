import Canon.ClassicalLanglands.LieRinehartDeRham
import Canon.DerivedGeometry.DifferentialOperator

/-!
# D-modules as flat connections over Lie–Rinehart rings

A field action of a Lie–Rinehart ring `L` over `A` in a ring `D` consists of functions and vector
fields in `D` with the commutation rules of differential operators.  Through it each module over
`D` is a flat connection over `L`.  The basic example are the differential operators of `A`.

## Main definitions

* `SatakeTheory.CoarseFunctor.Point.FieldAction`
* `SatakeTheory.CoarseFunctor.Point.FieldAction.Connection`: the flat connection of a module.
* `SatakeTheory.CoarseFunctor.Point.operatorAction`: the action in the differential operators.
-/

universe u v w w'

open ClassicalLanglands DerivedGeometry

namespace SatakeTheory.CoarseFunctor.Point

/-- Functions and vector fields of a Lie–Rinehart ring in a ring `D`, with the commutation rules of
differential operators: a ring map out of the enveloping ring. -/
structure FieldAction (A : Type u) [CommRing A] (L : Type v) [LieRing L] [Module A L]
    [LieRingModule L A] [LieRinehartRing A L] (D : Type w) [Ring D] where
  /-- The functions. -/
  coeff : A →+* D
  /-- The vector fields. -/
  field : L →+ D
  field_smul (a : A) (x : L) : field (a • x) = coeff a * field x
  field_lie (x y : L) : field ⁅x, y⁆ = field x * field y - field y * field x
  field_mul_coeff (x : L) (a : A) : field x * coeff a = coeff a * field x + coeff ⁅x, a⁆

namespace FieldAction

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {D : Type w} [Ring D] (ρ : FieldAction A L D)

/-- A module over `D` as a flat connection over the Lie–Rinehart ring. -/
def Connection (_ρ : FieldAction A L D) (K : Type w') : Type w' := K

variable (K : Type w') [AddCommGroup K] [Module D K]

instance : AddCommGroup (ρ.Connection K) := inferInstanceAs (AddCommGroup K)

instance : Module D (ρ.Connection K) := inferInstanceAs (Module D K)

/-- The functions act through `D`. -/
instance : Module A (ρ.Connection K) := Module.compHom K ρ.coeff

/-- The vector fields act through `D`. -/
instance : LieRingModule L (ρ.Connection K) where
  bracket x κ := ρ.field x • κ
  add_lie x y κ := by rw [map_add, add_smul]
  lie_add x := smul_add (ρ.field x)
  leibniz_lie x y κ := by
    change ρ.field x • ρ.field y • κ = ρ.field ⁅x, y⁆ • κ + ρ.field y • ρ.field x • κ
    rw [ρ.field_lie, sub_smul, smul_smul, smul_smul, sub_add_cancel]

variable {K}

/-- An element of a module over `D` as one of the flat connection. -/
def toConnection : K ≃+ ρ.Connection K := AddEquiv.refl K

theorem smul_toConnection (a : A) (κ : K) :
    a • ρ.toConnection κ = ρ.toConnection (ρ.coeff a • κ) := rfl

theorem lie_toConnection (x : L) (κ : K) :
    ⁅x, ρ.toConnection κ⁆ = ρ.toConnection (ρ.field x • κ) := rfl

instance : IsFlatConnection A L (ρ.Connection K) where
  smul_lie a x κ := by
    obtain ⟨κ, rfl⟩ := ρ.toConnection.surjective κ
    simp only [lie_toConnection, smul_toConnection, ρ.field_smul, mul_smul]
  lie_smul x a κ := by
    obtain ⟨κ, rfl⟩ := ρ.toConnection.surjective κ
    simp only [lie_toConnection, smul_toConnection, ← map_add, smul_smul, ← add_smul,
      ρ.field_mul_coeff, add_comm]

variable {K' : Type w'} [AddCommGroup K'] [Module D K']

/-- A map of modules over `D` as a map of the flat connections. -/
def map (f : K →ₗ[D] K') : ρ.Connection K →ₗ[A] ρ.Connection K' where
  toFun κ := ρ.toConnection (f (ρ.toConnection.symm κ))
  map_add' κ κ' := by simp
  map_smul' a κ := f.map_smul (ρ.coeff a) _

@[simp]
theorem map_toConnection (f : K →ₗ[D] K') (κ : K) :
    ρ.map f (ρ.toConnection κ) = ρ.toConnection (f κ) := rfl

/-- Maps of modules over `D` are horizontal. -/
theorem map_lie (f : K →ₗ[D] K') (x : L) (κ : ρ.Connection K) : ρ.map f ⁅x, κ⁆ = ⁅x, ρ.map f κ⁆ :=
  congrArg ρ.toConnection (f.map_smul (ρ.field x) _)

end FieldAction

section Operators

variable (k : Type*) [CommRing k] (A : Type u) [CommRing A] [Algebra k A] {L : Type v} [LieRing L]
  [LieAlgebra k L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
  [LieRinehartAlgebra k A L]

/-- The action of an element of a Lie–Rinehart algebra on functions, as a differential operator. -/
def fieldOperator (x : L) : differentialOperators k A :=
  ⟨(LieRinehartAlgebra.anchor k A L x : A →ₗ[k] A), 1, Derivation.isDifferentialOperatorLE_one _⟩

theorem fieldOperator_apply (x : L) (a : A) :
    (fieldOperator k A x : Module.End k A) a = ⁅x, a⁆ := rfl

variable (L) in
/-- The functions and vector fields of a Lie–Rinehart algebra in the differential operators. -/
def operatorAction : FieldAction A L (differentialOperators k A) where
  coeff := (mulOperator (k := k)).toRingHom
  field := AddMonoidHom.mk' (fieldOperator k A) fun x y =>
    Subtype.ext (LinearMap.ext fun a => add_lie x y a)
  field_smul a x := Subtype.ext (LinearMap.ext fun b => LieRinehartRing.lie_smul_eq_mul a b x)
  field_lie x y := Subtype.ext (LinearMap.ext fun a => lie_lie x y a)
  field_mul_coeff x a :=
    Subtype.ext (LinearMap.ext fun b => LieRinehartRing.leibniz_mul_right x a b)

end Operators

end SatakeTheory.CoarseFunctor.Point
