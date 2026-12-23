import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.GoodConnection
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Monoid algebras with a twisted action of a Lie–Rinehart ring

Let a Lie–Rinehart ring `L` over `A` act on an algebra `R` over `A` by derivations.  On the monoid
algebra of a commutative monoid with coefficients in `R` it acts by derivations that multiply the
elements of the monoid by the values of closed forms, additive in the element.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Detect.TwistedMonoidAlgebra`
* `SatakeTheory.CoarseFunctor.Detect.TwistedMonoidAlgebra.lie_mul`: the Leibniz rule.
-/

universe u v

noncomputable section

open ClassicalLanglands

namespace SatakeTheory.CoarseFunctor.Detect

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {M : Type} [AddCommMonoid M]

/-- The monoid algebra, on which a Lie–Rinehart ring acts through closed forms. -/
def TwistedMonoidAlgebra (_χ : M →+ closedForms A L) (R : Type u) [CommRing R] : Type u :=
  AddMonoidAlgebra R M

namespace TwistedMonoidAlgebra

variable (χ : M →+ closedForms A L) (R : Type u) [CommRing R]

instance : CommRing (TwistedMonoidAlgebra χ R) := inferInstanceAs (CommRing (AddMonoidAlgebra R M))

instance : Algebra R (TwistedMonoidAlgebra χ R) :=
  inferInstanceAs (Algebra R (AddMonoidAlgebra R M))

variable [Algebra A R]

instance : Algebra A (TwistedMonoidAlgebra χ R) :=
  inferInstanceAs (Algebra A (AddMonoidAlgebra R M))

instance : IsScalarTower A R (TwistedMonoidAlgebra χ R) :=
  inferInstanceAs (IsScalarTower A R (AddMonoidAlgebra R M))

variable {R}

/-- The multiples of an element of the monoid. -/
def single (m : M) : Twist (χ m) R →ₗ[A] TwistedMonoidAlgebra χ R where
  toFun r := AddMonoidAlgebra.single m ((toTwist (χ m) R).symm r)
  map_add' _ _ := AddMonoidAlgebra.single_add m _ _
  map_smul' _ _ := (AddMonoidAlgebra.smul_single _ _ _).symm

/-- The coefficient at an element of the monoid. -/
def coeff (m : M) : TwistedMonoidAlgebra χ R →ₗ[A] Twist (χ m) R where
  toFun f := toTwist (χ m) R (AddMonoidAlgebra.coeff f m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Module

omit [LieRinehartRing A L]

variable {χ}

theorem coeff_single_self (m : M) (r : Twist (χ m) R) : coeff χ m (single χ m r) = r :=
  Finsupp.single_eq_same

theorem coeff_single_of_ne {m m' : M} (h : m' ≠ m) (r : Twist (χ m) R) :
    coeff χ m' (single χ m r) = 0 :=
  Finsupp.single_eq_of_ne h

/-- The elements are the sums of multiples of elements of the monoid. -/
theorem induction {motive : TwistedMonoidAlgebra χ R → Prop} (f : TwistedMonoidAlgebra χ R)
    (single : ∀ m r, motive (single χ m r)) (add : ∀ f g, motive f → motive g → motive (f + g)) :
    motive f := by
  have h := single 0 0
  rw [map_zero] at h
  exact AddMonoidAlgebra.induction_linear f h add fun m r => single m (toTwist (χ m) R r)

/-- The product of multiples of elements of the monoid. -/
theorem single_mul_single (m m' : M) (r r' : R) :
    single χ m (toTwist (χ m) R r) * single χ m' (toTwist (χ m') R r') =
      single χ (m + m') (toTwist (χ (m + m')) R (r * r')) :=
  AddMonoidAlgebra.single_mul_single m m' r r'

end Module

variable [LieRingModule L R] [IsFlatConnection A L R]

/-- The action of an element of the Lie–Rinehart ring. -/
def lieHom (x : L) : TwistedMonoidAlgebra χ R →+ TwistedMonoidAlgebra χ R :=
  (Finsupp.liftAddHom fun m => (single χ m).toAddMonoidHom.comp
    ((AddMonoidHom.mk' (fun r => ⁅x, r⁆) (lie_add x)).comp (toTwist (χ m) R).toAddMonoidHom)).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

theorem lieHom_single (x : L) (m : M) (r : Twist (χ m) R) :
    lieHom χ x (single χ m r) = single χ m ⁅x, r⁆ :=
  Finsupp.liftAddHom_apply_single _ m _

/-- The twisted action. -/
instance : LieRingModule L (TwistedMonoidAlgebra χ R) where
  bracket x f := lieHom χ x f
  add_lie x y f := by
    change lieHom χ (x + y) f = lieHom χ x f + lieHom χ y f
    induction f using induction with
    | single m r => simp only [lieHom_single, add_lie, map_add]
    | add f g hf hg =>
      simp only [map_add, hf, hg]
      abel
  lie_add x := map_add (lieHom χ x)
  leibniz_lie x y f := by
    change lieHom χ x (lieHom χ y f) = lieHom χ ⁅x, y⁆ f + lieHom χ y (lieHom χ x f)
    induction f using induction with
    | single m r => simp only [lieHom_single, leibniz_lie x y r, map_add]
    | add f g hf hg =>
      simp only [map_add, hf, hg]
      abel

variable {χ}

/-- The multiples of an element of the monoid are a twisted connection. -/
@[simp]
theorem lie_single (x : L) (m : M) (r : Twist (χ m) R) : ⁅x, single χ m r⁆ = single χ m ⁅x, r⁆ :=
  lieHom_single χ x m r

/-- The coefficients are horizontal. -/
theorem coeff_lie (x : L) (m : M) (f : TwistedMonoidAlgebra χ R) :
    coeff χ m ⁅x, f⁆ = ⁅x, coeff χ m f⁆ := by
  induction f using induction with
  | single m' r =>
    rw [lie_single]
    by_cases h : m = m'
    · subst h
      rw [coeff_single_self, coeff_single_self]
    · rw [coeff_single_of_ne h, coeff_single_of_ne h, lie_zero]
  | add f g hf hg => rw [lie_add, map_add, map_add, lie_add, hf, hg]

instance : IsFlatConnection A L (TwistedMonoidAlgebra χ R) where
  smul_lie a x f := by
    induction f using induction with
    | single m r => rw [lie_single, lie_single, IsFlatConnection.smul_lie, map_smul]
    | add f g hf hg => rw [lie_add, lie_add, smul_add, hf, hg]
  lie_smul x a f := by
    induction f using induction with
    | single m r =>
      rw [← map_smul, lie_single, lie_single, IsFlatConnection.lie_smul, map_add, map_smul,
        map_smul]
    | add f g hf hg =>
      rw [smul_add, lie_add, lie_add, smul_add, smul_add, hf, hg]
      abel

/-- **The Leibniz rule.** -/
theorem lie_mul (hR : ∀ (x : L) (r r' : R), ⁅x, r * r'⁆ = ⁅x, r⁆ * r' + r * ⁅x, r'⁆) (x : L)
    (f g : TwistedMonoidAlgebra χ R) : ⁅x, f * g⁆ = ⁅x, f⁆ * g + f * ⁅x, g⁆ := by
  induction f using induction with
  | single m r =>
    induction g using induction with
    | single m' r' =>
      obtain ⟨r, rfl⟩ := (toTwist (χ m) R).surjective r
      obtain ⟨r', rfl⟩ := (toTwist (χ m') R).surjective r'
      rw [single_mul_single, lie_single, lie_single, lie_single, lie_toTwist, lie_toTwist,
        lie_toTwist, single_mul_single, single_mul_single, ← map_add, ← map_add, hR]
      congr 2
      rw [map_add, AddSubgroup.coe_add, LinearMap.add_apply, add_smul, add_mul, mul_add,
        smul_mul_assoc, mul_smul_comm]
      abel
    | add f g hf hg =>
      rw [mul_add, lie_add, lie_add, mul_add, mul_add, hf, hg]
      abel
  | add f g hf hg =>
    rw [add_mul, lie_add, lie_add, add_mul, add_mul, hf, hg]
    abel

end TwistedMonoidAlgebra

end SatakeTheory.CoarseFunctor.Detect

end
