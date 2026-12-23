import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Derivation.Basic

/-!
# Derivations of a ring on the sections over its spectrum

A derivation of a commutative ring extends uniquely to each localization, and so to the sections
of the structure sheaf over every open subset of the spectrum, one point at a time.
-/

noncomputable section

universe u v

namespace SatakePackage.Derivation

variable {R : Type v} {A B : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B]
  [Algebra A B]

/-- The first-order thickening along a derivation: `a ↦ a + D a · ε` in the dual numbers over
`B`. -/
def thicken (D : Derivation R A A) : A →+* TrivSqZeroExt B B where
  toFun a := TrivSqZeroExt.inl (algebraMap A B a) + TrivSqZeroExt.inr (algebraMap A B (D a))
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' a b := TrivSqZeroExt.ext (by simp) (by simp; ring)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' a b := TrivSqZeroExt.ext (by simp) (by simp)

variable (M : Submonoid A) [IsLocalization M B]

/-- The thickening extended to a localization. -/
def thickenLocalization (D : Derivation R A A) : B →+* TrivSqZeroExt B B :=
  IsLocalization.lift (M := M) (g := thicken (B := B) D) fun y =>
    TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by simpa [thicken] using IsLocalization.map_units B y)

/-- The extension of a derivation of `A` to a localization `B` of `A`, as an additive map. -/
def localize (D : Derivation R A A) : B →+ B where
  toFun b := (thickenLocalization M D b).snd
  map_zero' := by simp
  map_add' a b := by simp

theorem fst_thickenLocalization (D : Derivation R A A) (b : B) :
    (thickenLocalization M D b).fst = b := by
  have h : ((TrivSqZeroExt.fstHom B B B).toRingHom.comp (thickenLocalization M D)) =
      RingHom.id B := IsLocalization.ringHom_ext M (RingHom.ext fun a => by
        simp [thickenLocalization, thicken])
  exact RingHom.congr_fun h b

@[simp]
theorem localize_algebraMap (D : Derivation R A A) (a : A) :
    localize (B := B) M D (algebraMap A B a) = algebraMap A B (D a) := by
  simp [localize, thickenLocalization, thicken]

theorem localize_mul (D : Derivation R A A) (a b : B) :
    localize M D (a * b) = a * localize M D b + localize M D a * b := by
  simp [localize, fst_thickenLocalization]

end SatakePackage.Derivation
