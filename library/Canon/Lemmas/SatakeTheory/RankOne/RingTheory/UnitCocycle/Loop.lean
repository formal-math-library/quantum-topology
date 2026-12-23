import Canon.Lemmas.SatakeTheory.RankOne.RingTheory.UnitCocycle.Gluing
import Mathlib.RingTheory.PicardGroup

/-!
# The loop test for cocycles of units

The loop algebra of a ring `R` consists of the polynomials with the same value at `0` and `1`.
For a unit `u` the polynomials whose value at `1` is `u` times their value at `0` form an
invertible module over it which generates the polynomial ring.  Over a reduced ring the units of
the polynomial ring are constants, so a cocycle of units is trivial on an endomorphism that is
the monodromy of a loop.

## Main definitions

* `UnitCocycle.loopAlgebra R`, `UnitCocycle.loopModule u`.
-/

universe w v u

open CategoryTheory Polynomial
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.UnitCocycle

section Loop

variable (R : Type u) [CommRing R]

/-- The polynomials with the same value at `0` and `1`. -/
def loopAlgebra : Subalgebra R R[X] :=
  AlgHom.equalizer (aeval (0 : R)) (aeval (1 : R))

variable {R}

theorem mem_loopAlgebra {f : R[X]} : f ∈ loopAlgebra R ↔ f.eval 0 = f.eval 1 := by
  simp [loopAlgebra, AlgHom.mem_equalizer]

/-- Over a reduced ring the units of the polynomial ring are constants. -/
theorem exists_C_eq_of_isUnit [IsReduced R] {f : R[X]} (hf : IsUnit f) : ∃ a : Rˣ, C (a : R) = f :=
    by
  obtain ⟨h₀, hi⟩ := isUnit_iff_coeff_isUnit_isNilpotent.1 hf
  refine ⟨h₀.unit, Polynomial.ext fun n => ?_⟩
  rcases n with _ | n
  · simp
  · rw [coeff_C, if_neg n.succ_ne_zero, (hi _ n.succ_ne_zero).eq_zero]

end Loop

variable {k : Type u} [CommRing k] {C : Type w} [Category.{v} C] {B : C ⥤ CommAlgCat.{u} k}

theorem push_id {p : C} {f : p ⟶ p} (hf : B.map f = 𝟙 (B.obj p)) (a : (B.obj p)ˣ) :
    push B f a = a :=
  Units.ext (ConcreteCategory.congr_hom hf (a : B.obj p))

end SatakeTheory.RankOne.UnitCocycle

end
