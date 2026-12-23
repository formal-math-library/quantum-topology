import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Natural endomorphisms of the units are powers

A natural endomorphism of the units of algebras over a field is a power map, given by its value at
the coordinate of the Laurent polynomials, a group-like element.  If it is injective over an
algebraically closed field of characteristic zero, it is the identity or the inverse.

## Main results

* `SatakeTheory.exists_zpow_of_natural`, `SatakeTheory.zpow_eq_one_or_neg_one`.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace SatakeTheory

variable {k : Type u} [Field k]

/-- **A natural endomorphism of the units is a power map.** -/
theorem exists_zpow_of_natural {θ : ∀ R : CommAlgCat.{u} k, Rˣ →* Rˣ}
    (hθ : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (x : Rˣ),
      θ S (Units.map f.hom.toRingHom.toMonoidHom x) =
        Units.map f.hom.toRingHom.toMonoidHom (θ R x)) :
    ∃ b : ℤ, ∀ (R : CommAlgCat.{u} k) (x : Rˣ), θ R x = x ^ b := by
  let A := CommAlgCat.of k (AddMonoidAlgebra k ℤ)
  let B := CommAlgCat.of k (AddMonoidAlgebra k ℤ ⊗[k] AddMonoidAlgebra k ℤ)
  let T : Multiplicative ℤ →* Aˣ := (Units.map (AddMonoidAlgebra.of k ℤ)).comp
    (toUnits (G := Multiplicative ℤ)).toMonoidHom
  let t : Aˣ := T (.ofAdd 1)
  let Δ : A ⟶ B := CommAlgCat.ofHom (Bialgebra.comulAlgHom k _)
  let i₁ : A ⟶ B := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let i₂ : A ⟶ B := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  let ε : A ⟶ CommAlgCat.of k k := CommAlgCat.ofHom (Bialgebra.counitAlgHom k _)
  have hi : ∀ a : A, i₁.hom a * i₂.hom a = a ⊗ₜ[k] a := fun a =>
    (Algebra.TensorProduct.tmul_mul_tmul a 1 1 a).trans (by rw [mul_one, one_mul])
  have hu : IsGroupLikeElem k (θ A t : AddMonoidAlgebra k ℤ) := by
    constructor
    · have h := congrArg Units.val (hθ ε t)
      have ht : Units.map ε.hom.toRingHom.toMonoidHom t = 1 :=
        Units.ext (AddMonoidAlgebra.isGroupLikeElem_of _).counit_eq_one
      rw [ht, map_one] at h
      exact h.symm
    · have h := congrArg Units.val (hθ Δ t)
      have ht : Units.map Δ.hom.toRingHom.toMonoidHom t = Units.map i₁.hom.toRingHom.toMonoidHom t *
          Units.map i₂.hom.toRingHom.toMonoidHom t :=
        Units.ext ((AddMonoidAlgebra.isGroupLikeElem_of _).comul_eq_tmul_self.trans (hi _).symm)
      rw [ht, map_mul, hθ, hθ] at h
      exact h.symm.trans (hi _)
  obtain ⟨b, hb⟩ := AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_of.1 hu
  refine ⟨b.toAdd, fun R x => ?_⟩
  let φ : A ⟶ R := CommAlgCat.ofHom (AddMonoidAlgebra.lift k R ℤ
    ((Units.coeHom R).comp (zpowersHom Rˣ x)))
  have hφ : ∀ n, Units.map φ.hom.toRingHom.toMonoidHom (T n) = x ^ n.toAdd := fun n =>
    Units.ext ((AddMonoidAlgebra.lift_of _ n).trans (by simp))
  have hx : Units.map φ.hom.toRingHom.toMonoidHom t = x := (hφ _).trans (zpow_one x)
  calc θ R x = Units.map φ.hom.toRingHom.toMonoidHom (θ A t) := by rw [← hθ, hx]
    _ = Units.map φ.hom.toRingHom.toMonoidHom (T b) := congrArg _ (Units.ext hb.symm)
    _ = _ := hφ b

/-- A power map of the units of an algebraically closed field of characteristic zero is injective
only for the powers one and minus one. -/
theorem zpow_eq_one_or_neg_one [IsAlgClosed k] [CharZero k] {b : ℤ}
    (hb : ∀ x : kˣ, x ^ b = 1 → x = 1) : b = 1 ∨ b = -1 := by
  rcases eq_or_ne b 0 with rfl | h₀
  · exact absurd (congrArg Units.val (hb (Units.mk0 2 two_ne_zero) (zpow_zero _))) (by simp)
  have : NeZero b.natAbs := ⟨Int.natAbs_ne_zero.2 h₀⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k b.natAbs
  have hu : IsPrimitiveRoot (hζ.isUnit (NeZero.ne _)).unit b.natAbs :=
    IsPrimitiveRoot.coe_units_iff.1 hζ
  have h := hb _ ((hu.zpow_eq_one_iff_dvd b).2 (Int.natAbs_dvd.2 dvd_rfl))
  exact Int.natAbs_eq_iff.1 (hu.unique (h ▸ IsPrimitiveRoot.one))

end SatakeTheory

end
