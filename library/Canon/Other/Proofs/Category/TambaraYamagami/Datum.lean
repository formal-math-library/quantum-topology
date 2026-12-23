import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.RingTheory.IntegralDomain

/-!
# Data of Tambara–Yamagami categories

The categories with simple objects the elements of a finite group `A` and one further object are
parametrised by a non-degenerate symmetric bicharacter of `A` and a square root of `1 / |A|`.
-/

namespace Canon

universe v u

/-- A triple `(A, χ, τ)` as in the classification of Tambara and Yamagami, for a given finite group
`A`: a symmetric non-degenerate bicharacter `χ` with values in the units of `k` and a scalar `τ`
with `τ ^ 2 = 1 / |A|`.



-/
@[ext]
structure TambaraYamagamiDatum (k : Type v) [Field k] (A : Type u) [Group A] [Fintype A] where
  /-- The bicharacter. -/
  chi : A →* A →* kˣ
  chi_symm : ∀ a b, chi a b = chi b a
  chi_nondegenerate : Function.Injective chi
  /-- The square root of `1 / |A|`. -/
  tau : k
  tau_sq : tau ^ 2 * (Fintype.card A : k) = 1

namespace TambaraYamagamiDatum

variable {k : Type v} [Field k] {A : Type u} [Group A] [Fintype A]
  (D : TambaraYamagamiDatum k A)

include D in
/-- A group with such a datum is commutative. -/
protected theorem mul_comm (a b : A) : a * b = b * a :=
  D.chi_nondegenerate (by
    rw [map_mul, map_mul]
    exact _root_.mul_comm (D.chi a) (D.chi b))

theorem tau_ne_zero : D.tau ≠ 0 := fun h => by simpa [h] using D.tau_sq

theorem chi_ne_zero (a b : A) : (D.chi a b : k) ≠ 0 := Units.ne_zero _

/-- The rows of a non-degenerate bicharacter are orthogonal. -/
theorem sum_chi [DecidableEq A] (c : A) :
    ∑ q, (D.chi c q : k) = if c = 1 then (Fintype.card A : k) else 0 := by
  classical
  have h := sum_hom_units ((Units.coeHom k).comp (D.chi c))
  simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply] at h
  rw [h]
  by_cases hc : c = 1
  · subst hc
    rw [if_pos (by ext; simp), if_pos rfl]
  · rw [if_neg, if_neg hc, Nat.cast_zero]
    intro h1
    refine hc (D.chi_nondegenerate ?_)
    ext q
    simpa using DFunLike.congr_fun h1 q

/-- Orthogonality in the form used for the associativity constraint. -/
theorem sum_chi_div [DecidableEq A] (p p' : A) :
    ∑ q, (D.tau * (D.chi p q : k)⁻¹) * (D.tau * (D.chi q p' : k)) =
      if p = p' then 1 else 0 := by
  have h : ∀ q, (D.tau * (D.chi p q : k)⁻¹) * (D.tau * (D.chi q p' : k)) =
      D.tau ^ 2 * (D.chi (p⁻¹ * p') q : k) := fun q => by
    rw [map_mul, map_inv, D.chi_symm q p']
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val]
    ring
  simp only [h, ← Finset.mul_sum, D.sum_chi, inv_mul_eq_one]
  split_ifs with hp
  · exact D.tau_sq
  · exact mul_zero _

/-- Three pairs of bicharacter values contract to one, which is the pentagon equation for four
copies of the non-invertible object. -/
theorem sum_tau_chi [DecidableEq A] (p t e : A) :
    ∑ q, (D.tau * (D.chi p q : k)⁻¹) * (D.chi q e : k) * (D.tau * (D.chi q t : k)⁻¹) =
      if p * t = e then 1 else 0 := by
  have h : ∀ q, (D.tau * (D.chi p q : k)⁻¹) * (D.chi q e : k) * (D.tau * (D.chi q t : k)⁻¹) =
      D.tau ^ 2 * (D.chi ((p * t)⁻¹ * e) q : k) := fun q => by
    rw [map_mul, map_inv, map_mul, D.chi_symm q e, D.chi_symm q t]
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  simp only [h, ← Finset.mul_sum, D.sum_chi, inv_mul_eq_one]
  split_ifs with hp
  · exact D.tau_sq
  · exact mul_zero _

end TambaraYamagamiDatum

end Canon
