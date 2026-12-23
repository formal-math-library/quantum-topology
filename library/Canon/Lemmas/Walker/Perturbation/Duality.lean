/-
The hermitian form of the cup product and the direction of a handle.
-/
import Canon.Lemmas.Walker.Frames.NullVectors
import Canon.Lemmas.Walker.Perturbation.TwistNormal

/-!
# Duality of a separating curve and its handle

Let `a`, `b` be standard generators of a surface group and `χ` a character.  The hermitian form of
the cup product pairs a crossed homomorphism `z` with the direction of the handle `i` to `-i` times
the value of `z` at the curve `⁅a i, b i⁆` that cuts off this handle.

## Main results

* `ComparisonTheorems.Walker.hermitianForm_handleDirection`
-/

open Matrix SU2Rep WittenVolume
open scoped ComplexConjugate

namespace ComparisonTheorems.Walker

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ} {χ : Γ →* Circle} {z w : Γ → ℂ}

/-- The contribution of one handle `x`, `y` to the cup product on the surface. -/
theorem cup_handle (hz : IsCrossed χ z) (w : Γ → ℂ) {c : Γ} (hc : χ c = 1) (x y : Γ) :
    cup χ z w c x - cup χ z w (c * x * y * x⁻¹) x + cup χ z w (c * x) y -
        cup χ z w (c * (x * y * x⁻¹ * y⁻¹)) y =
      z c * conj ((1 - (χ y : ℂ) ^ 2) * w x - (1 - (χ x : ℂ) ^ 2) * w y) -
        ((1 - (χ y : ℂ) ^ 2) * z x + (χ x : ℂ) ^ 2 * z y) * conj ((χ y : ℂ) ^ 2 * w x) +
        z x * conj ((χ x : ℂ) ^ 2 * w y) -
        ((1 - (χ y : ℂ) ^ 2) * z x - (1 - (χ x : ℂ) ^ 2) * z y) * conj (w y) := by
  have h1 : z (c * x) = z c + z x := by rw [hz, hc, Circle.coe_one, one_pow, one_mul]
  have h2 : z (c * (x * y * x⁻¹ * y⁻¹)) = z c + ((1 - (χ y : ℂ) ^ 2) * z x -
      (1 - (χ x : ℂ) ^ 2) * z y) := by
    rw [hz, hc, Circle.coe_one, one_pow, one_mul, hz.apply_commutator]
  have h3 : z (c * x * y * x⁻¹) = z c + ((1 - (χ y : ℂ) ^ 2) * z x + (χ x : ℂ) ^ 2 * z y) := by
    have h4 : z (c * (x * y * x⁻¹ * y⁻¹)) = z (c * x * y * x⁻¹ * y⁻¹) := by simp only [mul_assoc]
    have h5 := hz (c * x * y * x⁻¹ * y⁻¹) y
    rw [inv_mul_cancel_right, ← h4, h2] at h5
    rw [h5]
    simp [hc]
    ring
  have e1 : χ (c * x) = χ x := by simp [hc]
  have e2 : χ (c * x * y * x⁻¹) = χ y := by simp [hc]
  have e3 : χ (c * (x * y * x⁻¹ * y⁻¹)) = 1 := by simp [hc]
  simp only [cup, h1, h2, h3, e1, e2, e3, hc, Circle.coe_one, one_pow, one_mul, map_sub, map_mul,
    map_one]
  ring

/-- The cup product on the surface as a sum over the handles. -/
theorem cupForm_eq_sum (hz : IsCrossed χ z) (w : Γ → ℂ) :
    cupForm a b χ z w = ∑ k : Fin g, (z (commutatorProd a b k) *
      conj ((1 - (χ (b k) : ℂ) ^ 2) * w (a k) - (1 - (χ (a k) : ℂ) ^ 2) * w (b k)) -
        ((1 - (χ (b k) : ℂ) ^ 2) * z (a k) + (χ (a k) : ℂ) ^ 2 * z (b k)) *
          conj ((χ (b k) : ℂ) ^ 2 * w (a k)) +
        z (a k) * conj ((χ (a k) : ℂ) ^ 2 * w (b k)) -
        ((1 - (χ (b k) : ℂ) ^ 2) * z (a k) - (1 - (χ (a k) : ℂ) ^ 2) * z (b k)) * conj (w (b k))) :=
  Finset.sum_congr rfl fun k _ =>
    cup_handle hz w (character_commutatorProd χ a b k) (a k) (b k)

/-- The square of the value of a character times its conjugate. -/
theorem character_sq_mul_conj (χ : Γ →* Circle) (γ : Γ) :
    (χ γ : ℂ) ^ 2 * conj ((χ γ : ℂ) ^ 2) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, Circle.norm_coe]
  simp

/-- The direction of a handle vanishes on the products of the commutators. -/
theorem IsHandleDirection.apply_commutatorProd {i : Fin g} {e : Γ → ℂ}
    (he : IsHandleDirection a b i χ e) (k : ℕ) : e (commutatorProd a b k) = 0 := by
  refine (List.prod_induction (p := fun γ => χ γ = 1 ∧ e γ = 0) (fun γ δ hγ hδ => ?_)
    ⟨map_one χ, he.1.apply_one⟩ fun γ hγ => ?_).2
  · exact ⟨by rw [map_mul, hγ.1, hδ.1, one_mul], by rw [he.1, hγ.2, hδ.2, mul_zero, add_zero]⟩
  · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 (List.mem_of_mem_take hγ)
    refine ⟨by simp, ?_⟩
    have h0 := he.2 (j, 0)
    have h1 := he.2 (j, 1)
    simp only [standardTuple_zero, standardTuple_one] at h0 h1
    rw [he.1.apply_commutator, h0, h1]
    split_ifs <;> ring

/-- **Duality.**  The hermitian form pairs a crossed homomorphism with the direction of the handle
`i` to `-i` times its value at the curve that cuts off the handle. -/
theorem hermitianForm_handleDirection {i : Fin g} {e : Γ → ℂ} (he : IsHandleDirection a b i χ e)
    (hz : IsCrossed χ z) :
    hermitianForm a b χ z e = -Complex.I * z (handle (standardTuple a b) i) := by
  have h0 := fun k => he.2 (k, 0)
  have h1 := fun k => he.2 (k, 1)
  simp only [standardTuple_zero, standardTuple_one] at h0 h1
  have hα := character_sq_mul_conj χ (a i)
  have hβ := character_sq_mul_conj χ (b i)
  have e1 : cupForm a b χ z e = -z (handle (standardTuple a b) i) := by
    rw [cupForm_eq_sum hz, Finset.sum_eq_single i, handle, hz.apply_commutator]
    · simp only [h0, h1, if_true, standardTuple_zero, standardTuple_one, map_sub, map_mul, map_one]
      linear_combination conj ((χ (b i) : ℂ) ^ 2) * z (b i) * hα -
        conj ((χ (a i) : ℂ) ^ 2) * z (a i) * hβ
    · intro k _ hk
      simp [h0, h1, hk]
    · simp
  have e2 : cupForm a b χ e z = conj (z (handle (standardTuple a b) i)) := by
    rw [cupForm_eq_sum he.1, Finset.sum_eq_single i, handle, hz.apply_commutator]
    · simp only [h0, h1, if_true, standardTuple_zero, standardTuple_one, map_sub, map_mul, map_one,
        he.apply_commutatorProd]
      linear_combination conj (z (a i)) * hβ - conj (z (b i)) * hα
    · intro k _ hk
      simp [h0, h1, hk, he.apply_commutatorProd]
    · simp
  rw [hermitianForm, e1, e2, Complex.conj_conj]
  ring

end ComparisonTheorems.Walker
