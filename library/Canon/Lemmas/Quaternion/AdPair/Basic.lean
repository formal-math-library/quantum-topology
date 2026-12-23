/-
Conjugates of `i` and `j` by unit quaternions.
-/
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.Quaternion

/-!
# Conjugates of `i` and `j` by unit quaternions

* `Quaternion.ImPairs`: the pairs `(a, b)` of quaternions with `a² = b² = -1` and `a b = -b a`.
* `Quaternion.adPair`: the pair `(p i p̄, p j p̄)` of conjugates of the quaternions `i` and `j` by
  the unit quaternion `p`.
* `Quaternion.mul_star_sphere`: a unit quaternion times its conjugate is `1`.
* `Quaternion.star_mul_sphere`: the conjugate of a unit quaternion times the quaternion is `1`.
* `Quaternion.conj_mul_conj`: conjugation by a unit quaternion is multiplicative.
* `Quaternion.mul_conj`: conjugation by a product of two quaternions is the composition of the
  conjugations.
* `Quaternion.imI_mul_imI`: the quaternion `i` is a square root of `-1`.
-/

open Metric
open scoped Quaternion

noncomputable section

namespace Quaternion

/-- The pairs `(a, b)` of real quaternions with `a² = b² = -1` and `a b = -b a`: two
orthogonal imaginary quaternions of norm one. -/
def ImPairs : Set (ℍ[ℝ] × ℍ[ℝ]) :=
  {r | r.1 * r.1 = -1 ∧ r.2 * r.2 = -1 ∧ r.1 * r.2 = -(r.2 * r.1)}

/-- The pair `(p i p̄, p j p̄)` of conjugates of the quaternions `i` and `j` by the unit
quaternion `p`. -/
def adPair (p : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ] × ℍ[ℝ] :=
  ((p : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ * star (p : ℍ[ℝ]), (p : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ * star (p : ℍ[ℝ]))

/-- A unit quaternion times its conjugate is `1`. -/
theorem mul_star_sphere (p : sphere (0 : ℍ[ℝ]) 1) : (p : ℍ[ℝ]) * star (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]
  simp

/-- The conjugate of a unit quaternion times the quaternion is `1`. -/
theorem star_mul_sphere (p : sphere (0 : ℍ[ℝ]) 1) : star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
  simp

/-- Conjugation by a unit quaternion is multiplicative. -/
theorem conj_mul_conj (p : sphere (0 : ℍ[ℝ]) 1) (a b : ℍ[ℝ]) :
    (p : ℍ[ℝ]) * a * star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * b * star (p : ℍ[ℝ])) =
      (p : ℍ[ℝ]) * (a * b) * star (p : ℍ[ℝ]) := by
  calc (p : ℍ[ℝ]) * a * star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * b * star (p : ℍ[ℝ]))
      = (p : ℍ[ℝ]) * a * (star (p : ℍ[ℝ]) * (p : ℍ[ℝ])) * b * star (p : ℍ[ℝ]) := by
        simp only [mul_assoc]
    _ = (p : ℍ[ℝ]) * (a * b) * star (p : ℍ[ℝ]) := by
        rw [star_mul_sphere, mul_one, mul_assoc (p : ℍ[ℝ]) a b]

/-- Conjugation by a product of two quaternions is the composition of the conjugations. -/
theorem mul_conj (p q c : ℍ[ℝ]) : p * q * c * star (p * q) = p * (q * c * star q) * star p := by
  rw [star_mul]
  simp only [mul_assoc]

/-- The quaternion `i` is a square root of `-1`. -/
theorem imI_mul_imI : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ = -1 := by
  ext <;> simp

/-- Conjugating back: `p̄ (p c p̄) p = c` for a unit quaternion `p`. -/
theorem star_conj_conj (p : sphere (0 : ℍ[ℝ]) 1) (c : ℍ[ℝ]) :
    star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * c * star (p : ℍ[ℝ])) * (p : ℍ[ℝ]) = c := by
  calc star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * c * star (p : ℍ[ℝ])) * (p : ℍ[ℝ])
      = star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) * c * (star (p : ℍ[ℝ]) * (p : ℍ[ℝ])) := by
        simp only [mul_assoc]
    _ = c := by rw [star_mul_sphere, one_mul, mul_one]

/-- Conjugating back: `p (p̄ c p) p̄ = c` for a unit quaternion `p`. -/
theorem conj_star_conj (p : sphere (0 : ℍ[ℝ]) 1) (c : ℍ[ℝ]) :
    (p : ℍ[ℝ]) * (star (p : ℍ[ℝ]) * c * (p : ℍ[ℝ])) * star (p : ℍ[ℝ]) = c := by
  calc (p : ℍ[ℝ]) * (star (p : ℍ[ℝ]) * c * (p : ℍ[ℝ])) * star (p : ℍ[ℝ])
      = (p : ℍ[ℝ]) * star (p : ℍ[ℝ]) * c * ((p : ℍ[ℝ]) * star (p : ℍ[ℝ])) := by
        simp only [mul_assoc]
    _ = c := by rw [mul_star_sphere, one_mul, mul_one]

/-- The inverse conjugation by a unit quaternion is multiplicative. -/
theorem star_conj_mul_star_conj (p : sphere (0 : ℍ[ℝ]) 1) (a b : ℍ[ℝ]) :
    star (p : ℍ[ℝ]) * a * (p : ℍ[ℝ]) * (star (p : ℍ[ℝ]) * b * (p : ℍ[ℝ])) =
      star (p : ℍ[ℝ]) * (a * b) * (p : ℍ[ℝ]) := by
  calc star (p : ℍ[ℝ]) * a * (p : ℍ[ℝ]) * (star (p : ℍ[ℝ]) * b * (p : ℍ[ℝ]))
      = star (p : ℍ[ℝ]) * a * ((p : ℍ[ℝ]) * star (p : ℍ[ℝ])) * b * (p : ℍ[ℝ]) := by
        simp only [mul_assoc]
    _ = star (p : ℍ[ℝ]) * (a * b) * (p : ℍ[ℝ]) := by
        rw [mul_star_sphere, mul_one, mul_assoc (star (p : ℍ[ℝ])) a b]

/-- A quaternion whose squared norm is `1` has norm `1`. -/
theorem norm_eq_one_of_normSq_eq_one {q : ℍ[ℝ]} (h : normSq q = 1) : ‖q‖ = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg q]

/-- If `a` and `c` are square roots of `-1` with `a ≠ -c`, then `a` is the conjugate of `c` by
the unit quaternion `(a + c) / ‖a + c‖`. -/
theorem exists_conj_eq_of_add_ne_zero {c a : ℍ[ℝ]} (hc : c * c = -1) (ha : a * a = -1)
    (hne : a + c ≠ 0) : ∃ p : sphere (0 : ℍ[ℝ]) 1, (p : ℍ[ℝ]) * c * star (p : ℍ[ℝ]) = a := by
  have hn : ‖a + c‖ ≠ 0 := norm_ne_zero_iff.2 hne
  have hmem : (‖a + c‖⁻¹ : ℝ) • (a + c) ∈ sphere (0 : ℍ[ℝ]) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have h1 : (a + c) * c = a * (a + c) := by
    rw [add_mul, mul_add, hc, ha, add_comm]
  have h2 : ((‖a + c‖⁻¹ : ℝ) • (a + c)) * c = a * ((‖a + c‖⁻¹ : ℝ) • (a + c)) := by
    rw [smul_mul_assoc, h1, mul_smul_comm]
  refine ⟨⟨_, hmem⟩, ?_⟩
  have h3 := mul_star_sphere ⟨_, hmem⟩
  calc ((‖a + c‖⁻¹ : ℝ) • (a + c)) * c * star ((‖a + c‖⁻¹ : ℝ) • (a + c))
      = a * (((‖a + c‖⁻¹ : ℝ) • (a + c)) * star ((‖a + c‖⁻¹ : ℝ) • (a + c))) := by
        rw [h2, mul_assoc]
    _ = a := by rw [h3, mul_one]

/-- The conjugate of `i` by the unit quaternion `j` is `-i`. -/
theorem imJ_conj_imI :
    (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ * star (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) = -⟨0, 1, 0, 0⟩ := by
  ext <;> simp

/-- Every square root of `-1` is a conjugate of `i` by a unit quaternion. -/
theorem exists_conj_imI_eq {a : ℍ[ℝ]} (ha : a * a = -1) :
    ∃ p : sphere (0 : ℍ[ℝ]) 1, (p : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ * star (p : ℍ[ℝ]) = a := by
  by_cases hne : a + ⟨0, 1, 0, 0⟩ = 0
  · have hmem : (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) ∈ sphere (0 : ℍ[ℝ]) 1 :=
      mem_sphere_zero_iff_norm.2 (norm_eq_one_of_normSq_eq_one
        ((Quaternion.normSq_def' _).trans (by simp)))
    refine ⟨⟨_, hmem⟩, ?_⟩
    exact imJ_conj_imI.trans (eq_neg_of_add_eq_zero_left hne).symm
  · exact exists_conj_eq_of_add_ne_zero imI_mul_imI ha hne

/-- A square root of `-1` that anticommutes with `i` is `x j + y k` with `x² + y² = 1`. -/
theorem exists_eq_of_imI_anticomm {b : ℍ[ℝ]} (h1 : b * b = -1)
    (h2 : ⟨0, 1, 0, 0⟩ * b = -(b * ⟨0, 1, 0, 0⟩)) :
    ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ b = ⟨0, 0, x, y⟩ := by
  obtain ⟨r, s, x, y⟩ := b
  change (⟨r, s, x, y⟩ : ℍ[ℝ]) * ⟨r, s, x, y⟩ = -1 at h1
  change (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨r, s, x, y⟩ = -(⟨r, s, x, y⟩ * ⟨0, 1, 0, 0⟩) at h2
  have e1 := congrArg QuaternionAlgebra.re h1
  have e2 := congrArg QuaternionAlgebra.re h2
  have e3 := congrArg QuaternionAlgebra.imI h2
  simp at e1 e2 e3
  have hs : s = 0 := self_eq_neg.1 e2.symm
  have hr : r = 0 := self_eq_neg.1 e3
  subst hs hr
  exact ⟨x, y, by nlinarith, rfl⟩

/-- The conjugates of `i` and `j` by the unit quaternion `cos φ + sin φ i`: the first is `i` and
the second is `cos 2φ j + sin 2φ k`. -/
theorem cos_sin_conj (φ : ℝ) :
    normSq (⟨Real.cos φ, Real.sin φ, 0, 0⟩ : ℍ[ℝ]) = 1 ∧
      (⟨Real.cos φ, Real.sin φ, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ *
        star (⟨Real.cos φ, Real.sin φ, 0, 0⟩ : ℍ[ℝ]) = ⟨0, 1, 0, 0⟩ ∧
      (⟨Real.cos φ, Real.sin φ, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ *
        star (⟨Real.cos φ, Real.sin φ, 0, 0⟩ : ℍ[ℝ]) =
          ⟨0, 0, Real.cos (2 * φ), Real.sin (2 * φ)⟩ := by
  have hcs := Real.cos_sq_add_sin_sq φ
  refine ⟨(Quaternion.normSq_def' _).trans (by simp), ?_, ?_⟩
  · ext
    · simp
      ring
    · simp
      linear_combination hcs
    · simp
    · simp
  · ext
    · simp
    · simp
    · simp
      rw [Real.cos_two_mul]
      linear_combination (-1 : ℝ) * hcs
    · simp
      rw [Real.sin_two_mul]
      ring

/-- The inverse conjugates of two anticommuting quaternions by a unit quaternion anticommute. -/
theorem star_conj_mul_star_conj_anticomm (p : sphere (0 : ℍ[ℝ]) 1) {c d : ℍ[ℝ]}
    (h : c * d = -(d * c)) :
    star (p : ℍ[ℝ]) * c * (p : ℍ[ℝ]) * (star (p : ℍ[ℝ]) * d * (p : ℍ[ℝ])) =
      -(star (p : ℍ[ℝ]) * d * (p : ℍ[ℝ]) * (star (p : ℍ[ℝ]) * c * (p : ℍ[ℝ]))) := by
  rw [star_conj_mul_star_conj, star_conj_mul_star_conj, h, mul_neg, neg_mul]

/-- A square root of `-1` that anticommutes with `i` is the conjugate of `j` by a unit quaternion
that commutes with `i`. -/
theorem exists_conj_eq_of_imI_anticomm {b : ℍ[ℝ]} (h1 : b * b = -1)
    (h2 : ⟨0, 1, 0, 0⟩ * b = -(b * ⟨0, 1, 0, 0⟩)) :
    ∃ p : sphere (0 : ℍ[ℝ]) 1, (p : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ * star (p : ℍ[ℝ]) = ⟨0, 1, 0, 0⟩ ∧
      (p : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ * star (p : ℍ[ℝ]) = b := by
  obtain ⟨x, y, hxy, rfl⟩ := exists_eq_of_imI_anticomm h1 h2
  obtain ⟨θ, rfl, rfl⟩ := Knot.exists_cos_eq_sin_eq hxy
  obtain ⟨hn, hI, hJ⟩ := cos_sin_conj (θ / 2)
  rw [mul_div_cancel₀ θ two_ne_zero] at hJ
  exact ⟨⟨_, mem_sphere_zero_iff_norm.2 (norm_eq_one_of_normSq_eq_one hn)⟩, hI, hJ⟩

/-- Every pair of anticommuting square roots of `-1` is `(p i p̄, p j p̄)` for some unit
quaternion `p`. -/
theorem exists_adPair_eq {r : ℍ[ℝ] × ℍ[ℝ]} (hr : r ∈ ImPairs) :
    ∃ p : sphere (0 : ℍ[ℝ]) 1, adPair p = r := by
  obtain ⟨ha, hb, hab⟩ := hr
  obtain ⟨p₁, hp₁⟩ := exists_conj_imI_eq ha
  have hI : star (p₁ : ℍ[ℝ]) * r.1 * (p₁ : ℍ[ℝ]) = ⟨0, 1, 0, 0⟩ := by
    rw [← hp₁]
    exact star_conj_conj p₁ _
  have h1 : star (p₁ : ℍ[ℝ]) * r.2 * (p₁ : ℍ[ℝ]) * (star (p₁ : ℍ[ℝ]) * r.2 * (p₁ : ℍ[ℝ])) = -1 := by
    rw [star_conj_mul_star_conj, hb, mul_neg, mul_one, neg_mul, star_mul_sphere]
  have h2 := star_conj_mul_star_conj_anticomm p₁ hab
  rw [hI] at h2
  obtain ⟨p₂, hp₂I, hp₂J⟩ := exists_conj_eq_of_imI_anticomm h1 h2
  refine ⟨p₁ * p₂, Prod.ext ?_ ?_⟩
  · exact (mul_conj _ _ _).trans
      ((congrArg (fun z => (p₁ : ℍ[ℝ]) * z * star (p₁ : ℍ[ℝ])) hp₂I).trans hp₁)
  · exact (mul_conj _ _ _).trans
      ((congrArg (fun z => (p₁ : ℍ[ℝ]) * z * star (p₁ : ℍ[ℝ])) hp₂J).trans (conj_star_conj p₁ _))

end Quaternion
