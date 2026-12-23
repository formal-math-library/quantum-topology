/-
Conjugation by unit quaternions and pairs of anticommuting square roots of minus one.
-/
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Manifold3.ProjectiveSpace

/-!
# Conjugation by unit quaternions

A unit quaternion `p` carries the pair `(i, j)` to the pair `(p i p̄, p j p̄)` of anticommuting
square roots of `-1`.  Every such pair arises, from exactly two unit quaternions `p` and `-p`,
so the space of these pairs, a copy of the rotation group of three-space, is real projective
three-space.

## Main definitions and results

* `Quaternion.ImPairs`: the pairs of anticommuting square roots of `-1`.
* `Quaternion.adPair`: the pair `(p i p̄, p j p̄)`.
* `Quaternion.exists_adPair_eq`: every pair in `ImPairs` is of this form.
* `Quaternion.adPair_eq_iff`: fibres.
* `Quaternion.adPairHomeomorph`: the orbit space of the unit quaternions under `{1, -1}` is
  homeomorphic to `ImPairs`.

## Implementation notes

The quaternions `i` and `j` are written as the tuples `⟨0, 1, 0, 0⟩` and `⟨0, 0, 1, 0⟩`.  The
algebraic steps are proved for arbitrary quaternions with the relations they need (square roots
of `-1`, anticommutation), and the coordinates are used only in a few explicit computations.
-/

open Metric
open scoped Quaternion

noncomputable section

namespace Quaternion

/-- The pairs of anticommuting square roots of `-1`. -/
def ImPairs : Set (ℍ[ℝ] × ℍ[ℝ]) :=
  {r | r.1 * r.1 = -1 ∧ r.2 * r.2 = -1 ∧ r.1 * r.2 = -(r.2 * r.1)}

/-- The pair `(p i p̄, p j p̄)` of the conjugates of `i` and `j` by a unit quaternion `p`. -/
def adPair (p : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ] × ℍ[ℝ] :=
  (p * ⟨0, 1, 0, 0⟩ * star (p : ℍ[ℝ]), p * ⟨0, 0, 1, 0⟩ * star (p : ℍ[ℝ]))

/-- The conjugate of a unit quaternion is its right inverse. -/
theorem mul_star_sphere (p : sphere (0 : ℍ[ℝ]) 1) : (p : ℍ[ℝ]) * star (p : ℍ[ℝ]) = 1 := by
  rw [self_mul_star, normSq_eq_norm_mul_self]
  simp

/-- The conjugate of a unit quaternion is its left inverse. -/
theorem star_mul_sphere (p : sphere (0 : ℍ[ℝ]) 1) : star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 := by
  rw [star_mul_self, normSq_eq_norm_mul_self]
  simp

/-- Conjugation by a unit quaternion is multiplicative. -/
theorem conj_mul_conj (p : sphere (0 : ℍ[ℝ]) 1) (a b : ℍ[ℝ]) :
    (p : ℍ[ℝ]) * a * star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * b * star (p : ℍ[ℝ])) =
      (p : ℍ[ℝ]) * (a * b) * star (p : ℍ[ℝ]) := by
  simp only [mul_assoc]
  rw [← mul_assoc (star (p : ℍ[ℝ])) (p : ℍ[ℝ]), star_mul_sphere, one_mul]

/-- The conjugate of a square root of `-1` by a unit quaternion is a square root of `-1`. -/
theorem conj_mul_conj_self (p : sphere (0 : ℍ[ℝ]) 1) {c : ℍ[ℝ]} (hc : c * c = -1) :
    (p : ℍ[ℝ]) * c * star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * c * star (p : ℍ[ℝ])) = -1 := by
  rw [conj_mul_conj, hc, mul_neg, mul_one, neg_mul, mul_star_sphere]

/-- The conjugates of two anticommuting quaternions by a unit quaternion anticommute. -/
theorem conj_mul_conj_anticomm (p : sphere (0 : ℍ[ℝ]) 1) {c d : ℍ[ℝ]} (h : c * d = -(d * c)) :
    (p : ℍ[ℝ]) * c * star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * d * star (p : ℍ[ℝ])) =
      -((p : ℍ[ℝ]) * d * star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * c * star (p : ℍ[ℝ]))) := by
  rw [conj_mul_conj, conj_mul_conj, h, mul_neg, neg_mul]

/-- Conjugation by a product is the composite of the conjugations. -/
theorem mul_conj (p q c : ℍ[ℝ]) :
    p * q * c * star (p * q) = p * (q * c * star q) * star p := by
  rw [star_mul]
  simp only [mul_assoc]

/-- Conjugation by a quaternion and by its opposite agree. -/
theorem neg_conj (p c : ℍ[ℝ]) : -p * c * star (-p) = p * c * star p := by
  rw [star_neg, neg_mul, neg_mul, mul_neg, neg_neg]

/-- The quaternion `i` is a square root of `-1`. -/
theorem imI_mul_imI : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ = -1 := by
  ext <;> simp

/-- The quaternion `j` is a square root of `-1`. -/
theorem imJ_mul_imJ : (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ = -1 := by
  ext <;> simp

/-- The quaternions `i` and `j` anticommute. -/
theorem imI_mul_imJ : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ = -(⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩) := by
  ext <;> simp

/-- The conjugates of `i` and `j` by a unit quaternion are anticommuting square roots of `-1`. -/
theorem adPair_mem (p : sphere (0 : ℍ[ℝ]) 1) : adPair p ∈ ImPairs :=
  ⟨conj_mul_conj_self p imI_mul_imI, conj_mul_conj_self p imJ_mul_imJ,
    conj_mul_conj_anticomm p imI_mul_imJ⟩

/-- The pair of conjugates of `i` and `j` depends continuously on the unit quaternion. -/
theorem continuous_adPair : Continuous adPair := by
  unfold adPair
  fun_prop

/-- A quaternion that commutes with `i` and with `j` is real. -/
theorem exists_eq_coe_of_commute {u : ℍ[ℝ]} (hi : u * ⟨0, 1, 0, 0⟩ = ⟨0, 1, 0, 0⟩ * u)
    (hj : u * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 1, 0⟩ * u) : ∃ t : ℝ, u = (t : ℍ[ℝ]) := by
  obtain ⟨a, b, c, d⟩ := u
  change (⟨a, b, c, d⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ = ⟨0, 1, 0, 0⟩ * ⟨a, b, c, d⟩ at hi
  change (⟨a, b, c, d⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 1, 0⟩ * ⟨a, b, c, d⟩ at hj
  have h1 := congrArg QuaternionAlgebra.imJ hi
  have h2 := congrArg QuaternionAlgebra.imK hi
  have h3 := congrArg QuaternionAlgebra.imK hj
  simp at h1 h2 h3
  refine ⟨a, ?_⟩
  ext
  · simp
  · simp
    linarith
  · simp
    linarith
  · simp
    linarith

/-- Two unit quaternions give the same pair exactly when they are equal or opposite. -/
theorem adPair_eq_iff {p q : sphere (0 : ℍ[ℝ]) 1} : adPair p = adPair q ↔ q = p ∨ q = -p := by
  constructor
  · intro h
    -- the quaternion `p̄ q` commutes with `i` and `j`
    have key : ∀ c : ℍ[ℝ], (p : ℍ[ℝ]) * c * star (p : ℍ[ℝ]) = (q : ℍ[ℝ]) * c * star (q : ℍ[ℝ]) →
        star (p : ℍ[ℝ]) * (q : ℍ[ℝ]) * c = c * (star (p : ℍ[ℝ]) * (q : ℍ[ℝ])) := by
      intro c hc
      calc star (p : ℍ[ℝ]) * (q : ℍ[ℝ]) * c
          = star (p : ℍ[ℝ]) * ((q : ℍ[ℝ]) * c * star (q : ℍ[ℝ])) * (q : ℍ[ℝ]) := by
            simp only [mul_assoc]
            rw [star_mul_sphere, mul_one]
        _ = star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * c * star (p : ℍ[ℝ])) * (q : ℍ[ℝ]) := by rw [hc]
        _ = c * (star (p : ℍ[ℝ]) * (q : ℍ[ℝ])) := by
            simp only [← mul_assoc]
            rw [star_mul_sphere, one_mul]
    obtain ⟨t, ht⟩ := exists_eq_coe_of_commute (key _ (congrArg Prod.fst h))
      (key _ (congrArg Prod.snd h))
    have hq : (q : ℍ[ℝ]) = (p : ℍ[ℝ]) * (t : ℍ[ℝ]) := by
      rw [← ht, ← mul_assoc, mul_star_sphere, one_mul]
    have hnorm : |t| = 1 := by
      have h1 : ‖(q : ℍ[ℝ])‖ = 1 := by simp
      rw [hq, norm_mul, Quaternion.norm_coe, Real.norm_eq_abs] at h1
      simpa using h1
    rcases (abs_eq (zero_le_one' ℝ)).1 hnorm with h1 | h1
    · left
      apply Subtype.ext
      rw [hq, h1]
      simp
    · right
      apply Subtype.ext
      rw [hq, h1]
      simp
  · rintro (rfl | rfl)
    · rfl
    · exact Prod.ext (neg_conj _ _).symm (neg_conj _ _).symm

/-- Conjugation by the inverse of a unit quaternion undoes the conjugation by it. -/
theorem star_conj_conj (p : sphere (0 : ℍ[ℝ]) 1) (c : ℍ[ℝ]) :
    star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * c * star (p : ℍ[ℝ])) * (p : ℍ[ℝ]) = c := by
  simp only [mul_assoc]
  rw [star_mul_sphere, mul_one, ← mul_assoc, star_mul_sphere, one_mul]

/-- Conjugation by a unit quaternion undoes the conjugation by its inverse. -/
theorem conj_star_conj (p : sphere (0 : ℍ[ℝ]) 1) (c : ℍ[ℝ]) :
    (p : ℍ[ℝ]) * (star (p : ℍ[ℝ]) * c * (p : ℍ[ℝ])) * star (p : ℍ[ℝ]) = c := by
  simp only [mul_assoc]
  rw [mul_star_sphere, mul_one, ← mul_assoc, mul_star_sphere, one_mul]

/-- Conjugation by the inverse of a unit quaternion is multiplicative. -/
theorem star_conj_mul_star_conj (p : sphere (0 : ℍ[ℝ]) 1) (a b : ℍ[ℝ]) :
    star (p : ℍ[ℝ]) * a * (p : ℍ[ℝ]) * (star (p : ℍ[ℝ]) * b * (p : ℍ[ℝ])) =
      star (p : ℍ[ℝ]) * (a * b) * (p : ℍ[ℝ]) := by
  simp only [mul_assoc]
  rw [← mul_assoc (p : ℍ[ℝ]) (star (p : ℍ[ℝ])), mul_star_sphere, one_mul]

/-- A quaternion with square norm one has norm one. -/
theorem norm_eq_one_of_normSq_eq_one {q : ℍ[ℝ]} (h : normSq q = 1) : ‖q‖ = 1 := by
  rw [normSq_eq_norm_mul_self] at h
  exact (mul_self_eq_one_iff.1 h).resolve_right fun h' => by linarith [norm_nonneg q]

/-- Two square roots of `-1` that are not opposite are conjugate by a unit quaternion. -/
theorem exists_conj_eq_of_add_ne_zero {c a : ℍ[ℝ]} (hc : c * c = -1) (ha : a * a = -1)
    (h : a + c ≠ 0) : ∃ p : sphere (0 : ℍ[ℝ]) 1, (p : ℍ[ℝ]) * c * star (p : ℍ[ℝ]) = a := by
  -- the quaternion `u = 1 - a c` satisfies `a u = u c`
  have hu : 1 - a * c ≠ 0 := by
    intro hu
    apply h
    have h1 : a * (1 - a * c) = a + c := by
      rw [mul_sub, mul_one, ← mul_assoc, ha, neg_one_mul, sub_neg_eq_add]
    rw [← h1, hu, mul_zero]
  have hn : ‖1 - a * c‖ ≠ 0 := norm_ne_zero_iff.2 hu
  let p : sphere (0 : ℍ[ℝ]) 1 := ⟨‖1 - a * c‖⁻¹ • (1 - a * c), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
  have hp : (p : ℍ[ℝ]) * c = a * (p : ℍ[ℝ]) := by
    change ‖1 - a * c‖⁻¹ • (1 - a * c) * c = a * ‖1 - a * c‖⁻¹ • (1 - a * c)
    rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hc,
      ← mul_assoc, ha, mul_neg_one, neg_one_mul, sub_neg_eq_add, sub_neg_eq_add, add_comm]
  exact ⟨p, by rw [hp, mul_assoc, mul_star_sphere, mul_one]⟩

/-- Conjugation by `j` sends `i` to `-i`. -/
theorem imJ_conj_imI :
    (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ * star (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) = -⟨0, 1, 0, 0⟩ := by
  ext <;> simp

/-- Every square root of `-1` is the conjugate of `i` by a unit quaternion. -/
theorem exists_conj_imI_eq {a : ℍ[ℝ]} (ha : a * a = -1) :
    ∃ p : sphere (0 : ℍ[ℝ]) 1, (p : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ * star (p : ℍ[ℝ]) = a := by
  by_cases h : a + ⟨0, 1, 0, 0⟩ = 0
  · have h1 : normSq (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) = 1 := (normSq_def' _).trans (by simp)
    exact ⟨⟨_, mem_sphere_zero_iff_norm.2 (norm_eq_one_of_normSq_eq_one h1)⟩,
      imJ_conj_imI.trans (eq_neg_of_add_eq_zero_left h).symm⟩
  · exact exists_conj_eq_of_add_ne_zero imI_mul_imI ha h

/-- A square root of `-1` that anticommutes with `i` is `x j + y k` with `x² + y² = 1`. -/
theorem exists_eq_of_imI_anticomm {b : ℍ[ℝ]} (hb : b * b = -1)
    (h : ⟨0, 1, 0, 0⟩ * b = -(b * ⟨0, 1, 0, 0⟩)) :
    ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ b = ⟨0, 0, x, y⟩ := by
  obtain ⟨t, s, x, y⟩ := b
  change (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨t, s, x, y⟩ = -(⟨t, s, x, y⟩ * ⟨0, 1, 0, 0⟩) at h
  change (⟨t, s, x, y⟩ : ℍ[ℝ]) * ⟨t, s, x, y⟩ = -1 at hb
  have h1 := congrArg QuaternionAlgebra.re h
  have h2 := congrArg QuaternionAlgebra.imI h
  have h3 := congrArg QuaternionAlgebra.re hb
  simp at h1 h2 h3
  have hs : s = 0 := by linarith
  have ht : t = 0 := by linarith
  subst hs ht
  exact ⟨x, y, by linarith, rfl⟩

/-- Conjugation by `cos φ + i sin φ` fixes `i` and turns `j` by the angle `2 φ`. -/
theorem cos_sin_conj (φ : ℝ) :
    normSq (⟨Real.cos φ, Real.sin φ, 0, 0⟩ : ℍ[ℝ]) = 1 ∧
      (⟨Real.cos φ, Real.sin φ, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ *
          star (⟨Real.cos φ, Real.sin φ, 0, 0⟩ : ℍ[ℝ]) = ⟨0, 1, 0, 0⟩ ∧
        (⟨Real.cos φ, Real.sin φ, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ *
          star (⟨Real.cos φ, Real.sin φ, 0, 0⟩ : ℍ[ℝ]) =
            ⟨0, 0, Real.cos (2 * φ), Real.sin (2 * φ)⟩ := by
  have h := Real.sin_sq_add_cos_sq φ
  refine ⟨?_, ?_, ?_⟩
  · exact (normSq_def' _).trans (by simp)
  · ext
    · simp
      ring
    · simp
      linarith
    · simp
    · simp
  · ext
    · simp
    · simp
    · simp [Real.cos_two_mul]
      linarith
    · simp [Real.sin_two_mul]
      ring

/-- The anticommutation of two quaternions is kept by the conjugation by the inverse of a unit
quaternion. -/
theorem star_conj_mul_star_conj_anticomm (p : sphere (0 : ℍ[ℝ]) 1) {c d : ℍ[ℝ]}
    (h : c * d = -(d * c)) :
    star (p : ℍ[ℝ]) * c * (p : ℍ[ℝ]) * (star (p : ℍ[ℝ]) * d * (p : ℍ[ℝ])) =
      -(star (p : ℍ[ℝ]) * d * (p : ℍ[ℝ]) * (star (p : ℍ[ℝ]) * c * (p : ℍ[ℝ]))) := by
  rw [star_conj_mul_star_conj, star_conj_mul_star_conj, h, mul_neg, neg_mul]

/-- A square root of `-1` that anticommutes with `i` is the conjugate of `j` by a unit quaternion
that commutes with `i`. -/
theorem exists_conj_eq_of_imI_anticomm {b : ℍ[ℝ]} (hb : b * b = -1)
    (h : ⟨0, 1, 0, 0⟩ * b = -(b * ⟨0, 1, 0, 0⟩)) :
    ∃ p : sphere (0 : ℍ[ℝ]) 1, (p : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ * star (p : ℍ[ℝ]) = ⟨0, 1, 0, 0⟩ ∧
      (p : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ * star (p : ℍ[ℝ]) = b := by
  obtain ⟨x, y, hxy, rfl⟩ := exists_eq_of_imI_anticomm hb h
  obtain ⟨θ, rfl, rfl⟩ : ∃ θ : ℝ, x = Real.cos θ ∧ y = Real.sin θ := by
    have hz : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, ← pow_two, ← pow_two, hxy, Real.sqrt_one]
    refine ⟨Complex.arg ⟨x, y⟩, ?_, ?_⟩
    · rw [Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)), hz, div_one]
    · rw [Complex.sin_arg, hz, div_one]
  obtain ⟨h1, h2, h3⟩ := cos_sin_conj (θ / 2)
  rw [mul_div_cancel₀ θ two_ne_zero] at h3
  exact ⟨⟨_, mem_sphere_zero_iff_norm.2 (norm_eq_one_of_normSq_eq_one h1)⟩, h2, h3⟩

/-- Every pair of anticommuting square roots of `-1` is the pair of conjugates of `i` and `j` by a
unit quaternion. -/
theorem exists_adPair_eq {r : ℍ[ℝ] × ℍ[ℝ]} (hr : r ∈ ImPairs) :
    ∃ p : sphere (0 : ℍ[ℝ]) 1, adPair p = r := by
  obtain ⟨ha, hb, hab⟩ := hr
  obtain ⟨p, hp⟩ := exists_conj_imI_eq ha
  -- turned back by `p`, the second quaternion anticommutes with `i`
  have hi : star (p : ℍ[ℝ]) * r.1 * (p : ℍ[ℝ]) = ⟨0, 1, 0, 0⟩ := by
    rw [← hp]
    exact star_conj_conj p _
  have h := star_conj_mul_star_conj_anticomm p hab
  rw [hi] at h
  obtain ⟨q, hq, hq'⟩ := exists_conj_eq_of_imI_anticomm
    (by rw [star_conj_mul_star_conj, hb, mul_neg_one, neg_mul, star_mul_sphere]) h
  refine ⟨p * q, Prod.ext ((mul_conj p q _).trans ?_) ((mul_conj p q _).trans ?_)⟩
  · exact (congrArg (fun c => (p : ℍ[ℝ]) * c * star (p : ℍ[ℝ])) hq).trans hp
  · exact (congrArg (fun c => (p : ℍ[ℝ]) * c * star (p : ℍ[ℝ])) hq').trans (conj_star_conj p _)

/-- The map `±p ↦ (p i p̄, p j p̄)` from real projective three-space to the space of pairs of
anticommuting square roots of `-1`. -/
def adPairQuotient : Manifold3.SphereQuotient signSubgroup → ImPairs :=
  Quotient.lift (fun p : sphere (0 : ℍ[ℝ]) 1 => (⟨adPair p, adPair_mem p⟩ : ImPairs))
    fun _ _ h => Subtype.ext (adPair_eq_iff.2
      (Manifold3.SphereQuotient.mk_signSubgroup_eq_mk_iff.1 (Quotient.sound h)))

/-- The map `±p ↦ (p i p̄, p j p̄)` is continuous. -/
theorem continuous_adPairQuotient : Continuous adPairQuotient :=
  (Manifold3.SphereQuotient.isQuotientMap_mk signSubgroup).continuous_iff.2
    (continuous_adPair.subtype_mk _)

/-- The map `±p ↦ (p i p̄, p j p̄)` is a bijection. -/
theorem bijective_adPairQuotient : Function.Bijective adPairQuotient := by
  constructor
  · intro P Q h
    obtain ⟨p, rfl⟩ := Manifold3.SphereQuotient.mk_surjective signSubgroup P
    obtain ⟨q, rfl⟩ := Manifold3.SphereQuotient.mk_surjective signSubgroup Q
    exact Manifold3.SphereQuotient.mk_signSubgroup_eq_mk_iff.2
      (adPair_eq_iff.1 (congrArg Subtype.val h))
  · intro r
    obtain ⟨p, hp⟩ := exists_adPair_eq r.2
    exact ⟨Manifold3.SphereQuotient.mk signSubgroup p, Subtype.ext hp⟩

/-- Real projective three-space, the unit quaternions modulo `{1, -1}`, is homeomorphic to the
space of pairs of anticommuting square roots of `-1`, by `±p ↦ (p i p̄, p j p̄)`. -/
def adPairHomeomorph : Manifold3.SphereQuotient signSubgroup ≃ₜ ImPairs :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective adPairQuotient bijective_adPairQuotient) continuous_adPairQuotient

/-- The homeomorphism sends the class of a unit quaternion `p` to the pair `(p i p̄, p j p̄)`. -/
theorem coe_adPairHomeomorph_mk (p : sphere (0 : ℍ[ℝ]) 1) :
    (adPairHomeomorph (Manifold3.SphereQuotient.mk signSubgroup p) : ℍ[ℝ] × ℍ[ℝ]) = adPair p :=
  rfl

end Quaternion
