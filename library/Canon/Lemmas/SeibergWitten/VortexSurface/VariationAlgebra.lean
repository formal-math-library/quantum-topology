/-
The algebra of the linearised equations on the variation of a vortex.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexDerivative

/-!
# The algebra of the variation of a vortex

The linearised Seiberg-Witten equations on the variation of a vortex with the spinor
`φ = 2 r E S + R E' b`, at one point. Here `G` and `T` are the normal vectors of the section `S` and
of `S n`, up to terms of order zero, and `D` is the Dirac operator of `S`. The normal field is
`p S + q S n`.

## Main results

* `SeibergWitten.VortexSurface.variation_spinor`: the Dirac equation.
* `SeibergWitten.VortexSurface.variation_form`: the equation for the curvature.
* `SeibergWitten.VortexSurface.variation_function`: the gauge condition.
-/

open SeibergWitten.LargeField
open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The spinor of the variation of a vortex: the algebra. -/
theorem variation_spinor {v n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {S b G D T A C d : ℍ[ℝ]}
    (hS : imQ v * S = S * imQ n) (hb : imQ v * b = -(b * imQ n)) {p q N L E E' R F f κ r a c : ℝ}
    (hN : ‖S‖ ^ 2 = N) (hT : T = G * imQ v - D * imQ n * star S)
    (ha : a = L * F - κ * r * R * E)
    (hc : N * c = -(κ * R ^ 2 * E') - 2 * f - N * L * f - 2 * N * L * F) :
    a • (G * (p • S + q • (S * imQ n))) + (F * L) • (T * (p • S + q • (S * imQ n)) * imQ n) -
        (1 / 2 * (p * N) * (c + 2 * a)) • (G * b) - (1 / 2 * (f + 2 * F)) • (A * b) -
        (1 / 2 * (f + 2 * F) * (p * N)) • (d + L • (T * b * imQ n)) +
        (1 / 2 * (q * N) * c) • (G * b * imQ n) + (1 / 2 * f) • (C * b * imQ n) +
        (1 / 2 * f * (q * N)) • (d * imQ n - L • (T * b)) -
        R • ((p • T - q • G) * ((κ * r * E) • S + (κ / 2 * R * E') • b) * imQ n) =
      -(F • ((p • G + q • T) * b)) +
        p • ((F * N * L - κ * r * R * E * N) • (D - G * b) - (1 / 2 * (f + 2 * F) * N) • d +
          (1 / 2 * (f + N * L * (f + 2 * F) + κ * R ^ 2 * E')) • (D * imQ n * star S * b * imQ n)) +
        q • ((F * N * L) • ((D - G * b) * imQ n) + (1 / 2 * f * N) • (d * imQ n) +
          (1 / 2 * f * (1 + N * L)) • (D * imQ n * star S * b)) -
        (1 / 2 * (f + 2 * F)) • ((A - (p • G + q • T)) * b) +
        (1 / 2 * f) • ((C + (p • T - q • G)) * b * imQ n) := by
  have hnn := imQ_mul_self_of_dotProduct_self hn
  have hss : star S * S = ((N : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq, hN]
  have e1 : T * S = G * S * imQ n - N • (D * imQ n) := by
    rw [hT, sub_mul, mul_assoc G, hS, mul_assoc (D * imQ n), hss, Quaternion.mul_coe_eq_smul,
      mul_assoc]
  have e2 : T * b = -(G * b * imQ n) - D * imQ n * star S * b := by
    rw [hT, sub_mul, mul_assoc G, hb, mul_neg, mul_assoc G]
  have e3 (x : ℍ[ℝ]) : x * imQ n * imQ n = -x := by rw [mul_assoc, hnn, mul_neg_one]
  simp only [mul_add, add_mul, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, ← mul_assoc, e1, e2,
    e3, neg_mul, smul_add, smul_sub, smul_smul, smul_neg]
  subst ha
  match_scalars
  all_goals first
    | ring1
    | linear_combination (-(p / 2)) * hc
    | linear_combination (q / 2) * hc

/-- Quaternions and their components along a unit. -/
private theorem im_mul_add_im {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (G W A C : ℍ[ℝ]) :
    -(star A * (G * imQ v - W)).im -
        (1 / 2 : ℝ) • (star G * A * imQ v + star (G * imQ v - W) * A).im =
      -((star G * A).re • imQ v) + (1 / 2 : ℝ) • (star A * W).im ∧
    (star C * G).im - (1 / 2 : ℝ) •
        (-(star G * C) + star (G * imQ v - W) * C * imQ v).im =
      -(⟪imQ v, star G * C⟫ • imQ v) + (1 / 2 : ℝ) • (star W * C * imQ v).im := by
  have h1 (z : ℍ[ℝ]) : (star z * imQ v).im + (1 / 2 : ℝ) • (z * imQ v - imQ v * z).im =
      z.re • imQ v := by
    ext <;> simp [imQ_re] <;> ring
  have h2 (y : ℍ[ℝ]) : (star y).im + (1 / 2 : ℝ) • (y + imQ v * y * imQ v).im =
      -(⟪imQ v, y⟫ • imQ v) := by
    rw [dotProduct, Fin.sum_univ_three] at hv
    ext
    · simp [imQ_re]
    · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, Quaternion.inner_def]
      linear_combination (y.imI / 2) * hv
    · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, Quaternion.inner_def]
      linear_combination (y.imJ / 2) * hv
    · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, Quaternion.inner_def]
      linear_combination (y.imK / 2) * hv
  have h3 := h1 (star G * A)
  have h4 := h2 (star G * C)
  have h5 : (star W * A).im = -(star A * W).im := by
    rw [← Quaternion.im_star, star_mul, star_star]
  constructor
  · rw [← h3]
    simp only [star_sub, star_mul, star_imQ, star_star, sub_mul, mul_sub, neg_mul,
      Quaternion.im_add, Quaternion.im_sub, Quaternion.im_neg, h5, mul_assoc]
    module
  · rw [← h4]
    simp only [star_sub, star_mul, star_imQ, star_star, sub_mul, neg_mul, Quaternion.im_add,
      Quaternion.im_sub, Quaternion.im_neg, mul_assoc]
    module

/-- The one-form of the variation of a vortex: the algebra of the terms with the spinor `b`. -/
private theorem variation_form_spinor {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    {S b G D T W : ℍ[ℝ]} (hS : imQ v * S = S * imQ n) (hb : imQ v * b = -(b * imQ n))
    {N L E E' R F f r : ℝ} (hN : ‖S‖ ^ 2 = N) (hW : W = D * imQ n * star S)
    (hT : T = G * imQ v - W) (hE : E * E' = 1) (hF : F = E * (1 + N * L)) (hf : f * r * E = L * R) :
    (2 * r * E * F * N) • (star G * T).im - N • ((F • S - (1 / 2 * (f + 2 * F) * N) • b) * imQ n *
          ((2 * r * E) • star S + (R * E') • star b)).im +
        (1 / 2 * R) • ((star G * G) * (b * imQ n * star S) + star T * G * (b * star S)).im =
      ((2 * r * E * F * N) * (‖G‖ ^ 2 - N) -
          1 / 2 * (f + 2 * F) * N ^ 2 * R * E' * ‖b‖ ^ 2) • imQ v +
        ((R - 2 * r * E * F * N) * (‖G‖ ^ 2 - N)) • (b * imQ n * star S) -
        (2 * r * E * F * N) • (star G * ((D - G * b) * imQ n * star S)).im -
        (1 / 2 * R) • (star W * G * (b * star S)).im ∧
    -(N • ((F • (S * imQ n) + (1 / 2 * f * N) • (b * imQ n)) * imQ n *
          ((2 * r * E) • star S + (R * E') • star b)).im) +
        (1 / 2 * R) • (star G * T * (b * imQ n * star S) + star T * T * (b * star S)).im =
      (R * (‖G‖ ^ 2 - N) + 1 / 2 * R * (‖T‖ ^ 2 - ‖G‖ ^ 2)) • (b * star S) -
        (1 / 2 * R) • (star G * W * (b * imQ n * star S)).im := by
  have hnn := imQ_mul_self_of_dotProduct_self hn
  have hss : S * star S = ((N : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq, hN]
  have hbb : b * star b = ((‖b‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq]
  have hGG (x : ℍ[ℝ]) : star x * x = ((‖x‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq]
  have hSv := star_mul_imQ hS
  have e1 : S * imQ n * star S = N • imQ v := by
    rw [← hS, mul_assoc, hss, Quaternion.mul_coe_eq_smul]
  have r1 : (b * star S).re = 0 := re_mul_star_eq_zero hv hS hb
  have r2 : (b * imQ n * star S).re = 0 := by
    refine re_mul_star_eq_zero hv hS ?_
    rw [← mul_assoc, hb, neg_mul]
  have r3 : (imQ v).re = 0 := imQ_re v
  have i1 {x : ℍ[ℝ]} (hx : x.re = 0) : x.im = x := by
    rw [← Quaternion.sub_re_self, hx, Quaternion.coe_zero, sub_zero]
  have e2 : S * imQ n * star b = b * imQ n * star S := by
    have h := Quaternion.star_eq_neg.2 r2
    rw [star_mul, star_mul, star_star, star_imQ, ← mul_assoc, mul_neg, neg_mul] at h
    exact neg_injective h
  have e3 : S * star b = -(b * star S) := by
    have h := Quaternion.star_eq_neg.2 r1
    rwa [star_mul, star_star] at h
  have e4 : b * imQ n * star b = -(‖b‖ ^ 2 • imQ v) := by
    rw [← neg_eq_iff_eq_neg.2 hb, neg_mul, mul_assoc, hbb, Quaternion.mul_coe_eq_smul]
  have e5 : imQ v * (b * star S) = -(b * imQ n * star S) := by rw [← mul_assoc, hb, neg_mul]
  have e6 : imQ v * (b * imQ n * star S) = b * star S := by
    rw [← mul_assoc, ← mul_assoc, hb, neg_mul, mul_assoc b, hnn, mul_neg_one, neg_neg]
  have e7 : S * imQ n * imQ n * star S = -((N : ℝ) : ℍ[ℝ]) := by
    rw [mul_assoc S, hnn, mul_neg_one, neg_mul, hss]
  have e8 : S * imQ n * imQ n * star b = b * star S := by
    rw [mul_assoc S, hnn, mul_neg_one, neg_mul, e3, neg_neg]
  have e9 : b * imQ n * imQ n * star S = -(b * star S) := by
    rw [mul_assoc b, hnn, mul_neg_one, neg_mul]
  have e10 : b * imQ n * imQ n * star b = -((‖b‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [mul_assoc b, hnn, mul_neg_one, neg_mul, hbb]
  have hFE : F * E' = 1 + N * L := by rw [hF, mul_right_comm, hE, one_mul]
  have i2 (x : ℝ) : ((x : ℝ) : ℍ[ℝ]).im = 0 := Quaternion.im_coe x
  constructor
  · have h1 : (F • S - (1 / 2 * (f + 2 * F) * N) • b) * imQ n *
        ((2 * r * E) • star S + (R * E') • star b) =
          (2 * r * E * F * N + 1 / 2 * (f + 2 * F) * N * R * E' * ‖b‖ ^ 2) • imQ v +
            (R - 2 * r * E * F * N) • (b * imQ n * star S) := by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, e1, e2, e4]
      match_scalars
      · ring
      · linear_combination R * hFE - N * hf
    have h2 : star G * T = ‖G‖ ^ 2 • imQ v - (star G * ((D - G * b) * imQ n * star S) +
        ‖G‖ ^ 2 • (b * imQ n * star S)) := by
      rw [hT, hW, mul_sub, ← mul_assoc, hGG, Quaternion.coe_mul_eq_smul]
      congr 1
      rw [← Quaternion.coe_mul_eq_smul, ← hGG]
      noncomm_ring
    have h3 : star T * G * (b * star S) =
        ‖G‖ ^ 2 • (b * imQ n * star S) - star W * G * (b * star S) := by
      rw [hT, star_sub, star_mul, star_imQ, sub_mul, sub_mul, neg_mul, neg_mul, mul_assoc (imQ v),
        hGG, neg_mul, mul_assoc (imQ v), Quaternion.coe_mul_eq_smul, mul_smul_comm, e5, smul_neg,
        neg_neg]
    rw [h1, h2, h3, hGG, Quaternion.coe_mul_eq_smul]
    simp only [Quaternion.im_add, Quaternion.im_sub, Quaternion.im_smul, i1 r2, i1 r3]
    module
  · have h1 : (F • (S * imQ n) + (1 / 2 * f * N) • (b * imQ n)) * imQ n *
        ((2 * r * E) • star S + (R * E') • star b) =
          ((-(2 * r * E * F * N) - 1 / 2 * f * N * R * E' * ‖b‖ ^ 2 : ℝ) : ℍ[ℝ]) +
            R • (b * star S) := by
      have c1 (x : ℝ) : ((x : ℝ) : ℍ[ℝ]) = x • (1 : ℍ[ℝ]) := Algebra.algebraMap_eq_smul_one x
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, e7, e8, e9, e10, c1]
      match_scalars
      · ring
      · linear_combination R * hFE - N * hf
    have h2 : star G * T * (b * imQ n * star S) =
        ‖G‖ ^ 2 • (b * star S) - star G * W * (b * imQ n * star S) := by
      rw [hT, mul_sub, sub_mul, ← mul_assoc (star G), hGG, mul_assoc _ (imQ v), e6,
        Quaternion.coe_mul_eq_smul]
    rw [h1, h2, hGG, Quaternion.coe_mul_eq_smul]
    simp only [Quaternion.im_add, Quaternion.im_sub, Quaternion.im_smul, i1 r1, i2, zero_add]
    module

/-- The one-form of the variation of a vortex: the algebra. -/
theorem variation_form {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    {S b G D T W A C A' C' w : ℍ[ℝ]} (hS : imQ v * S = S * imQ n) (hb : imQ v * b = -(b * imQ n))
    {N L E E' R F f r p q : ℝ} (hN : ‖S‖ ^ 2 = N) (hN0 : N ≠ 0) (hW : W = D * imQ n * star S)
    (hT : T = G * imQ v - W) (hE : E * E' = 1) (hF : F = E * (1 + N * L)) (hf : f * r * E = L * R)
    (hA : A' = A - (p • G + q • T)) (hC : C' = C + (p • T - q • G))
    (hw : w = N⁻¹ • (A' * S + C' * (S * imQ n)) - (p • G + q • T) * b) :
    R • ((star C * G).im - (star A * T).im) + (2 * r * E * F * N * p) • (star G * T).im -
        N • ((F • (p • S + q • (S * imQ n)) - (1 / 2 * (f + 2 * F) * (p * N)) • b +
          (1 / 2 * f * (q * N)) • (b * imQ n)) * imQ n *
            ((2 * r * E) • star S + (R * E') • star b)).im -
        (1 / 2 * R) • (star G * w * imQ n * star S + star T * w * star S).im =
      (-(R * (star G * A').re) - R * ⟪imQ v, star G * C'⟫ +
          p * ((2 * r * E * F * N) * (‖G‖ ^ 2 - N) -
            1 / 2 * (f + 2 * F) * N ^ 2 * R * E' * ‖b‖ ^ 2)) • imQ v +
        ((1 / 2 * R) • ((star A' * W).im + (star W * C' * imQ v).im) +
          p • (((R - 2 * r * E * F * N) * (‖G‖ ^ 2 - N)) • (b * imQ n * star S) -
            (2 * r * E * F * N) • (star G * ((D - G * b) * imQ n * star S)).im -
            (1 / 2 * R) • (star W * G * (b * star S)).im) +
          q • ((R * (‖G‖ ^ 2 - N) + 1 / 2 * R * (‖T‖ ^ 2 - ‖G‖ ^ 2)) • (b * star S) -
            (1 / 2 * R) • (star G * W * (b * imQ n * star S)).im)) := by
  obtain ⟨h1, h2⟩ := variation_form_spinor hv hn hS hb hN hW hT hE hF hf
  obtain ⟨h3, h4⟩ := im_mul_add_im hv G W A' C'
  rw [← hT] at h3 h4
  have hnn := imQ_mul_self_of_dotProduct_self hn
  have hss : S * star S = ((N : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq, hN]
  have e1 : S * imQ n * star S = N • imQ v := by
    rw [← hS, mul_assoc, hss, Quaternion.mul_coe_eq_smul]
  have e2 : S * (imQ n * imQ n) * star S = -((N : ℝ) : ℍ[ℝ]) := by
    rw [hnn, mul_neg_one, neg_mul, hss]
  have h5 : star G * w * imQ n * star S = star G * A' * imQ v - star G * C' -
      p • (star G * G * (b * imQ n * star S)) - q • (star G * T * (b * imQ n * star S)) := by
    have a1 : star G * (A' * S) * imQ n * star S = N • (star G * A' * imQ v) := by
      rw [← mul_smul_comm, ← e1]
      noncomm_ring
    have a2 : star G * (C' * (S * imQ n)) * imQ n * star S = -(N • (star G * C')) := by
      rw [← Quaternion.mul_coe_eq_smul, ← mul_neg, ← e2]
      noncomm_ring
    have a3 (x : ℍ[ℝ]) : star G * (x * b) * imQ n * star S = star G * x * (b * imQ n * star S) := by
      noncomm_ring
    rw [hw]
    simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, a1, a2, a3,
      smul_neg, smul_add, smul_smul, inv_mul_cancel₀ hN0]
    module
  have h6 : star T * w * star S = star T * A' + star T * C' * imQ v -
      p • (star T * G * (b * star S)) - q • (star T * T * (b * star S)) := by
    have a1 : star T * (A' * S) * star S = N • (star T * A') := by
      rw [← Quaternion.mul_coe_eq_smul, ← hss]
      noncomm_ring
    have a2 : star T * (C' * (S * imQ n)) * star S = N • (star T * C' * imQ v) := by
      rw [← mul_smul_comm, ← e1]
      noncomm_ring
    have a3 (x : ℍ[ℝ]) : star T * (x * b) * star S = star T * x * (b * star S) := by
      noncomm_ring
    rw [hw]
    simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, a1, a2, a3,
      smul_add, smul_smul, inv_mul_cancel₀ hN0]
    module
  have h7 : (star C * G).im - (star A * T).im = (star C' * G).im - (star A' * T).im := by
    have a1 (x : ℍ[ℝ]) : (star x * x).im = 0 := by
      rw [Quaternion.star_mul_self]
      exact Quaternion.im_coe _
    have a2 : (star T * G).im = -(star G * T).im := by
      rw [← Quaternion.im_star, star_mul, star_star]
    rw [hA, hC]
    simp only [star_add, star_sub, Quaternion.star_smul, add_mul, sub_mul, smul_mul_assoc,
      Quaternion.im_add, Quaternion.im_sub, Quaternion.im_smul, a1, a2]
    module
  have h8 : (F • (p • S + q • (S * imQ n)) - (1 / 2 * (f + 2 * F) * (p * N)) • b +
      (1 / 2 * f * (q * N)) • (b * imQ n)) * imQ n * ((2 * r * E) • star S + (R * E') • star b) =
        p • ((F • S - (1 / 2 * (f + 2 * F) * N) • b) * imQ n *
          ((2 * r * E) • star S + (R * E') • star b)) +
        q • ((F • (S * imQ n) + (1 / 2 * f * N) • (b * imQ n)) * imQ n *
          ((2 * r * E) • star S + (R * E') • star b)) := by
    have a1 : F • (p • S + q • (S * imQ n)) - (1 / 2 * (f + 2 * F) * (p * N)) • b +
        (1 / 2 * f * (q * N)) • (b * imQ n) = p • (F • S - (1 / 2 * (f + 2 * F) * N) • b) +
          q • (F • (S * imQ n) + (1 / 2 * f * N) • (b * imQ n)) := by module
    rw [a1, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
  rw [h5, h6, h7, h8]
  simp only [Quaternion.im_add, Quaternion.im_sub, Quaternion.im_smul, Quaternion.im_neg]
    at h1 h2 h3 h4 ⊢
  linear_combination (norm := module) p • h1 + q • h2 + R • h3 + R • h4

/-- The gauge condition on the variation of a vortex: the algebra. -/
theorem variation_function {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    {S b G D T W : ℍ[ℝ]} (hS : imQ v * S = S * imQ n) (hb : imQ v * b = -(b * imQ n))
    {N E E' R F f r p q : ℝ} (hN : ‖S‖ ^ 2 = N) (hW : W = D * imQ n * star S)
    (hT : T = G * imQ v - W) :
    2 * r * E * F * (star G * (p • T - q • G)).re -
      ((F • (p • S + q • (S * imQ n)) - (1 / 2 * (f + 2 * F) * (p * N)) • b +
        (1 / 2 * f * (q * N)) • (b * imQ n)) * imQ n *
          ((2 * r * E) • star S + (R * E') • star b)).re =
      -(2 * r * E * F * (p * (star G * ((D - G * b) * imQ n * star S)).re + q * (‖G‖ ^ 2 - N))) +
        1 / 2 * f * (q * N) * R * E' * ‖b‖ ^ 2 := by
  have hnn := imQ_mul_self_of_dotProduct_self hn
  have hss (x : ℍ[ℝ]) : x * star x = ((‖x‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq]
  have hGG : star G * G = ((‖G‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq]
  have r1 : (b * star S).re = 0 := re_mul_star_eq_zero hv hS hb
  have r2 : (b * imQ n * star S).re = 0 := by
    refine re_mul_star_eq_zero hv hS ?_
    rw [← mul_assoc, hb, neg_mul]
  have r3 (x : ℍ[ℝ]) : (x * imQ n * star x).re = 0 := by
    have h5 : star (x * imQ n * star x) = -(x * imQ n * star x) := by
      simp only [star_mul, star_star, star_imQ, mul_assoc, mul_neg, neg_mul]
    exact Quaternion.star_eq_neg.1 h5
  have r4 : (S * imQ n * star b).re = 0 := by
    rw [← Quaternion.re_star, star_mul, star_mul, star_star, star_imQ, ← mul_assoc, mul_neg,
      neg_mul, Quaternion.re_neg, r2, neg_zero]
  have r5 : (S * star b).re = 0 := by
    rw [← Quaternion.re_star, star_mul, star_star, r1]
  have e1 (x y : ℍ[ℝ]) : x * imQ n * imQ n * y = -(x * y) := by
    rw [mul_assoc x, hnn, mul_neg_one, neg_mul]
  have e2 : (star G * (G * imQ v)).re = 0 := by
    rw [← mul_assoc, hGG, Quaternion.coe_mul_eq_smul, Quaternion.re_smul, imQ_re, smul_zero]
  have e3 : (star G * ((D - G * b) * imQ n * star S)).re = (star G * W).re := by
    have h1 : star G * ((D - G * b) * imQ n * star S) =
        star G * W - star G * G * (b * imQ n * star S) := by
      rw [hW]
      noncomm_ring
    rw [h1, hGG, Quaternion.coe_mul_eq_smul, Quaternion.re_sub, Quaternion.re_smul, r2, smul_zero,
      sub_zero]
  rw [e3, hT]
  simp only [mul_sub, mul_add, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, e1, hss, hGG,
    Quaternion.re_add, Quaternion.re_sub, Quaternion.re_smul, Quaternion.re_neg, Quaternion.re_coe,
    r1, r2, r3, r4, r5, e2, hN, smul_eq_mul]
  ring

end SeibergWitten.VortexSurface
