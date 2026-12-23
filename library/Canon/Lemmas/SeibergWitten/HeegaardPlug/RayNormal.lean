/-
An explicit normal section near a flat ray along which the lines leave it at different rates.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RaySection
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedRules

/-!
# Normal sections near a flat ray

Near a ray where it has length one a field is `(1, m y, -m z)`, up to its sign, and the rate `m`
may depend on the place on the ray. A part of a constant spinor, divided by the rate, is a section
of the spinor line bundle whose zeros are the ray. We show that it is a normal coordinate of the
ray: the derivatives in its normal directions have length one, and the spinor in its Dirac operator
is explicit, too.

## Main result

* `SeibergWitten.HeegaardPlug.ExactField.IsFlatRay.exists_normal_le`: the bounds for this section.
-/

open Complex Filter Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The inverse length of a field that leaves a ray at the rate `c`. -/
private def invLength (c : ℝ → ℝ) (q : ℝ × ℂ) : ℝ := (√(1 + c q.1 ^ 2 * ‖q.2‖ ^ 2))⁻¹

private theorem invLength_rules (c : ℝ → ℝ) (q : ℝ × ℂ) : 0 < invLength c q ∧ invLength c q ≤ 1 ∧
    invLength c q ^ 2 * (1 + c q.1 ^ 2 * ‖q.2‖ ^ 2) = 1 := by
  have h1 : 0 ≤ c q.1 ^ 2 * ‖q.2‖ ^ 2 := by positivity
  have h2 : 0 < 1 + c q.1 ^ 2 * ‖q.2‖ ^ 2 := by positivity
  refine ⟨inv_pos.2 (Real.sqrt_pos.2 h2), inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith)),
    ?_⟩
  rw [invLength, inv_pow, Real.sq_sqrt h2.le, inv_mul_cancel₀ h2.ne']

private theorem hasFDerivAt_invLength {c : ℝ → ℝ} {c' : ℝ} {q : ℝ × ℂ} (hc : HasDerivAt c c' q.1) :
    HasFDerivAt (invLength c) (-(invLength c q ^ 3) • ((c q.1 * c' * ‖q.2‖ ^ 2) • .fst ℝ ℝ ℂ +
      c q.1 ^ 2 • (innerSL ℝ q.2 ∘L .snd ℝ ℝ ℂ))) q := by
  have h1 : 0 < 1 + c q.1 ^ 2 * ‖q.2‖ ^ 2 := by positivity
  have h2 : HasFDerivAt (fun q : ℝ × ℂ => ‖q.2‖ ^ 2) ((2 • innerSL ℝ q.2) ∘L .snd ℝ ℝ ℂ) q :=
    (hasStrictFDerivAt_norm_sq q.2).hasFDerivAt.comp q hasFDerivAt_snd
  have h3 : HasFDerivAt (fun q : ℝ × ℂ => c q.1 ^ 2) ((2 * c q.1 * c') • .fst ℝ ℝ ℂ) q := by
    have h3 : HasFDerivAt (fun q : ℝ × ℂ => c q.1) (c' • .fst ℝ ℝ ℂ) q :=
      hc.comp_hasFDerivAt (f := Prod.fst) q hasFDerivAt_fst
    refine (h3.pow 2).congr_fderiv ?_
    ext <;> simp [mul_assoc]
  have h4 : HasDerivAt (fun x : ℝ => (√x)⁻¹) (-(invLength c q ^ 3 / 2))
      (1 + c q.1 ^ 2 * ‖q.2‖ ^ 2) := by
    have h5 := Real.sqrt_ne_zero'.2 h1
    refine ((Real.hasDerivAt_sqrt h1.ne').fun_inv h5).congr_deriv ?_
    rw [invLength]
    field_simp
  refine (h4.comp_hasFDerivAt q ((h3.mul h2).const_add 1)).congr_fderiv ?_
  ext
  · simp
    ring
  · simp
    ring

/-- The quaternion `r + b j + d k`. -/
private def quat (r b d : ℝ) : ℍ[ℝ] := ⟨r, 0, b, d⟩

private theorem quat_rules (r b d : ℝ) : (quat r b d).re = r ∧ (quat r b d).imI = 0 ∧
    (quat r b d).imJ = b ∧ (quat r b d).imK = d := ⟨rfl, rfl, rfl, rfl⟩

private theorem unit_rules :
    ((VortexSurface.unit 1).re = 0 ∧ (VortexSurface.unit 1).imI = 1 ∧
      (VortexSurface.unit 1).imJ = 0 ∧ (VortexSurface.unit 1).imK = 0) ∧
    ((VortexSurface.unit 2).re = 0 ∧ (VortexSurface.unit 2).imI = 0 ∧
      (VortexSurface.unit 2).imJ = 1 ∧ (VortexSurface.unit 2).imK = 0) ∧
    (VortexSurface.unit 3).re = 0 ∧ (VortexSurface.unit 3).imI = 0 ∧
      (VortexSurface.unit 3).imJ = 0 ∧ (VortexSurface.unit 3).imK = 1 :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

private theorem units_rules (b c d : ℝ) :
    let q := b • VortexSurface.unit 1 + c • VortexSurface.unit 2 + d • VortexSurface.unit 3
    q.re = 0 ∧ q.imI = b ∧ q.imJ = c ∧ q.imK = d := by
  simp [unit_rules]

/-- The section of the spinor line bundle near the ray, in flat coordinates. -/
private def rayProfile (c : ℝ → ℝ) (q : ℝ × ℂ) : ℍ[ℝ] :=
  quat ((1 - invLength c q) / c q.1) (-(invLength c q * q.2.im)) (-(invLength c q * q.2.re))

/-- The derivative of this section. -/
private theorem hasFDerivAt_rayProfile {c : ℝ → ℝ} {c' : ℝ} {q : ℝ × ℂ} (hc : HasDerivAt c c' q.1)
    (hc0 : 0 < c q.1) {s : ℝ} (hs : s = invLength c q) : ∃ L : ℝ × ℂ →L[ℝ] ℍ[ℝ],
      HasFDerivAt (rayProfile c) L q ∧
      L (1, 0) = quat (s ^ 3 * c' * ‖q.2‖ ^ 2 - (1 - s) * c' / c q.1 ^ 2)
        (s ^ 3 * c q.1 * c' * ‖q.2‖ ^ 2 * q.2.im) (s ^ 3 * c q.1 * c' * ‖q.2‖ ^ 2 * q.2.re) ∧
      L (0, 1) = quat (s ^ 3 * c q.1 * q.2.re) (s ^ 3 * c q.1 ^ 2 * q.2.re * q.2.im)
        (s ^ 3 * c q.1 ^ 2 * q.2.re ^ 2 - s) ∧
      L (0, I) = quat (s ^ 3 * c q.1 * q.2.im) (s ^ 3 * c q.1 ^ 2 * q.2.im ^ 2 - s)
        (s ^ 3 * c q.1 ^ 2 * q.2.re * q.2.im) := by
  have h1 := hasFDerivAt_invLength hc
  rw [← hs] at h1
  have h2 : HasFDerivAt (fun q : ℝ × ℂ => (c q.1)⁻¹) (-(c' / c q.1 ^ 2) • .fst ℝ ℝ ℂ) q := by
    have h3 := HasDerivAt.comp_hasFDerivAt (f := Prod.fst) q (hc.fun_inv hc0.ne')
      (hasFDerivAt_fst (𝕜 := ℝ) (F := ℂ))
    refine h3.congr_fderiv ?_
    ext <;> simp [neg_div]
  have h3 : HasFDerivAt (fun q : ℝ × ℂ => q.2.im) (imCLM ∘L .snd ℝ ℝ ℂ) q :=
    (imCLM ∘L .snd ℝ ℝ ℂ).hasFDerivAt
  have h4 : HasFDerivAt (fun q : ℝ × ℂ => q.2.re) (reCLM ∘L .snd ℝ ℝ ℂ) q :=
    (reCLM ∘L .snd ℝ ℝ ℂ).hasFDerivAt
  have h5 := (((h1.const_sub 1).mul h2).smul_const (1 : ℍ[ℝ])).sub
    (((h1.mul h3).smul_const (VortexSurface.unit 2)).add
      ((h1.mul h4).smul_const (VortexSurface.unit 3)))
  refine ⟨_, h5.congr_of_eventuallyEq (.of_forall fun q => ?_), ?_, ?_, ?_⟩
  · ext <;> simp [rayProfile, quat_rules, unit_rules, div_eq_mul_inv]
  · ext <;> simp [quat_rules, unit_rules, ← hs] <;> field_simp
    ring
  · ext <;> simp [quat_rules, unit_rules, ← hs] <;> field_simp
    ring
  · ext <;> simp [quat_rules, unit_rules, ← hs] <;> field_simp
    ring

/-- The parts of the spinor for a field near the ray. -/
private theorem smul_alphaPart_eq {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {n : Fin 3 → ℝ} {x : ℍ[ℝ]}
    (hxn : imQ ![ς, 0, 0] * x = -(x * imQ n)) {s c y z : ℝ} (hc : 0 < c) :
    (2 / c) • alphaPart ((ς * s) • ![1, c * y, -(c * z)]) n x =
      quat ((1 - s) / c) (-(s * z)) (-(s * y)) * x ∧
    c • betaPart ((ς * s) • ![1, c * y, -(c * z)]) n x =
      (c / 2) • (quat (1 + s) (s * c * z) (s * c * y) * x) := by
  have hς2 : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  obtain ⟨w, hw⟩ : ∃ w, w = (ς * s) • (![1, c * y, -(c * z)] : Fin 3 → ℝ) := ⟨_, rfl⟩
  have h1 : imQ w * x * imQ n = -(imQ w * imQ ![ς, 0, 0] * x) := by
    rw [mul_assoc, mul_assoc, hxn]
    noncomm_ring
  have h2 : imQ w * imQ ![ς, 0, 0] = quat (-s) (-(s * c * z)) (-(s * c * y)) := by
    rw [hw]
    ext <;> simp [quat_rules, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    · linear_combination s * hς2
    · linear_combination (s * c * z) * hς2
    · linear_combination (s * c * y) * hς2
  rw [← hw, alphaPart, betaPart, h1, h2, sub_neg_eq_add, ← one_add_mul, ← sub_eq_add_neg,
    ← one_sub_mul, smul_smul, smul_smul, ← smul_mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc]
  constructor
  · congr 1
    ext <;> simp [quat_rules] <;> grind
  · rw [mul_one_div]
    congr 2
    ext <;> simp [quat_rules]

/-- The length of a quaternion is at most the sum of its components. -/
private theorem norm_le_sum (q : ℍ[ℝ]) : ‖q‖ ≤ |q.re| + |q.imI| + |q.imJ| + |q.imK| := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', ← sq_abs q.re,
    ← sq_abs q.imI, ← sq_abs q.imJ, ← sq_abs q.imK]
  have h1 := abs_nonneg q.re
  have h2 := abs_nonneg q.imI
  have h3 := abs_nonneg q.imJ
  have h4 := abs_nonneg q.imK
  nlinarith [mul_nonneg h1 h2, mul_nonneg h1 h3, mul_nonneg h1 h4, mul_nonneg h2 h3,
    mul_nonneg h2 h4, mul_nonneg h3 h4]

private theorem dirac_eq (a b d q x : ℍ[ℝ]) (r c s y z : ℝ) :
    -((VortexSurface.unit 1 * a + VortexSurface.unit 2 * b + VortexSurface.unit 3 * d) * x) -
      (1 / 2 : ℝ) • (star ((2 * r) • VortexSurface.unit 1 + (2 * (s * y)) • VortexSurface.unit 2 +
        (2 * (s * z)) • VortexSurface.unit 3) * ((c / 2) • (q * x))) =
    ((c / 2 * r) • (VortexSurface.unit 1 * q) - VortexSurface.unit 1 * a +
      ((c * s / 2) • ((y • VortexSurface.unit 2 + z • VortexSurface.unit 3) * q) -
        (VortexSurface.unit 2 * b + VortexSurface.unit 3 * d))) * x := by
  have h1 : star (VortexSurface.unit 1) = -VortexSurface.unit 1 := Quaternion.star_eq_neg.2 rfl
  have h2 : star (VortexSurface.unit 2) = -VortexSurface.unit 2 := Quaternion.star_eq_neg.2 rfl
  have h3 : star (VortexSurface.unit 3) = -VortexSurface.unit 3 := Quaternion.star_eq_neg.2 rfl
  simp only [star_add, Quaternion.star_smul, h1, h2, h3, add_mul, sub_mul, smul_mul_assoc,
    mul_smul_comm, neg_mul, mul_assoc, smul_neg, smul_add]
  module

section

variable {s c : ℝ} {z : ℂ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hs : s ^ 2 * (1 + c ^ 2 * ‖z‖ ^ 2) = 1)

include hs0 hs1 hs

private theorem one_sub_le : 1 - s ≤ c ^ 2 * ‖z‖ ^ 2 := by
  have h1 : (1 - s) * (1 + s) = s ^ 2 * (c ^ 2 * ‖z‖ ^ 2) := by linear_combination -hs
  have h2 : s ^ 2 * (c ^ 2 * ‖z‖ ^ 2) ≤ c ^ 2 * ‖z‖ ^ 2 :=
    mul_le_of_le_one_left (by positivity) (pow_le_one₀ hs0.le hs1)
  nlinarith

variable {M : ℝ} (hc0 : 0 < c) (hcM : c ≤ M) (hM : 1 ≤ M) (hz : ‖z‖ ≤ 1)

include hc0 hcM hM hz

/-- The derivative of the section along the ray is small. -/
private theorem norm_along_le {c' : ℝ} (hc' : |c'| ≤ M) :
    ‖quat (s ^ 3 * c' * ‖z‖ ^ 2 - (1 - s) * c' / c ^ 2)
      (s ^ 3 * c * c' * ‖z‖ ^ 2 * z.im) (s ^ 3 * c * c' * ‖z‖ ^ 2 * z.re)‖ ≤
        4 * M ^ 2 * ‖z‖ ^ 2 := by
  have h0 := one_sub_le hs0 hs1 hs
  have hs3 : s ^ 3 ≤ 1 := pow_le_one₀ hs0.le hs1
  have h1 : |s ^ 3 * c' * ‖z‖ ^ 2| ≤ M * ‖z‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ 3),
      abs_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ 2)]
    gcongr
    exact (mul_le_of_le_one_left (abs_nonneg _) hs3).trans hc'
  have h2 : |(1 - s) * c' / c ^ 2| ≤ M * ‖z‖ ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - s),
      abs_of_nonneg (by positivity : 0 ≤ c ^ 2), div_le_iff₀ (by positivity)]
    calc (1 - s) * |c'| ≤ c ^ 2 * ‖z‖ ^ 2 * M := by gcongr
      _ = _ := by ring
  have h3 {y : ℝ} (hy : |y| ≤ 1) : |s ^ 3 * c * c' * ‖z‖ ^ 2 * y| ≤ M ^ 2 * ‖z‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ 3),
      abs_of_nonneg (by positivity : 0 ≤ ‖z‖ ^ 2), abs_of_pos hc0]
    calc s ^ 3 * c * |c'| * ‖z‖ ^ 2 * |y| ≤ 1 * M * M * ‖z‖ ^ 2 * 1 := by gcongr
      _ = _ := by ring
  have h4 := h3 ((abs_im_le_norm z).trans hz)
  have h5 := h3 ((abs_re_le_norm z).trans hz)
  have h6 : M * ‖z‖ ^ 2 ≤ M ^ 2 * ‖z‖ ^ 2 := by
    gcongr
    nlinarith
  refine (norm_le_sum _).trans ?_
  obtain ⟨h7, h8, h9, h10⟩ := quat_rules (s ^ 3 * c' * ‖z‖ ^ 2 - (1 - s) * c' / c ^ 2)
    (s ^ 3 * c * c' * ‖z‖ ^ 2 * z.im) (s ^ 3 * c * c' * ‖z‖ ^ 2 * z.re)
  rw [h7, h8, h9, h10, abs_zero]
  linarith [abs_sub (s ^ 3 * c' * ‖z‖ ^ 2) ((1 - s) * c' / c ^ 2)]

/-- The Dirac operator of the section across the ray. -/
private theorem norm_across_le :
    ‖(c * s ^ 3 / 2) • ((z.re • VortexSurface.unit 2 + z.im • VortexSurface.unit 3) *
        quat (1 + s) (s * c * z.im) (s * c * z.re)) -
      (VortexSurface.unit 2 * quat (s ^ 3 * c * z.re) (s ^ 3 * c ^ 2 * z.re * z.im)
          (s ^ 3 * c ^ 2 * z.re ^ 2 - s) +
        VortexSurface.unit 3 * quat (s ^ 3 * c * z.im) (s ^ 3 * c ^ 2 * z.im ^ 2 - s)
          (s ^ 3 * c ^ 2 * z.re * z.im))‖ ≤ 5 * M ^ 3 * ‖z‖ ^ 2 := by
  have h0 := one_sub_le hs0 hs1 hs
  have hs3 : s ^ 3 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hZ : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    ring
  refine (norm_le_sum _).trans ?_
  have h8 : c ^ 2 ≤ M ^ 2 := by gcongr
  have h9 {a b d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 2) (hd : |d| ≤ ‖z‖ ^ 2 / 2) :
      |a * b * c ^ 2 * d| ≤ M ^ 2 * ‖z‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c ^ 2)]
    calc |a| * |b| * c ^ 2 * |d| ≤ 1 * 2 * M ^ 2 * (‖z‖ ^ 2 / 2) := by gcongr
      _ = _ := by ring
  have hs3' : |s ^ 3| ≤ 1 := by rwa [abs_of_nonneg (by positivity)]
  have h1 : |s ^ 3 * (2 - s) * c ^ 2 * (z.re * z.im)| ≤ M ^ 2 * ‖z‖ ^ 2 := by
    refine h9 hs3' (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ?_)
    rw [hZ]
    constructor <;> nlinarith [sq_nonneg (z.re - z.im), sq_nonneg (z.re + z.im)]
  have h2 : |s ^ 3 * (s - 2) * c ^ 2 * ((z.re ^ 2 - z.im ^ 2) / 2)| ≤ M ^ 2 * ‖z‖ ^ 2 := by
    refine h9 hs3' (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ?_)
    rw [hZ]
    constructor <;> nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have h3 {y : ℝ} (hy : |y| ≤ 1) : |c * s ^ 3 / 2 * (s - 1) * y| ≤ M ^ 3 * ‖z‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ 1 - s), abs_of_nonneg
      (by positivity : 0 ≤ c * s ^ 3 / 2)]
    calc c * s ^ 3 / 2 * (1 - s) * |y| ≤ M * 1 / 1 * (M ^ 2 * ‖z‖ ^ 2) * 1 := by
          gcongr
          · norm_num
          · exact h0.trans (by gcongr)
      _ = _ := by ring
  have h4 := h3 ((abs_im_le_norm z).trans hz)
  have h5 := h3 ((abs_re_le_norm z).trans hz)
  have h6 : M ^ 2 * ‖z‖ ^ 2 ≤ M ^ 3 * ‖z‖ ^ 2 := by
    gcongr
    norm_num
  have h7 : 0 ≤ M ^ 3 * ‖z‖ ^ 2 := by positivity
  refine le_trans (le_of_eq ?_) (show |s ^ 3 * (2 - s) * c ^ 2 * (z.re * z.im)| +
    |s ^ 3 * (s - 2) * c ^ 2 * ((z.re ^ 2 - z.im ^ 2) / 2)| + |c * s ^ 3 / 2 * (s - 1) * z.re| +
      |c * s ^ 3 / 2 * (s - 1) * z.im| ≤ _ by linarith)
  congr 1
  · congr 1
    · congr 1
      · congr 1
        simp [quat_rules, unit_rules]
        ring
      · congr 1
        simp [quat_rules, unit_rules]
        ring
    · congr 1
      simp [quat_rules, unit_rules]
      ring
  · congr 1
    simp [quat_rules, unit_rules]
    ring

/-- Vectors of the line bundle near the ray have nearly the length of their inner products with the
derivatives of the section. -/
private theorem normalVector_le {a w : ℍ[ℝ]}
    (ha : ‖a‖ ≤ 4 * M ^ 2 * ‖z‖ ^ 2) (h1 : (1 + s) * w.imI = s * c * (z.im * w.imK - z.re * w.imJ))
    (h2 : (1 + s) * w.re = -(s * c * (z.re * w.imK + z.im * w.imJ))) :
    |⟪a, w⟫ ^ 2 + ⟪quat (s ^ 3 * c * z.re) (s ^ 3 * c ^ 2 * z.re * z.im)
          (s ^ 3 * c ^ 2 * z.re ^ 2 - s), w⟫ ^ 2 +
        ⟪quat (s ^ 3 * c * z.im) (s ^ 3 * c ^ 2 * z.im ^ 2 - s)
          (s ^ 3 * c ^ 2 * z.re * z.im), w⟫ ^ 2 - ‖w‖ ^ 2| ≤ 23 * M ^ 4 * ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
  have hZ : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    ring
  have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have h3 : ⟪quat (s ^ 3 * c * z.re) (s ^ 3 * c ^ 2 * z.re * z.im)
      (s ^ 3 * c ^ 2 * z.re ^ 2 - s), w⟫ = -(s * w.imK + s ^ 2 * c * z.re * w.re) := by
    rw [Quaternion.inner_def]
    simp [quat_rules]
    linear_combination s ^ 2 * c * z.re * h2
  have h4 : ⟪quat (s ^ 3 * c * z.im) (s ^ 3 * c ^ 2 * z.im ^ 2 - s)
      (s ^ 3 * c ^ 2 * z.re * z.im), w⟫ = -(s * w.imJ + s ^ 2 * c * z.im * w.re) := by
    rw [Quaternion.inner_def]
    simp [quat_rules]
    linear_combination s ^ 2 * c * z.im * h2
  have h5 : s ^ 2 * c ^ 2 * ‖z‖ ^ 2 ≤ M ^ 2 * ‖z‖ ^ 2 := by
    gcongr
    calc s ^ 2 * c ^ 2 ≤ 1 * M ^ 2 := by
          gcongr
          exact pow_le_one₀ hs0.le hs1
      _ = _ := one_mul _
  have h6 {a b : ℝ} (h : (1 + s) * a = b) (hb : b ^ 2 ≤ s ^ 2 * c ^ 2 * (‖z‖ ^ 2 * ‖w‖ ^ 2)) :
      a ^ 2 ≤ M ^ 2 * ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
    calc a ^ 2 ≤ (1 + s) ^ 2 * a ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg a) (one_le_pow₀ (by linarith))
      _ = b ^ 2 := by rw [← h, mul_pow]
      _ ≤ _ := hb.trans (by
        rw [← mul_assoc]
        gcongr)
  have h7 : w.imI ^ 2 ≤ M ^ 2 * ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
    refine h6 h1 ?_
    rw [mul_pow, mul_pow]
    gcongr
    rw [hZ, hw]
    nlinarith [sq_nonneg (z.im * w.imJ + z.re * w.imK), sq_nonneg (z.re * w.re),
      sq_nonneg (z.re * w.imI), sq_nonneg (z.im * w.re), sq_nonneg (z.im * w.imI)]
  have h8 : w.re ^ 2 ≤ M ^ 2 * ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
    refine h6 h2 ?_
    rw [neg_sq, mul_pow, mul_pow]
    gcongr
    rw [hZ, hw]
    nlinarith [sq_nonneg (z.re * w.imJ - z.im * w.imK), sq_nonneg (z.re * w.re),
      sq_nonneg (z.re * w.imI), sq_nonneg (z.im * w.re), sq_nonneg (z.im * w.imI)]
  have h9 : ⟪a, w⟫ ^ 2 ≤ 16 * M ^ 4 * ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
    have h9 : ‖a‖ ≤ 4 * M ^ 2 * ‖z‖ := ha.trans (by
      gcongr
      exact pow_le_of_le_one (norm_nonneg z) hz two_ne_zero)
    calc ⟪a, w⟫ ^ 2 ≤ (‖a‖ * ‖w‖) ^ 2 := sq_le_sq.2 (by
          rw [abs_of_nonneg (by positivity : 0 ≤ ‖a‖ * ‖w‖)]
          exact abs_real_inner_le_norm a w)
      _ ≤ (4 * M ^ 2 * ‖z‖ * ‖w‖) ^ 2 := by gcongr
      _ = _ := by ring
  have h10 : (1 - s ^ 2) * (w.imJ ^ 2 + w.imK ^ 2) ≤ M ^ 2 * ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [show 1 - s ^ 2 = s ^ 2 * c ^ 2 * ‖z‖ ^ 2 by linear_combination -hs]
    gcongr
    rw [hw]
    nlinarith [sq_nonneg w.re, sq_nonneg w.imI]
  have h11 : 0 ≤ (1 - s ^ 2) * (w.imJ ^ 2 + w.imK ^ 2) :=
    mul_nonneg (sub_nonneg.2 (pow_le_one₀ hs0.le hs1)) (by positivity)
  have h12 : M ^ 2 * ‖z‖ ^ 2 * ‖w‖ ^ 2 ≤ M ^ 4 * ‖z‖ ^ 2 * ‖w‖ ^ 2 := by
    gcongr
    norm_num
  have h13 : ⟪a, w⟫ ^ 2 + (-(s * w.imK + s ^ 2 * c * z.re * w.re)) ^ 2 +
      (-(s * w.imJ + s ^ 2 * c * z.im * w.re)) ^ 2 - ‖w‖ ^ 2 =
      ⟪a, w⟫ ^ 2 - (1 - s ^ 2) * (w.imJ ^ 2 + w.imK ^ 2) - w.imI ^ 2 -
        (1 + (s * (1 + s)) ^ 2) * w.re ^ 2 := by
    rw [hw]
    linear_combination 2 * s ^ 2 * w.re * h2 + w.re ^ 2 * s ^ 2 * hs - s ^ 4 * c ^ 2 * w.re ^ 2 * hZ
  have h14 : (s * (1 + s)) ^ 2 ≤ 4 := by
    calc (s * (1 + s)) ^ 2 ≤ (1 * (1 + 1)) ^ 2 := by gcongr
      _ = _ := by norm_num
  have h15 : (1 + (s * (1 + s)) ^ 2) * w.re ^ 2 ≤ 5 * (M ^ 2 * ‖z‖ ^ 2 * ‖w‖ ^ 2) := by
    gcongr
    linarith
  have h16 : 0 ≤ (1 + (s * (1 + s)) ^ 2) * w.re ^ 2 := by positivity
  have h17 := sq_nonneg ⟪a, w⟫
  have h18 := sq_nonneg w.imI
  have h19 : 0 ≤ M ^ 4 * ‖z‖ ^ 2 * ‖w‖ ^ 2 := by positivity
  rw [h3, h4, h13, abs_le]
  constructor <;> linarith

end

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {D : Set (ℝ × ℂ)} {g : ℝ × ℂ → Y} {n : Fin 3 → ℝ}
  (hg : IsFlatRegion e ![1, 0, 0] ![0, 1, 0] D g) {p : ℝ × ℂ} (hp : p ∈ D)
  (hn : ∀ q ∈ D, direction he u (g q) = n) {c : ℝ → ℝ} {c' : ℝ} (hc : HasDerivAt c c' p.1)
  (hc0 : 0 < c p.1) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) {σ : ℝ → Y → ℍ[ℝ]} (hσ : HasBoundedDerivs e σ)
  (h : ∀ᶠ q in 𝓝 p, ∀ t, σ t (g q) = rayProfile c q * x) {s : ℝ} (hs : s = invLength c p)

include hg hp hn hc hc0 hx hσ h hs

/-- The operators on the section near the ray, in flat coordinates. -/
private theorem ray_rules (t : ℝ) :
    let a := quat (s ^ 3 * c' * ‖p.2‖ ^ 2 - (1 - s) * c' / c p.1 ^ 2)
      (s ^ 3 * c p.1 * c' * ‖p.2‖ ^ 2 * p.2.im) (s ^ 3 * c p.1 * c' * ‖p.2‖ ^ 2 * p.2.re)
    let b := quat (s ^ 3 * c p.1 * p.2.re) (s ^ 3 * c p.1 ^ 2 * p.2.re * p.2.im)
      (s ^ 3 * c p.1 ^ 2 * p.2.re ^ 2 - s)
    let d := quat (s ^ 3 * c p.1 * p.2.im) (s ^ 3 * c p.1 ^ 2 * p.2.im ^ 2 - s)
      (s ^ 3 * c p.1 ^ 2 * p.2.re * p.2.im)
    pathDirac he u 0 σ t (g p) = -((VortexSurface.unit 1 * a + VortexSurface.unit 2 * b +
      VortexSurface.unit 3 * d) * x) ∧
    pathGradient e (fun s z => ‖σ s z‖ ^ 2) t (g p) =
      (2 * ⟪rayProfile c p, a⟫) • VortexSurface.unit 1 +
      (2 * ⟪rayProfile c p, b⟫) • VortexSurface.unit 2 +
      (2 * ⟪rayProfile c p, d⟫) • VortexSurface.unit 3 ∧
    ∀ w, normalVector e σ t (g p) w = ⟪a, w * star x⟫ • VortexSurface.unit 1 +
      ⟪b, w * star x⟫ • VortexSurface.unit 2 + ⟪d, w * star x⟫ • VortexSurface.unit 3 := by
  intro a b d
  obtain ⟨L, hL, ha, hb, hd⟩ := hasFDerivAt_rayProfile hc hc0 hs
  have hx1 : x * star x = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hx]
    simp
  have hi (q w : ℍ[ℝ]) : ⟪q * x, w⟫ = ⟪q, w * star x⟫ := by
    rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, star_star, mul_assoc]
  have e1 : imQ ![1, 0, 0] = VortexSurface.unit 1 := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, VortexSurface.unit]
  have e2 : imQ ![0, 1, 0] = VortexSurface.unit 2 := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, VortexSurface.unit]
  have e3 : VortexSurface.unit 1 * VortexSurface.unit 2 = VortexSurface.unit 3 := by
    rw [← e1, ← e2]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, VortexSurface.unit]
  have h1 : HasFDerivAt (fun q => σ t (g q)) ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip x ∘L L) p :=
    (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip x).hasFDerivAt.comp p hL).congr_of_eventuallyEq
      (h.mono fun q hq => hq t)
  have h2 : deriv (fun s => σ s (g p)) t = 0 := by simp [h.self_of_nhds]
  have hσt : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (σ t) (g p) :=
    (hσ.contMDiff.comp (contMDiff_const (c := t).prodMk contMDiff_id)).mdifferentiableAt (by simp)
  refine ⟨?_, ?_, fun w => ?_⟩
  · rw [hg.pathDirac_apply hp hn hσt, h1.fderiv, h2, e1, e2, e3]
    simp [ha, hb, hd, a, b, d, add_mul, mul_assoc]
  · have h3 : HasFDerivAt (fun q => ‖σ t (g q)‖ ^ 2) (2 • innerSL ℝ (rayProfile c p) ∘L L) p := by
      refine (hL.norm_sq.congr_of_eventuallyEq (h.mono fun q hq => ?_))
      simp only [hq t, norm_mul, hx, mul_one]
    have h4 : deriv (fun s => ‖σ s (g p)‖ ^ 2) t = 0 := by simp [h.self_of_nhds]
    have h5 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ‖σ t y‖ ^ 2) (g p) :=
      (contDiff_norm_sq ℝ (n := ∞)).contMDiff.mdifferentiableAt (by simp) |>.comp (g p) hσt
    rw [hg.pathGradient_apply hp h5, h3.fderiv, h4, e1, e2, e3]
    simp [ha, hb, hd, a, b, d]
  · have h3 : normalVector e σ t (g p) w = pathGradient e (fun s y => ⟪w, σ s y⟫) t (g p) := by
      have h3 (q : ℍ[ℝ]) : pathDeriv e (fun s y => ⟪w, σ s y⟫) t (g p) q =
          ⟪w, pathDeriv e σ t (g p) q⟫ := hσ.pathDeriv_clm (innerSL ℝ w) q
      simp only [normalVector, pathGradient, h3, real_inner_comm]
    have h4 : HasFDerivAt (fun q => ⟪w, σ t (g q)⟫) (innerSL ℝ w ∘L
        (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip x ∘L L) p := (innerSL ℝ w).hasFDerivAt.comp p h1
    have h5 : deriv (fun s => ⟪w, σ s (g p)⟫) t = 0 := by simp [h.self_of_nhds]
    have h7 (q : ℍ[ℝ]) : ⟪w, q * x⟫ = ⟪q, w * star x⟫ := (real_inner_comm _ _).trans (hi q w)
    rw [h3, hg.pathGradient_apply hp
      ((innerSL ℝ w).differentiableAt.mdifferentiableAt.comp (g p) hσt), h4.fderiv, h5, e1, e2, e3]
    simp [ha, hb, hd, h7, a, b, d]

/-- The section is a normal coordinate of the ray. -/
private theorem ray_le {M : ℝ} (hM : 1 ≤ M) (hcM : c p.1 ≤ M) (hc' : |c'| ≤ M) (hz : ‖p.2‖ ≤ 1)
    {ς : ℝ} (hς : ς = 1 ∨ ς = -1) (hxn : imQ ![ς, 0, 0] * x = -(x * imQ n)) (t : ℝ) :
    (σ t (g p) = 0 ↔ p.2 = 0) ∧
    (p.2 = 0 → ∀ w, (normalVector e σ t (g p) w).re = 0 ∧ (normalVector e σ t (g p) w).imI = 0) ∧
    ‖pathDirac he u 0 σ t (g p) - (1 / 2 : ℝ) •
      (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t (g p)) * ((c p.1 / 2) •
        (quat (1 + s) (s * c p.1 * p.2.im) (s * c p.1 * p.2.re) * x)))‖ ≤
          66 * M ^ 7 * ‖σ t (g p)‖ ^ 2 ∧
    ∀ w, imQ ((ς * s) • ![1, c p.1 * p.2.re, -(c p.1 * p.2.im)]) * w = w * imQ n →
      |‖normalVector e σ t (g p) w‖ ^ 2 - ‖w‖ ^ 2| ≤ 66 * M ^ 7 * ‖σ t (g p)‖ ^ 2 * ‖w‖ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := ray_rules hg hp hn hc hc0 hx hσ h hs t
  obtain ⟨hs0, hs1, hs2⟩ := invLength_rules c p
  rw [← hs] at hs0 hs1 hs2
  have h4 := norm_along_le hs0 hs1 hs2 hc0 hcM hM hz hc'
  have h5 := norm_across_le hs0 hs1 hs2 hc0 hcM hM hz
  have hx1 : x * star x = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hx]
    simp
  have hx2 : star x * x = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hx]
    simp
  have hσt : ‖σ t (g p)‖ = ‖rayProfile c p‖ := by
    rw [h.self_of_nhds t, norm_mul, hx, mul_one]
  have hnorm (q : ℍ[ℝ]) : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have hZ : ‖p.2‖ ^ 2 = p.2.re ^ 2 + p.2.im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    ring
  have h6 : ‖p.2‖ ^ 2 ≤ 2 * M ^ 2 * ‖σ t (g p)‖ ^ 2 := by
    have h6 : s ^ 2 * ‖p.2‖ ^ 2 ≤ ‖σ t (g p)‖ ^ 2 := by
      rw [hσt, hnorm, rayProfile, ← hs, hZ]
      simp only [quat_rules]
      nlinarith [sq_nonneg ((1 - s) / c p.1)]
    have h7 : 1 + c p.1 ^ 2 * ‖p.2‖ ^ 2 ≤ 2 * M ^ 2 := by
      have h7 : c p.1 ^ 2 * ‖p.2‖ ^ 2 ≤ M ^ 2 * 1 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg _) hz
      nlinarith
    calc ‖p.2‖ ^ 2 = (1 + c p.1 ^ 2 * ‖p.2‖ ^ 2) * (s ^ 2 * ‖p.2‖ ^ 2) := by
          linear_combination -‖p.2‖ ^ 2 * hs2
      _ ≤ _ := by gcongr
  have hc1 (y : ℝ) : (1 - s) / c p.1 * (s ^ 3 * c p.1 * y) = (1 - s) * s ^ 3 * y := by
    field_simp
  have h7 : ⟪rayProfile c p, quat (s ^ 3 * c p.1 * p.2.re) (s ^ 3 * c p.1 ^ 2 * p.2.re * p.2.im)
      (s ^ 3 * c p.1 ^ 2 * p.2.re ^ 2 - s)⟫ = s ^ 3 * p.2.re := by
    rw [Quaternion.inner_def, rayProfile, ← hs]
    simp [quat_rules, hc1]
    linear_combination s ^ 4 * c p.1 ^ 2 * p.2.re * hZ - s ^ 2 * p.2.re * hs2
  have h8 : ⟪rayProfile c p, quat (s ^ 3 * c p.1 * p.2.im) (s ^ 3 * c p.1 ^ 2 * p.2.im ^ 2 - s)
      (s ^ 3 * c p.1 ^ 2 * p.2.re * p.2.im)⟫ = s ^ 3 * p.2.im := by
    rw [Quaternion.inner_def, rayProfile, ← hs]
    simp [quat_rules, hc1]
    linear_combination s ^ 4 * c p.1 ^ 2 * p.2.im * hZ - s ^ 2 * p.2.im * hs2
  have h9 : M ^ 2 ≤ M ^ 5 := pow_le_pow_right₀ hM (by norm_num)
  have h10 : M ^ 3 ≤ M ^ 5 := pow_le_pow_right₀ hM (by norm_num)
  have h11 : M ^ 4 ≤ M ^ 5 := pow_le_pow_right₀ hM (by norm_num)
  have h12 {a b : ℝ} (ha : a ≤ 33 * M ^ 5 * ‖p.2‖ ^ 2 * b) (hb : 0 ≤ b) :
      a ≤ 66 * M ^ 7 * ‖σ t (g p)‖ ^ 2 * b :=
    calc a ≤ 33 * M ^ 5 * (2 * M ^ 2 * ‖σ t (g p)‖ ^ 2) * b := ha.trans (by gcongr)
      _ = _ := by ring
  obtain ⟨a, ha⟩ : ∃ a, a = quat (s ^ 3 * c' * ‖p.2‖ ^ 2 - (1 - s) * c' / c p.1 ^ 2)
      (s ^ 3 * c p.1 * c' * ‖p.2‖ ^ 2 * p.2.im) (s ^ 3 * c p.1 * c' * ‖p.2‖ ^ 2 * p.2.re) :=
    ⟨_, rfl⟩
  rw [← ha] at h1 h2 h4
  simp only [← ha] at h3
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h w => ?_, ?_, fun w hw => ?_⟩
  · rw [h, norm_zero, zero_pow two_ne_zero, mul_zero] at h6
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h6 (sq_nonneg _)))
  · rw [← norm_eq_zero, hσt, ← sq_eq_zero_iff, hnorm, rayProfile, ← hs]
    have h13 : s = 1 := by
      rw [h, norm_zero] at hs2
      nlinarith
    simp [quat_rules, h, h13]
  · rw [h3]
    have h13 := units_rules ⟪a, w * star x⟫ ⟪quat (s ^ 3 * c p.1 * p.2.re)
      (s ^ 3 * c p.1 ^ 2 * p.2.re * p.2.im) (s ^ 3 * c p.1 ^ 2 * p.2.re ^ 2 - s), w * star x⟫
      ⟪quat (s ^ 3 * c p.1 * p.2.im) (s ^ 3 * c p.1 ^ 2 * p.2.im ^ 2 - s)
        (s ^ 3 * c p.1 ^ 2 * p.2.re * p.2.im), w * star x⟫
    refine ⟨h13.1, h13.2.1.trans ?_⟩
    rw [h, norm_zero, zero_pow two_ne_zero, mul_zero, norm_le_zero_iff] at h4
    rw [h4, inner_zero_left]
  · rw [h1, h2, h7, h8, dirac_eq, norm_mul, hx, mul_one]
    have hu : ‖VortexSurface.unit 1‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, hnorm]
      simp [VortexSurface.unit]
    have hy : |p.2.re| ≤ 1 ∧ |p.2.im| ≤ 1 :=
      ⟨(abs_re_le_norm _).trans hz, (abs_im_le_norm _).trans hz⟩
    have h13 : ‖rayProfile c p‖ ≤ 3 * M := by
      refine (norm_le_sum _).trans ?_
      rw [rayProfile, ← hs]
      simp only [quat_rules, abs_zero, abs_neg, abs_mul, abs_of_pos hs0]
      have h13 : |(1 - s) / c p.1| ≤ M := by
        rw [abs_of_nonneg (div_nonneg (sub_nonneg.2 hs1) hc0.le), div_le_iff₀ hc0]
        calc 1 - s ≤ c p.1 ^ 2 * ‖p.2‖ ^ 2 := one_sub_le hs0 hs1 hs2
          _ ≤ c p.1 ^ 2 * 1 := by
            gcongr
            exact pow_le_one₀ (norm_nonneg _) hz
          _ = c p.1 * c p.1 := by ring
          _ ≤ _ := by gcongr
      linarith [mul_le_one₀ hs1 (abs_nonneg _) hy.1, mul_le_one₀ hs1 (abs_nonneg _) hy.2]
    have h14 : ‖quat (1 + s) (s * c p.1 * p.2.im) (s * c p.1 * p.2.re)‖ ≤ 4 * M := by
      refine (norm_le_sum _).trans ?_
      simp only [quat_rules, abs_zero, abs_mul, abs_of_pos hs0, abs_of_pos hc0,
        abs_of_pos (by linarith : 0 < 1 + s)]
      have h14 {y : ℝ} (hy : |y| ≤ 1) : s * c p.1 * |y| ≤ M :=
        calc s * c p.1 * |y| ≤ 1 * M * 1 := by gcongr
          _ = M := by ring
      linarith [h14 hy.1, h14 hy.2]
    have h15 : |⟪rayProfile c p, a⟫| ≤ 3 * M * (4 * M ^ 2 * ‖p.2‖ ^ 2) :=
      (abs_real_inner_le_norm _ _).trans (by gcongr)
    have h16 {a : ℝ} (ha : a ≤ 33 * M ^ 5 * ‖p.2‖ ^ 2) : a ≤ 66 * M ^ 7 * ‖σ t (g p)‖ ^ 2 := by
      simpa using h12 (b := 1) (by simpa using ha) zero_le_one
    refine h16 ((norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) h5).trans ?_))
    rw [norm_smul, norm_mul (VortexSurface.unit 1), norm_mul (VortexSurface.unit 1), hu, one_mul,
      one_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (half_pos hc0)]
    calc c p.1 / 2 * |⟪rayProfile c p, a⟫| *
          ‖quat (1 + s) (s * c p.1 * p.2.im) (s * c p.1 * p.2.re)‖ + ‖a‖ + 5 * M ^ 3 * ‖p.2‖ ^ 2 ≤
        M / 2 * (3 * M * (4 * M ^ 2 * ‖p.2‖ ^ 2)) * (4 * M) + 4 * M ^ 2 * ‖p.2‖ ^ 2 +
          5 * M ^ 3 * ‖p.2‖ ^ 2 := by gcongr
      _ = (24 * M ^ 5 + 4 * M ^ 2 + 5 * M ^ 3) * ‖p.2‖ ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        linarith
  · have h13 : ‖w * star x‖ = ‖w‖ := by rw [norm_mul, norm_star, hx, mul_one]
    rw [h3, hnorm, (units_rules _ _ _).1, (units_rules _ _ _).2.1, (units_rules _ _ _).2.2.1,
      (units_rules _ _ _).2.2.2, zero_pow two_ne_zero, zero_add]
    refine h12 ?_ (sq_nonneg _)
    have h14 := normalVector_le (w := w * star x) hs0 hs1 hs2 hc0 hcM hM hz h4
    have h15 : star x * imQ ![ς, 0, 0] = -(imQ n * star x) := by
      have h15 := congrArg (fun q => star x * q * star x) hxn
      simp only [mul_neg, neg_mul] at h15
      rwa [← mul_assoc, mul_assoc, hx1, mul_one, ← mul_assoc, hx2, one_mul] at h15
    have h16 : imQ ((ς * s) • ![1, c p.1 * p.2.re, -(c p.1 * p.2.im)]) * (w * star x) =
        -(w * star x * imQ ![ς, 0, 0]) := by
      rw [mul_assoc w, h15, mul_neg, neg_neg, ← mul_assoc, hw, mul_assoc]
    have hς2 : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
    obtain ⟨w', hw'⟩ : ∃ w', w' = w * star x := ⟨_, rfl⟩
    rw [← hw'] at h13 h14 h16 ⊢
    rw [← h13]
    have h17 := congrArg QuaternionAlgebra.re h16
    have h18 := congrArg QuaternionAlgebra.imI h16
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.re_neg, Quaternion.imI_neg, imQ_re,
      imQ_imI, imQ_imJ, imQ_imK, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] at h17 h18
    refine (h14 ?_ ?_).trans ?_
    · linear_combination -ς * h17 -
        ((1 + s) * w'.imI - s * c p.1 * (p.2.im * w'.imK - p.2.re * w'.imJ)) * hς2
    · linear_combination ς * h18 -
        ((1 + s) * w'.re + s * c p.1 * (p.2.re * w'.imK + p.2.im * w'.imJ)) * hς2
    · gcongr
      · norm_num

end

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {E : ExactField o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {ς μ l δ : ℝ} {k m : ℝ → ℝ} {f : ℂ × ℝ → Y}

/-- **The explicit section is a normal coordinate of the ray**, where the field has length one. -/
theorem ExactField.IsFlatRay.exists_normal_le {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    (hf : E.IsFlatRay ς μ l δ k m f) (hς : ς = 1 ∨ ς = -1) (hμ : 0 < μ) {r : ℝ} (hr : r ∈ Ioo 0 l)
    (hδ : 0 < δ) (hk : ∀ᶠ t in 𝓝 r, k t = 1) (hm : ContDiff ℝ 1 m) (hm0 : 0 < m r) {x : ℍ[ℝ]}
    (hx : ‖x‖ = 1) {v : ℝ → Y → Fin 3 → ℝ} {σ B : ℝ → Y → ℍ[ℝ]} (hσ : HasBoundedDerivs e σ)
    (h : ∀ᶠ p in 𝓝 ((r : ℂ), (0 : ℝ)), (∀ k, e k (f p) = E.frame k (f p)) ∧
      imQ ![ς, 0, 0] * x = -(x * imQ (direction he u (f p))) ∧ ∀ t,
        v t (f p) = (√(E.field (f p) ⬝ᵥ E.field (f p)))⁻¹ • E.field (f p) ∧
        σ t (f p) = (2 * μ / m p.1.re) • alphaPart (v t (f p)) (direction he u (f p)) x ∧
        B t (f p) = (m p.1.re / μ) • betaPart (v t (f p)) (direction he u (f p)) x) :
    ∃ C, ∀ᶠ p in 𝓝 ((r : ℂ), (0 : ℝ)), ∀ t, (σ t (f p) = 0 ↔ p.1.im = 0 ∧ p.2 = 0) ∧
      (σ t (f p) = 0 → ∀ w, (normalVector e σ t (f p) w).re = 0 ∧
        (normalVector e σ t (f p) w).imI = 0) ∧
      ‖pathDirac he u 0 σ t (f p) - (1 / 2 : ℝ) •
        (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t (f p)) * B t (f p))‖ ≤
          C * ‖σ t (f p)‖ ^ 2 ∧
      ∀ w, imQ (v t (f p)) * w = w * imQ (direction he u (f p)) →
        |‖normalVector e σ t (f p) w‖ ^ 2 - ‖w‖ ^ 2| ≤ C * ‖σ t (f p)‖ ^ 2 * ‖w‖ ^ 2 := by
  have hς2 : ς * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  have hg := hf.isFlatRegion hμ
  let G : ℝ × ℂ → ℂ × ℝ := fun q => ((q.1 + q.2.re * I) / μ, q.2.im / μ)
  set D := G ⁻¹' rayDomain l δ
  set g : ℝ × ℂ → Y := fun q => f (G q)
  set c : ℝ → ℝ := fun t => m (t / μ) / μ with hc
  have hr0 : μ * r / μ = r := mul_div_cancel_left₀ r hμ.ne'
  have hG : Continuous G := by fun_prop (disch := exact_mod_cast hμ.ne')
  have hG1 (q : ℝ × ℂ) : (G q).1.re = q.1 / μ ∧ (G q).1.im = q.2.re / μ ∧ (G q).2 = q.2.im / μ := by
    simp [G]
  have hG0 : G (μ * r, 0) = ((r : ℂ), (0 : ℝ)) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [hG1, hr0]
  have hG2 : Tendsto G (𝓝 (μ * r, 0)) (𝓝 ((r : ℂ), (0 : ℝ))) := hG0 ▸ hG.continuousAt
  have hDr : (μ * r, (0 : ℂ)) ∈ D := by
    refine .inr ?_
    rw [hG0]
    simpa [hδ] using hr
  obtain ⟨n, hn⟩ : ∃ n, n = direction he u (f (r, 0)) := ⟨_, rfl⟩
  have hxn := h.self_of_nhds.2.1
  rw [← hn] at hxn
  have h1 : ∀ᶠ q in 𝓝 ((μ * r, 0) : ℝ × ℂ), q ∈ D ∧ (∀ k, e k (g q) = E.frame k (g q)) ∧
      direction he u (g q) = n ∧ ∀ t,
      v t (g q) = (ς * invLength c q) • ![1, c q.1 * q.2.re, -(c q.1 * q.2.im)] ∧
      σ t (g q) = (2 / c q.1) • alphaPart (v t (g q)) n x ∧
      B t (g q) = c q.1 • betaPart (v t (g q)) n x := by
    have h4 : ContinuousAt (fun q : ℝ × ℂ => q.1 / μ) (μ * r, 0) := by fun_prop
    have h5 : ∀ᶠ t in 𝓝 r, k t = 1 ∧ deriv k t = 0 := by
      filter_upwards [hk, hk.eventually_nhds] with t h4 h5
      exact ⟨h4, (EventuallyEq.deriv_eq h5).trans (deriv_const _ _)⟩
    filter_upwards [hg.isOpen.mem_nhds hDr, hG2.eventually h, h4.eventually (hr0.symm ▸ h5)]
      with q h6 h7 h8
    obtain ⟨h9, h10, h11⟩ := h7
    have h12 : direction he u (g q) = n := by
      have h12 : x * imQ (direction he u (g q)) = x * imQ n := neg_injective (h10.symm.trans hxn)
      have h13 := mul_left_cancel₀ (norm_ne_zero_iff.1 (hx ▸ one_ne_zero)) h12
      ext i
      fin_cases i
      exacts [congrArg QuaternionAlgebra.imI h13, congrArg QuaternionAlgebra.imJ h13,
        congrArg QuaternionAlgebra.imK h13]
    refine ⟨h6, h9, h12, fun t => ?_⟩
    obtain ⟨h13, h14, h15⟩ := h11 t
    rw [(hG1 q).1, h12] at h14 h15
    refine ⟨?_, ?_, h15⟩
    · have h16 : E.field (g q) = ς • ![1, c q.1 * q.2.re, -(c q.1 * q.2.im)] := by
        rw [hf.field_apply _ h6, (hG1 q).1, (hG1 q).2.1, (hG1 q).2.2, h8.1, h8.2]
        congr 2
        ext i
        fin_cases i <;> simp [hc] <;> ring
      have h17 : E.field (g q) ⬝ᵥ E.field (g q) = 1 + c q.1 ^ 2 * ‖q.2‖ ^ 2 := by
        rw [h16, smul_dotProduct, dotProduct_smul, smul_smul, hς2, one_smul, Matrix.vec3_dotProduct,
          ← normSq_eq_norm_sq, normSq_apply]
        simp
        ring
      rw [h13, h17, h16, smul_smul, mul_comm ς]
      rfl
    · rw [h14, hc, div_div_eq_mul_div]
  obtain ⟨M, hM1, hM2, hM3⟩ : ∃ M, 1 ≤ M ∧ c (μ * r) < M ∧ |deriv c (μ * r)| < M :=
    ⟨max 1 (max (c (μ * r)) |deriv c (μ * r)| + 1), le_max_left _ _,
      lt_max_of_lt_right ((le_max_left _ _).trans_lt (lt_add_one _)),
      lt_max_of_lt_right ((le_max_right _ _).trans_lt (lt_add_one _))⟩
  have hcd : ContDiff ℝ 1 c := (hm.comp (contDiff_id.div_const μ)).div_const μ
  have h2 : ∀ᶠ q in 𝓝 ((μ * r, 0) : ℝ × ℂ),
      0 < c q.1 ∧ c q.1 < M ∧ |deriv c q.1| < M ∧ ‖q.2‖ < 1 := by
    have h2 : Continuous fun q : ℝ × ℂ => c q.1 := hcd.continuous.comp continuous_fst
    have h3 : Continuous fun q : ℝ × ℂ => |deriv c q.1| :=
      ((hcd.continuous_deriv le_rfl).comp continuous_fst).abs
    have h4 : 0 < c (μ * r) := by
      rw [hc]
      beta_reduce
      rw [hr0]
      exact div_pos hm0 hμ
    exact ((h2.tendsto (μ * r, 0)).eventually_const_lt h4).and <|
      ((h2.tendsto (μ * r, 0)).eventually_lt_const hM2).and <|
      ((h3.tendsto (μ * r, 0)).eventually_lt_const hM3).and <|
      (continuous_snd.norm.tendsto (μ * r, (0 : ℂ))).eventually_lt_const (by simp)
  have h3 : Tendsto (fun p : ℂ × ℝ => (μ * p.1.re, (μ * p.1.im + μ * p.2 * I : ℂ)))
      (𝓝 ((r : ℂ), (0 : ℝ))) (𝓝 (μ * r, 0)) := by
    have h3 : Continuous fun p : ℂ × ℝ => (μ * p.1.re, (μ * p.1.im + μ * p.2 * I : ℂ)) := by
      fun_prop
    simpa using h3.tendsto ((r : ℂ), (0 : ℝ))
  refine ⟨66 * M ^ 7, ?_⟩
  filter_upwards [h3.eventually (h1.eventually_nhds.and h2.eventually_nhds)] with p h4 t
  obtain ⟨q, hq⟩ : ∃ q, q = ((μ * p.1.re, μ * p.1.im + μ * p.2 * I) : ℝ × ℂ) := ⟨_, rfl⟩
  have hp : G q = p := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [hG1, hq, hμ.ne']
  have hq0 : p.1.im = 0 ∧ p.2 = 0 ↔ q.2 = 0 := by
    rw [Complex.ext_iff, hq]
    simp [hμ.ne']
  rw [← hq] at h4
  rw [hq0, ← hp]
  obtain ⟨h4, h4'⟩ := h4
  have h5 : IsFlatRegion e ![1, 0, 0] ![0, 1, 0] (interior {q | q ∈ D ∧
      (∀ k, e k (g q) = E.frame k (g q)) ∧ direction he u (g q) = n}) g :=
    have h5 := interior_subset (s := {q | q ∈ D ∧
      (∀ k, e k (g q) = E.frame k (g q)) ∧ direction he u (g q) = n})
    ⟨isOpen_interior, hg.contMDiffOn.mono fun q hq => (h5 hq).1, hg.dotProduct_line,
      hg.dotProduct_plane, hg.dotProduct_eq_zero, fun q hq x => by
        simp only [(h5 hq).2.1]
        exact hg.mfderiv_apply q (h5 hq).1 x⟩
  have h6 := h4'.self_of_nhds
  obtain ⟨-, -, h8, h9⟩ := h4.self_of_nhds
  have h10 : ∀ᶠ q in 𝓝 q, ∀ t, σ t (g q) = rayProfile c q * x := by
    filter_upwards [h4, h4'] with q h10 h11 t
    obtain ⟨h12, h13, -⟩ := h10.2.2.2 t
    rw [h13, h12, (smul_alphaPart_eq hς hxn h11.1).1]
    rfl
  have h11 := ray_le (u := u) (he := he) h5
    (mem_interior_iff_mem_nhds.2 (h4.mono fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1⟩))
    (fun q hq => (interior_subset hq).2.2) (hcd.differentiable one_ne_zero q.1).hasDerivAt h6.1 hx
    hσ h10 rfl hM1 h6.2.1.le h6.2.2.1.le h6.2.2.2.le hς hxn t
  refine ⟨h11.1, fun h => h11.2.1 (h11.1.1 h), ?_⟩
  change ‖pathDirac he u 0 σ t (g q) - (1 / 2 : ℝ) •
    (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t (g q)) * B t (g q))‖ ≤ _ ∧ ∀ w,
      imQ (v t (g q)) * w = w * imQ (direction he u (g q)) → _
  rw [(h9 t).2.2, (h9 t).1, (smul_alphaPart_eq hς hxn h6.1).2, h8]
  exact h11.2.2

end

end SeibergWitten.HeegaardPlug
