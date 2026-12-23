/-
Products of sections of the two line bundles of spinors.
-/
import Canon.Lemmas.EmbeddedContact.Index.OrderHomotopy
import Canon.Lemmas.EmbeddedContact.Index.ZeroOrder
import Canon.Lemmas.EmbeddedContact.ManyValued.Transfer
import Canon.Lemmas.SeibergWitten.LargeField.Holomorphic
import Canon.Lemmas.SeibergWitten.SpinorFlow.UnitSpinors
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.SpinorFlow.LinePairing.Basic
import Canon.Lemmas.SeibergWitten.SpinorFlow.SpinorLines.Basic

/-!
# Products of spinors of the two lines

Let `v` and `n` be unit vectors. If `v b = -b n` and `v a = a n`, then the product of `b` with the
conjugate of `a` is an imaginary quaternion orthogonal to `v`; it is complex linear in `b` and
conjugate linear in `a`. So the order of a product of two such sections is a difference.

## Main definitions

* `SeibergWitten.SpinorFlow.lineDist`: the distance between the lines over two points.

## Main results

* `SeibergWitten.SpinorFlow.hasOrder_mul_star`: the order of the product of two sections.
-/

open Complex Filter Set Topology
open BorderedFloer.Strips.Adjunction (HasOrder)
open EmbeddedContact (det_eq_re_im)
open SeibergWitten.LargeField (alphaPart betaPart star_imQ)
open scoped ComplexConjugate Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {v n v' n' : Fin 3 → ℝ} {φ ψ a b : ℍ[ℝ]}

theorem norm_imQ_eq_one (hn : n ⬝ᵥ n = 1) : ‖imQ n‖ = 1 :=
  have h : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  by simpa [spinorSMul] using Cylinder.norm_spinorSMul_eq h I 1

/-- The change of `v a n` with the lines. -/
theorem norm_imQ_mul_mul_imQ_sub_le (hv : v ⬝ᵥ v = 1) (hn' : n' ⬝ᵥ n' = 1) (a : ℍ[ℝ]) :
    ‖imQ v' * a * imQ n' - imQ v * a * imQ n‖ ≤
      (‖imQ v - imQ v'‖ + ‖imQ n - imQ n'‖) * ‖a‖ := by
  have h1 : imQ v' * a * imQ n' - imQ v * a * imQ n =
      (imQ v' - imQ v) * a * imQ n' + imQ v * a * (imQ n' - imQ n) := by noncomm_ring
  rw [h1]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_imQ_eq_one hv, norm_imQ_eq_one hn',
    norm_sub_rev, norm_sub_rev (imQ n')]
  ring

/-- A spinor of the line `v a = a n` is nearly in nearby lines. -/
theorem norm_betaPart_le (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (hn' : n' ⬝ᵥ n' = 1)
    (ha : imQ v * a = a * imQ n) :
    ‖betaPart v' n' a‖ ≤ (‖imQ v - imQ v'‖ + ‖imQ n - imQ n'‖) / 2 * ‖a‖ := by
  have h1 : a = -(imQ v * a * imQ n) := by
    rw [ha, mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one, neg_neg]
  have h2 : betaPart v' n' a = (1 / 2 : ℝ) • (imQ v' * a * imQ n' - imQ v * a * imQ n) := by
    rw [betaPart, sub_eq_neg_add, ← h1]
  rw [h2, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [norm_imQ_mul_mul_imQ_sub_le (v' := v') (n := n) hv hn' a]

/-- A spinor of the line `v b = -b n` is nearly in nearby lines. -/
theorem norm_alphaPart_le (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (hn' : n' ⬝ᵥ n' = 1)
    (hb : imQ v * b = -(b * imQ n)) :
    ‖alphaPart v' n' b‖ ≤ (‖imQ v - imQ v'‖ + ‖imQ n - imQ n'‖) / 2 * ‖b‖ := by
  have h1 : b = imQ v * b * imQ n := by
    rw [hb, neg_mul, mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one, neg_neg]
  have h2 : alphaPart v' n' b = (-(1 / 2) : ℝ) • (imQ v' * b * imQ n' - imQ v * b * imQ n) := by
    rw [alphaPart, ← h1, neg_smul, ← smul_neg, neg_sub]
  rw [h2, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num)]
  linarith [norm_imQ_mul_mul_imQ_sub_le (v' := v') (n := n) hv hn' b]

/-- The product of multiples. -/
theorem spinorSMul_mul_star_spinorSMul (hn : n ⬝ᵥ n = 1) (hψ : imQ v * ψ = -(ψ * imQ n))
    (z w : ℂ) : spinorSMul n z ψ * star (spinorSMul n w φ) =
      (z * conj w).re • (ψ * star φ) + (z * conj w).im • (imQ v * (ψ * star φ)) := by
  have h1 : imQ v * (ψ * star φ) = -(ψ * imQ n * star φ) := by rw [← mul_assoc, hψ, neg_mul]
  have h2 : ψ * imQ n * (imQ n * star φ) = -(ψ * star φ) := by
    rw [mul_assoc, ← mul_assoc (imQ n), imQ_mul_self_of_dotProduct_self hn, neg_one_mul, mul_neg]
  have h3 : ψ * (imQ n * star φ) = ψ * imQ n * star φ := by rw [mul_assoc]
  rw [h1, spinorSMul_eq_sub, spinorSMul_eq_sub, star_sub,
    Quaternion.star_smul, Quaternion.star_smul, star_mul, star_imQ]
  simp only [neg_mul, sub_mul, mul_sub, smul_mul_smul_comm, mul_neg, h2, h3,
    mul_re, mul_im, conj_re, conj_im]
  module

/-- The product of spinors of one line commutes with `v`. -/
theorem imQ_mul_mul_star_comm (hψ : imQ v * ψ = -(ψ * imQ n)) (hb : imQ v * b = -(b * imQ n)) :
    imQ v * (ψ * star b) = ψ * star b * imQ v := by
  have h1 : star b * imQ v = -(imQ n * star b) := by
    have h2 := congrArg star hb
    rw [star_mul, star_neg, star_mul, star_imQ, star_imQ, mul_neg, neg_mul, neg_neg] at h2
    rw [← h2, neg_neg]
  rw [mul_assoc, h1, ← mul_assoc, hψ, neg_mul, mul_neg, mul_assoc]

/-- The product of spinors of the two lines is orthogonal to `v`. -/
theorem imQ_mul_mul_star_neg (hψ : imQ v * ψ = -(ψ * imQ n)) (hφ : imQ v * φ = φ * imQ n) :
    imQ v * (ψ * star φ) = -(ψ * star φ * imQ v) := by
  have h1 : star φ * imQ v = imQ n * star φ := by
    have h2 := congrArg star hφ
    rwa [star_mul, star_mul, star_imQ, star_imQ, mul_neg, neg_mul, neg_inj] at h2
  rw [mul_assoc, h1, ← mul_assoc, hψ, neg_mul, mul_assoc]

/-- A linear map of the product of spinors in nearby lines. -/
theorem norm_apply_mul_star_sub_le {Φ Φ' : ℍ[ℝ] →L[ℝ] ℂ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    (hv' : v' ⬝ᵥ v' = 1) (hn' : n' ⬝ᵥ n' = 1) (hΦ1 : Φ' 1 = 0) (hΦv : Φ' (imQ v') = 0)
    (hφ : imQ v' * φ = φ * imQ n') (hψ : imQ v' * ψ = -(ψ * imQ n')) (h1 : ‖φ‖ = 1) (h2 : ‖ψ‖ = 1)
    (hb : imQ v * b = -(b * imQ n)) {δ C : ℝ}
    (hδ : (‖imQ v - imQ v'‖ + ‖imQ n - imQ n'‖) / 2 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hC : ‖a‖ ≤ C * ‖spinorInner n' a φ‖) :
    ‖Φ (b * star a) - ((spinorInner n' b ψ * conj (spinorInner n' a φ)).re • Φ' (ψ * star φ) +
      (spinorInner n' b ψ * conj (spinorInner n' a φ)).im • Φ' (imQ v' * (ψ * star φ)))‖ ≤
        (‖Φ - Φ'‖ + ‖Φ'‖ * δ) * (2 * C) * ‖spinorInner n' b ψ * conj (spinorInner n' a φ)‖ := by
  set A := spinorInner n' a φ
  set B := spinorInner n' b ψ
  have h7 : spinorSMul n' B ψ = betaPart v' n' b :=
    spinorSMul_spinorInner_eq_betaPart hv' hn' hψ h2 _
  have h8 : spinorSMul n' A φ = alphaPart v' n' a :=
    spinorSMul_spinorInner_eq_alphaPart hv' hn' hφ h1 _
  -- the value in the limit
  have h9 : Φ' (spinorSMul n' B ψ * star a) = (B * conj A).re • Φ' (ψ * star φ) +
      (B * conj A).im • Φ' (imQ v' * (ψ * star φ)) := by
    have h10 : Φ' (betaPart v' n' b * star (betaPart v' n' a)) = 0 := by
      have h11 := imQ_mul_mul_star_comm (LargeField.imQ_mul_betaPart (φ := b) hv' hn')
        (LargeField.imQ_mul_betaPart (φ := a) hv' hn')
      rw [LargeField.eq_of_mul_imQ_comm hv' h11, map_add, map_smul, hΦv, smul_zero, add_zero,
        ← mul_one ((_ : ℝ) : ℍ[ℝ]), Quaternion.coe_mul_eq_smul, map_smul, hΦ1, smul_zero]
    rw [← LargeField.alphaPart_add_betaPart v' n' a, star_add, mul_add, map_add, h7,
      h10, add_zero, ← h7, ← h8, spinorSMul_mul_star_spinorSMul hn' hψ, map_add, map_smul, map_smul]
  have h10 : b - spinorSMul n' B ψ = alphaPart v' n' b := by
    rw [h7, sub_eq_iff_eq_add, LargeField.alphaPart_add_betaPart]
  have h11 : ‖b - spinorSMul n' B ψ‖ ≤ δ * ‖b‖ := h10 ▸ (norm_alphaPart_le hv hn hn' hb).trans
    (mul_le_mul_of_nonneg_right hδ (norm_nonneg b))
  have h12 : ‖spinorSMul n' B ψ‖ = ‖B‖ := by
    rw [Cylinder.norm_spinorSMul_eq (by simpa [dotProduct, Fin.sum_univ_three, sq] using hn'), h2,
      mul_one]
  have h13 : ‖b‖ ≤ 2 * ‖B‖ := by
    have h14 := norm_sub_norm_le b (spinorSMul n' B ψ)
    nlinarith [norm_nonneg b]
  have h16 : 0 ≤ δ := le_trans (by positivity) hδ
  rw [← h9, show Φ (b * star a) - Φ' (spinorSMul n' B ψ * star a) =
    (Φ - Φ') (b * star a) + Φ' ((b - spinorSMul n' B ψ) * star a) by
      rw [sub_mul, map_sub, sub_apply]; ring]
  calc ‖(Φ - Φ') (b * star a) + Φ' ((b - spinorSMul n' B ψ) * star a)‖
      ≤ ‖Φ - Φ'‖ * (‖b‖ * ‖a‖) + ‖Φ'‖ * (δ * ‖b‖ * ‖a‖) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine ((Φ - Φ').le_opNorm _).trans_eq ?_
          rw [norm_mul, norm_star]
        · refine (Φ'.le_opNorm _).trans ?_
          rw [norm_mul, norm_star]
          gcongr
    _ = (‖Φ - Φ'‖ + ‖Φ'‖ * δ) * (‖b‖ * ‖a‖) := by ring
    _ ≤ (‖Φ - Φ'‖ + ‖Φ'‖ * δ) * (2 * ‖B‖ * (C * ‖A‖)) := by gcongr
    _ = (‖Φ - Φ'‖ + ‖Φ'‖ * δ) * (2 * C) * ‖B * conj A‖ := by
        rw [norm_mul, RCLike.norm_conj]
        ring

/-- **The order of the product** of two sections is the difference of their orders. -/
theorem hasOrder_mul_star {ζ₀ : ℂ} {Φ : ℂ → ℍ[ℝ] →L[ℝ] ℂ} {v n : ℂ → Fin 3 → ℝ}
    (hΦ : Tendsto (fun ζ => ‖Φ ζ - Φ ζ₀‖) (𝓝 ζ₀) (𝓝 0)) (hv : ContinuousAt v ζ₀)
    (hn : ContinuousAt n ζ₀)
    (hv1 : ∀ ζ, v ζ ⬝ᵥ v ζ = 1) (hn1 : ∀ ζ, n ζ ⬝ᵥ n ζ = 1) (hΦ1 : Φ ζ₀ 1 = 0)
    (hΦv : Φ ζ₀ (imQ (v ζ₀)) = 0) (hpos : ∀ X : ℍ[ℝ], X ≠ 0 →
      imQ (v ζ₀) * X = -(X * imQ (v ζ₀)) → 0 < (conj (Φ ζ₀ X) * Φ ζ₀ (imQ (v ζ₀) * X)).im)
    (hφ : imQ (v ζ₀) * φ = φ * imQ (n ζ₀)) (hψ : imQ (v ζ₀) * ψ = -(ψ * imQ (n ζ₀)))
    (h1 : ‖φ‖ = 1) (h2 : ‖ψ‖ = 1) {a b : ℂ → ℍ[ℝ]}
    (hb : ∀ᶠ ζ in 𝓝[≠] ζ₀, imQ (v ζ) * b ζ = -(b ζ * imQ (n ζ))) {k m : ℤ}
    (hB : HasOrder (fun ζ => spinorInner (n ζ₀) (b ζ) ψ) ζ₀ k)
    (hA : HasOrder (fun ζ => spinorInner (n ζ₀) (a ζ) φ) ζ₀ m) {C : ℝ}
    (hC : ∀ᶠ ζ in 𝓝[≠] ζ₀, ‖a ζ‖ ≤ C * ‖spinorInner (n ζ₀) (a ζ) φ‖)
    (hF : ∀ᶠ ζ in 𝓝[≠] ζ₀, ContinuousAt (fun ζ => Φ ζ (b ζ * star (a ζ))) ζ) :
    HasOrder (fun ζ => Φ ζ (b ζ * star (a ζ))) ζ₀ (k - m) := by
  let X : ℍ[ℝ] := ψ * star φ
  let M : ℂ →L[ℝ] ℂ :=
    reCLM.smulRight (Φ ζ₀ X) + imCLM.smulRight (Φ ζ₀ (imQ (v ζ₀) * X))
  have hX : X ≠ 0 := by
    rw [← norm_pos_iff, norm_mul, norm_star, h1, h2]
    norm_num
  have hM : 0 < M.det := by
    refine (hpos X hX (imQ_mul_mul_star_neg hψ hφ)).trans_eq ?_
    rw [det_eq_re_im]
    simp [M]
    ring
  rw [sub_eq_add_neg]
  refine (hB.mul (EmbeddedContact.hasOrder_conj hA)).of_norm_sub_le hM hF fun ε hε => ?_
  let δ (ζ : ℂ) : ℝ := (‖imQ (v ζ) - imQ (v ζ₀)‖ + ‖imQ (n ζ) - imQ (n ζ₀)‖) / 2
  have hδ : Tendsto δ (𝓝 ζ₀) (𝓝 0) := by
    have h3 : ContinuousAt δ ζ₀ :=
      ((((continuous_imQ.continuousAt.comp hv).sub continuousAt_const).norm.add
        ((continuous_imQ.continuousAt.comp hn).sub continuousAt_const).norm).div_const 2)
    simpa [δ] using h3.tendsto
  have hη : Tendsto (fun ζ => (‖Φ ζ - Φ ζ₀‖ + ‖Φ ζ₀‖ * δ ζ) * (2 * C)) (𝓝 ζ₀) (𝓝 0) := by
    simpa using (hΦ.add (hδ.const_mul ‖Φ ζ₀‖)).mul_const (2 * C)
  filter_upwards [nhdsWithin_le_nhds (hδ.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)),
    nhdsWithin_le_nhds (hη.eventually_le_const hε), hb, hC] with ζ h3 h4 h5 h6
  exact (norm_apply_mul_star_sub_le (hv1 ζ) (hn1 ζ) (hv1 ζ₀) (hn1 ζ₀) hΦ1 hΦv hφ hψ h1 h2 h5 le_rfl
    h3 h6).trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))

/-- The distance between the values of the vectors `v` and `n` at two points. -/
def lineDist {Y : Type*} (v n : Y → Fin 3 → ℝ) (y y' : Y) : ℝ :=
  ‖imQ (v y) - imQ (v y')‖ + ‖imQ (n y) - imQ (n y')‖

theorem continuous_lineDist {Y : Type*} [TopologicalSpace Y] {v n : Y → Fin 3 → ℝ}
    (hv : Continuous v) (hn : Continuous n) :
    Continuous fun q : Y × Y => lineDist v n q.1 q.2 := by
  have h1 := continuous_imQ.comp hv
  have h2 := continuous_imQ.comp hn
  exact ((h1.comp continuous_fst).sub (h1.comp continuous_snd)).norm.add
    ((h2.comp continuous_fst).sub (h2.comp continuous_snd)).norm

end SeibergWitten.SpinorFlow
