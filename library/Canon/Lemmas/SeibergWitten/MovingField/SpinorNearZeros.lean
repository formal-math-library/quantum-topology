/-
The size of solutions of the Seiberg-Witten equations where the field may vanish.
-/
import Canon.Lemmas.SeibergWitten.MovingField.FieldLength
import Canon.Lemmas.SeibergWitten.MovingField.InteriorMaximum

/-!
# The size of the spinor where the field may vanish

The square of the length of a solution is at most the length of the field, up to a constant times
`κ ^ (-1 / 3)`. This is the size of the spinor on the scale at which a solution sees a zero of its
field. Nothing but bounds for two derivatives of the field is used.

## Main results

* `SeibergWitten.MovingField.le_flatLaplacian_norm_sq`: the Laplacian of the square of the length.
* `SeibergWitten.MovingField.exists_norm_sq_le_sqrt_add`: the size of the spinor.
-/

open Complex EmbeddedContact Metric SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

variable {κ : ℝ} {U : Set (ℂ × ℂ)} {c : ℂ × ℂ → ℝ} {w α β : ℂ × ℂ → ℂ}
  {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}

/-- The pairing of the field and the square of the spinor. -/
theorem field_mul_le (x : ℝ) (z a b : ℂ) :
    x * (‖a‖ ^ 2 - ‖b‖ ^ 2) + 4 * (conj z * (conj a * b)).re ≤
      √(x ^ 2 + 4 * ‖z‖ ^ 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h1 : √(x ^ 2 + 4 * ‖z‖ ^ 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) =
      √((x ^ 2 + 4 * ‖z‖ ^ 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [h1]
  refine Real.le_sqrt_of_sq_le ?_
  simp only [Complex.sq_norm, normSq_apply, mul_re, mul_im, conj_re, conj_im]
  nlinarith [sq_nonneg (x * (a.re * b.re + a.im * b.im) * 2 -
      2 * z.re * (a.re ^ 2 + a.im ^ 2 - b.re ^ 2 - b.im ^ 2)),
    sq_nonneg (x * (a.re * b.im - a.im * b.re) * 2 -
      2 * z.im * (a.re ^ 2 + a.im ^ 2 - b.re ^ 2 - b.im ^ 2)),
    sq_nonneg (4 * z.re * (a.re * b.im - a.im * b.re) - 4 * z.im * (a.re * b.re + a.im * b.im))]

/-- The square of the length of a solution is smooth. -/
theorem contDiffAt_norm_sq_add_norm_sq (h : IsSolutionOn κ c w U A α β) (hU : IsOpen U)
    (hp : p ∈ U) : ContDiffAt ℝ ∞ (fun q => ‖α q‖ ^ 2 + ‖β q‖ ^ 2) p :=
  ((h.contDiffOn_first.contDiffAt (hU.mem_nhds hp)).norm_sq ℝ).add
    ((h.contDiffOn_second.contDiffAt (hU.mem_nhds hp)).norm_sq ℝ)

/-- **The Laplacian of the square of the length** of the spinor. -/
theorem le_flatLaplacian_norm_sq (hκ : 0 ≤ κ) (h : IsSolutionOn κ c w U A α β) (hU : IsOpen U)
    (hp : p ∈ U) : 2 * (gradientSq A α p + gradientSq A β p) + 2 * κ * (‖α p‖ ^ 2 + ‖β p‖ ^ 2) *
      (‖α p‖ ^ 2 + ‖β p‖ ^ 2 - √(c p ^ 2 + 4 * ‖w p‖ ^ 2)) ≤
        flatLaplacian (fun q => ‖α q‖ ^ 2 + ‖β q‖ ^ 2) p := by
  have hn := hU.mem_nhds hp
  have hA := h.contDiffOn_form.contDiffAt hn
  have hα := h.contDiffOn_first.contDiffAt hn
  have hβ := h.contDiffOn_second.contDiffAt hn
  have h2 {η : ℂ × ℂ → ℂ} (hη : ContDiffAt ℝ ∞ η p) : ContDiffAt ℝ 2 (fun q => ‖η q‖ ^ 2) p :=
    ContDiffAt.norm_sq ℝ (hη.of_le (WithTop.coe_le_coe.2 le_top))
  rw [flatLaplacian_add (h2 hα) (h2 hβ), flatLaplacian_norm_sq hA hα, flatLaplacian_norm_sq hA hβ,
    connectionLaplacian_fst h hU hp, connectionLaplacian_snd h hU hp]
  have h3 := mul_le_mul_of_nonneg_left (field_mul_le (c p) (w p) (α p) (β p)) hκ
  have h4 : (conj (α p) *
      (κ * ((‖α p‖ ^ 2 + ‖β p‖ ^ 2 - c p : ℝ) * α p - 2 * conj (w p) * β p))).re +
      (conj (β p) * (κ * ((‖α p‖ ^ 2 + ‖β p‖ ^ 2 + c p : ℝ) * β p - 2 * w p * α p))).re =
        κ * ((‖α p‖ ^ 2 + ‖β p‖ ^ 2) ^ 2 - (c p * (‖α p‖ ^ 2 - ‖β p‖ ^ 2) +
          4 * (conj (w p) * (conj (α p) * β p)).re)) := by
    simp only [Complex.sq_norm, normSq_apply, mul_re, mul_im, conj_re, conj_im, sub_re, sub_im,
      ofReal_re, ofReal_im, re_ofNat, im_ofNat]
    ring
  linarith

/-- **The size of the spinor** where the field may vanish. -/
theorem exists_norm_sq_le_sqrt_add (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧ ∀ κ, 1 ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {c : ℂ × ℂ → ℝ} {w α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
      {p : ℂ × ℂ}, IsOpen U → ContDiffOn ℝ 2 c U → ContDiffOn ℝ 2 w U →
      (∀ q ∈ U, ∀ n ≤ 2, ‖iteratedFDeriv ℝ n c q‖ ≤ D ∧ ‖iteratedFDeriv ℝ n w q‖ ≤ D) →
      IsSolutionOn κ c w U A α β → closedBall p r ⊆ U →
        ‖α p‖ ^ 2 + ‖β p‖ ^ 2 ≤ √(c p ^ 2 + 4 * ‖w p‖ ^ 2) + K * κ ^ (-(1 / 3) : ℝ) := by
  refine ⟨5 * |D| + 2 + 32 / r ^ 2, by positivity, fun κ hκ U c w α β A p hU hc hw hD h hp => ?_⟩
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  set ε := κ ^ (-(1 / 3) : ℝ)
  have hε : 0 < ε := Real.rpow_pos_of_pos hκ0 _
  have hκε : κ * ε ^ 3 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ0.le]
    norm_num
    rw [Real.rpow_neg_one, mul_inv_cancel₀ hκ0.ne']
  let L := 5 * |D| + 1
  have hψ {q : ℂ × ℂ} (hq : q ∈ U) : ContDiffAt ℝ 2 (fun q => ‖α q‖ ^ 2 + ‖β q‖ ^ 2) q :=
    (contDiffAt_norm_sq_add_norm_sq h hU hq).of_le (WithTop.coe_le_coe.2 le_top)
  have hN {q : ℂ × ℂ} (hq : q ∈ U) : ContDiffAt ℝ 2 (fieldLength κ c w) q :=
    contDiffAt_fieldLength hκ0 (hc.contDiffAt (hU.mem_nhds hq)) (hw.contDiffAt (hU.mem_nhds hq))
  let g (q : ℂ × ℂ) : ℝ := (‖α q‖ ^ 2 + ‖β q‖ ^ 2) + (-1 * fieldLength κ c w q + -(L * ε))
  have hg : ContDiffOn ℝ 2 g U := fun q hq => ((hψ hq).add ((contDiffAt_const.mul (hN hq)).add
    contDiffAt_const)).contDiffWithinAt
  have h1 := le_of_sq_le_flatLaplacian hU hg hr hp (l := 2 * κ) (by positivity) fun q hq hgq => by
    have hq := hp hq
    rw [flatLaplacian_add (hψ hq) ((contDiffAt_const.mul (hN hq)).add contDiffAt_const),
      flatLaplacian_add (contDiffAt_const.mul (hN hq)) contDiffAt_const,
      flatLaplacian_const_mul (hN hq), flatLaplacian_const]
    have h2 := le_flatLaplacian_norm_sq hκ0.le h hU hq
    have h3 := flatLaplacian_fieldLength_le hκ0 (hc.contDiffAt (hU.mem_nhds hq))
      (hw.contDiffAt (hU.mem_nhds hq)) (hD q hq)
    have h4 := sqrt_le_fieldLength (c := c) (w := w) (p := q) hκ0
    have h5 : 40 * D ^ 2 / fieldLength κ c w q ≤ 2 * κ * (L * ε) ^ 2 := by
      refine (div_le_div_of_nonneg_left (by positivity) hε (le_fieldLength hκ0)).trans ?_
      rw [div_le_iff₀ hε]
      have h5 : 2 * κ * (L * ε) ^ 2 * ε = 2 * L ^ 2 * (κ * ε ^ 3) := by ring
      rw [h5, hκε, ← sq_abs D]
      simp only [L]
      nlinarith [abs_nonneg D]
    have hL : 0 ≤ L * ε := by positivity
    have h6 : (g q + L * ε) ^ 2 ≤ (‖α q‖ ^ 2 + ‖β q‖ ^ 2) *
        (‖α q‖ ^ 2 + ‖β q‖ ^ 2 - √(c q ^ 2 + 4 * ‖w q‖ ^ 2)) := by
      rw [sq]
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · simp only [g]
        linarith [fieldLength_pos (c := c) (w := w) (p := q) hκ0]
      · simp only [g]
        linarith
    have h7 : 0 ≤ gradientSq A α q + gradientSq A β q := add_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * κ by positivity)
    have h9 : 0 ≤ κ * (g q * (L * ε)) := by positivity
    linarith
  have h2 := fieldLength_le (c := c) (w := w) (p := p) hκ0
  have h3 : 64 / (2 * κ * r ^ 2) ≤ 32 / r ^ 2 * ε := by
    have h3 : κ⁻¹ = ε ^ 3 := inv_eq_of_mul_eq_one_right hκε
    have h4 : 64 / (2 * κ * r ^ 2) = 32 / r ^ 2 * κ⁻¹ := by
      field_simp
      norm_num
    rw [h4, h3]
    gcongr
    exact pow_le_of_le_one hε.le (Real.rpow_le_one_of_one_le_of_nonpos hκ (by norm_num))
      (by norm_num)
  simp only [g, L] at h1
  linarith

end SeibergWitten.MovingField
