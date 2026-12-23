/-
Diffeomorphisms of the plane which commute with complex conjugation and move or resize round
discs centred on the real axis.
-/
import Canon.Lemmas.PlanarDomain.Diffeo.Scale
import Canon.Lemmas.PlanarDomain.Diffeo.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.Basic

/-!
# Diffeomorphisms of the plane commuting with conjugation

The translations and dilations of discs centred on the real axis can be chosen to commute with
complex conjugation: their steps use a radial cut-off, so that each step commutes with it.  A
dilation made in this way also preserves the rays from its centre.

## Main results

* `PlaneDiffeo.exists_isOrientedDiffeo_translate_real`: moving a disc along the real axis,
  commuting with conjugation.
* `PlaneDiffeo.exists_isOrientedDiffeo_dilation_real`: resizing a disc with real centre,
  commuting with conjugation and preserving the rays from the centre.
* `PlaneDiffeo.exists_isOrientedDiffeo_shift_real`: the shift of three discs, commuting with
  conjugation.
-/

open scoped NNReal ContDiff ComplexConjugate
open Set

noncomputable section

namespace PlaneDiffeo

/-- A smooth cut-off of the plane with a Lipschitz constant which is invariant under complex
conjugation: `1` on the closed disc of radius `r`, `0` outside the disc of radius `R`. -/
theorem exists_lipschitz_cutoff_conj {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ (χ : ℂ → ℝ) (K : ℝ≥0), ContDiff ℝ ∞ χ ∧ LipschitzWith K χ ∧
      (∀ z, ‖z‖ ≤ r → χ z = 1) ∧ (∀ z, R ≤ ‖z‖ → χ z = 0) ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      ∀ z, χ (conj z) = χ z := by
  have hd : 0 < R ^ 2 - r ^ 2 := by nlinarith
  let χ : ℂ → ℝ := fun z => Real.smoothTransition ((R ^ 2 - ‖z‖ ^ 2) / (R ^ 2 - r ^ 2))
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  have h0 : ∀ z, R ≤ ‖z‖ → χ z = 0 := fun z hz =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z]) hd.le)
  have hs : HasCompactSupport χ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) R) ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hcon
    exact hz (h0 z (not_le.1 hcon).le)
  obtain ⟨K, hK⟩ := hχ.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) hs (by simp)
  refine ⟨χ, K, hχ, hK, fun z hz => ?_, h0,
    fun z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun z => ?_⟩
  · exact Real.smoothTransition.one_of_one_le
      ((one_le_div hd).2 (by nlinarith [norm_nonneg z]))
  · simp only [χ, Complex.norm_conj]

/-- Finitely many small translation steps along the real axis, with a cut-off invariant under
conjugation, commute with conjugation. -/
theorem exists_isOrientedDiffeo_steps_real {χ : ℂ → ℝ} {K : ℝ≥0} {r R : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hK : LipschitzWith K χ) (h1 : ∀ z, ‖z‖ ≤ r → χ z = 1) (h0 : ∀ z, R ≤ ‖z‖ → χ z = 0)
    (hc : ∀ z, χ (conj z) = χ z) (w : ℝ) (hw : K * ‖(w : ℂ)‖₊ < 1) (n : ℕ) (a : ℝ) :
    ∃ F : ℂ ≃ₜ ℂ, IsOrientedDiffeo F ∧
      (∀ z, dist z (a : ℂ) ≤ r → F z = z + n • (w : ℂ)) ∧
      (∀ z, (∀ k : ℕ, k < n → R ≤ dist z ((a : ℂ) + k • (w : ℂ))) → F z = z) ∧
      ∀ z, F (conj z) = conj (F z) := by
  induction n generalizing a with
  | zero =>
    exact ⟨Homeomorph.refl ℂ, IsOrientedDiffeo.refl, fun z _ => by simp, fun z _ => rfl,
      fun z => rfl⟩
  | succ n ih =>
    obtain ⟨S, hS, hSz⟩ := exists_isOrientedDiffeo_step hχ hK (a : ℂ) (w : ℂ) hw
    obtain ⟨F, hF, hF1, hF0, hFc⟩ := ih (a + w)
    push_cast at hF1 hF0
    refine ⟨S.trans F, hS.trans hF, fun z hz => ?_, fun z hz => ?_, fun z => ?_⟩
    · have e1 : S z = z + (w : ℂ) := by
        rw [hSz, h1 (z - a) (by rwa [← dist_eq_norm]), one_smul]
      have e2 : dist (z + (w : ℂ)) ((a : ℂ) + w) ≤ r := by rwa [dist_add_right]
      rw [Homeomorph.trans_apply, e1, hF1 _ e2, succ_nsmul, add_assoc, add_comm (w : ℂ)]
    · have e1 : S z = z := by
        have := hz 0 (Nat.succ_pos n)
        rw [zero_smul, add_zero] at this
        rw [hSz, h0 (z - a) (by rwa [← dist_eq_norm]), zero_smul, add_zero]
      rw [Homeomorph.trans_apply, e1]
      refine hF0 z fun k hk => ?_
      have := hz (k + 1) (Nat.succ_lt_succ hk)
      rwa [succ_nsmul, add_comm (k • (w : ℂ)) (w : ℂ), ← add_assoc] at this
    · have e : S (conj z) = conj (S z) := by
        rw [hSz, hSz, show conj z - (a : ℂ) = conj (z - a) by simp, hc]
        simp
      rw [Homeomorph.trans_apply, e, hFc, Homeomorph.trans_apply]

/-- **Moving a disc along the real axis, commuting with conjugation.**  For real `a`, `v` and
`0 < r < R` there is an orientation-preserving diffeomorphism of the plane commuting with
conjugation which is the translation by `v` on the closed disc of radius `r` about `a` and the
identity at every point at distance at least `R` from the segment from `a` to `a + v`. -/
theorem exists_isOrientedDiffeo_translate_real (a v : ℝ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ F : ℂ ≃ₜ ℂ, IsOrientedDiffeo F ∧ (∀ z, ‖z - (a : ℂ)‖ ≤ r → F z = z + (v : ℂ)) ∧
      (∀ z, (∀ t ∈ Icc (0 : ℝ) 1, R ≤ dist z ((a + t * v : ℝ) : ℂ)) → F z = z) ∧
      ∀ z, F (conj z) = conj (F z) := by
  obtain ⟨χ, K, hχ, hK, h1, h0, -, hc⟩ := exists_lipschitz_cutoff_conj hr hrR
  obtain ⟨n, hn⟩ := exists_nat_gt ((K : ℝ) * |v|)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hKw : K * ‖((v / n : ℝ) : ℂ)‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnnorm, NNReal.coe_one, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_pos hn0, ← mul_div_assoc, div_lt_one hn0]
    exact hn
  obtain ⟨F, hF, hF1, hF0, hFc⟩ :=
    exists_isOrientedDiffeo_steps_real hχ hK h1 h0 hc (v / n) hKw n a
  have hnw : n • ((v / n : ℝ) : ℂ) = (v : ℂ) := by
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; simp at hn0)
    rw [nsmul_eq_mul]
    push_cast
    field_simp
  refine ⟨F, hF, fun z hz => by rw [hF1 z (by rwa [dist_eq_norm]), hnw],
    fun z hz => hF0 z fun k hk => ?_, hFc⟩
  have hk1 : ((k : ℝ) / n) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn0).mpr (by exact_mod_cast hk.le)⟩
  have e : (a : ℂ) + k • ((v / n : ℝ) : ℂ) = ((a + (k : ℝ) / n * v : ℝ) : ℂ) := by
    rw [nsmul_eq_mul]
    push_cast
    ring
  rw [e]
  exact hz _ hk1

/-- Finitely many small dilation steps about a real centre, with a cut-off invariant under
conjugation, commute with conjugation and preserve the rays from the centre. -/
theorem exists_isOrientedDiffeo_dilationSteps_real {χ : ℂ → ℝ} {K : ℝ≥0} {r R : ℝ} (hR : 0 ≤ R)
    (hχ : ContDiff ℝ ∞ χ) (hK : LipschitzWith K χ) (h1 : ∀ z, ‖z‖ ≤ r → χ z = 1)
    (h0 : ∀ z, R ≤ ‖z‖ → χ z = 0) (hb : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hc : ∀ z, χ (conj z) = χ z) (a : ℝ) {t : ℝ} (ht : |t| * (1 + K * R) < 1) (n : ℕ) :
    ∃ F : ℂ ≃ₜ ℂ, IsOrientedDiffeo F ∧
      (∀ (ρ : ℝ) (z : ℂ), (∀ k : ℕ, k < n → (1 + t) ^ k * ρ ≤ r) → dist z (a : ℂ) ≤ ρ →
        F z = a + (1 + t) ^ n • (z - a)) ∧
      (∀ z, R ≤ dist z (a : ℂ) → F z = z) ∧ (∀ z, F (conj z) = conj (F z)) ∧
      ∀ z, ∃ μ : ℝ, 0 < μ ∧ F z - a = μ • (z - a) := by
  have habs : |t| < 1 := lt_of_le_of_lt
    (le_mul_of_one_le_right (abs_nonneg t) (le_add_of_nonneg_right (by positivity))) ht
  have ht' : 0 ≤ 1 + t := by linarith [(abs_lt.1 habs).1]
  induction n with
  | zero =>
    exact ⟨Homeomorph.refl ℂ, IsOrientedDiffeo.refl, fun ρ z _ _ => by simp, fun z _ => rfl,
      fun z => rfl, fun z => ⟨1, one_pos, by simp⟩⟩
  | succ n ih =>
    obtain ⟨S, hS, hSz⟩ := exists_isOrientedDiffeo_dilationStep hR hχ hK h0 hb (a : ℂ) ht
    obtain ⟨F, hF, hF1, hF0, hFc, hFr⟩ := ih
    refine ⟨F.trans S, hF.trans hS, fun ρ z hρ hz => ?_, fun z hz => ?_, fun z => ?_,
      fun z => ?_⟩
    · have e1 : F z = a + (1 + t) ^ n • (z - a) :=
        hF1 ρ z (fun k hk => hρ k (Nat.lt_succ_of_lt hk)) hz
      have e2 : ‖(1 + t) ^ n • (z - (a : ℂ))‖ ≤ r := by
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht' n)]
        refine le_trans ?_ (hρ n (Nat.lt_succ_self n))
        exact mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) (pow_nonneg ht' n)
      rw [Homeomorph.trans_apply, e1, hSz, add_sub_cancel_left, h1 _ e2, one_smul, pow_succ,
        add_assoc, smul_smul, ← add_smul]
      congr 2
      ring
    · rw [Homeomorph.trans_apply, hF0 z hz, hSz, h0 (z - a) (by rwa [← dist_eq_norm]), zero_smul,
        smul_zero, add_zero]
    · rw [Homeomorph.trans_apply, hFc, hSz, Homeomorph.trans_apply, hSz,
        show conj (F z) - (a : ℂ) = conj (F z - a) by simp, hc]
      simp [Complex.real_smul]
    · obtain ⟨μ, hμ, e⟩ := hFr z
      have hpos : 0 < 1 + t * χ (F z - a) := by
        have h2 := hb (F z - a)
        rcases lt_or_eq_of_le h2.2 with h | h
        · nlinarith [mul_nonneg h2.1 ht']
        · rw [h]
          linarith [(abs_lt.1 habs).1]
      refine ⟨(1 + t * χ (F z - a)) * μ, mul_pos hpos hμ, ?_⟩
      rw [Homeomorph.trans_apply, hSz, mul_smul, ← e, add_smul, one_smul, mul_smul]
      abel

/-- **Resizing a disc with real centre, commuting with conjugation.**  For `c > 0` and
`0 < ρ < R` with `c * ρ < R` there is an orientation-preserving diffeomorphism of the plane
which is the dilation `z ↦ a + c • (z - a)` on the closed disc of radius `ρ` about the real
point `a`, the identity outside the disc of radius `R`, commutes with conjugation and preserves
the rays from `a`. -/
theorem exists_isOrientedDiffeo_dilation_real (a : ℝ) {c ρ R : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hρR : ρ < R) (hcρ : c * ρ < R) :
    ∃ F : ℂ ≃ₜ ℂ, IsOrientedDiffeo F ∧ (∀ z, ‖z - (a : ℂ)‖ ≤ ρ → F z = a + c • (z - (a : ℂ))) ∧
      (∀ z, R ≤ ‖z - (a : ℂ)‖ → F z = z) ∧ (∀ z, F (conj z) = conj (F z)) ∧
      ∀ z, ∃ μ : ℝ, 0 < μ ∧ F z - a = μ • (z - a) := by
  have hr0 : 0 < max ρ (c * ρ) := lt_max_of_lt_left hρ
  have hrR : max ρ (c * ρ) < R := max_lt hρR hcρ
  have hR : 0 ≤ R := (hρ.trans hρR).le
  obtain ⟨χ, K, hχ, hK, h1, h0, hb, hχc⟩ := exists_lipschitz_cutoff_conj hr0 hrR
  have hL : 0 < 1 + (K : ℝ) * R := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * |Real.log c| * (1 + K * R) + |Real.log c|)
  have hlog : 0 ≤ |Real.log c| := abs_nonneg _
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hn1 : |Real.log c| < n := by nlinarith
  set x : ℝ := Real.log c / n with hx
  have hxabs : |x| = |Real.log c| / n := by rw [hx, abs_div, abs_of_pos hn0]
  have ht : |Real.exp x - 1| ≤ 2 * |x| :=
    Real.abs_exp_sub_one_le (by rw [hxabs, div_le_one hn0]; exact hn1.le)
  have htL : |Real.exp x - 1| * (1 + K * R) < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht hL.le) ?_
    rw [hxabs, show 2 * (|Real.log c| / n) * (1 + K * R) =
      (2 * |Real.log c| * (1 + K * R)) / n by ring, div_lt_one hn0]
    linarith
  have hpowk : ∀ k : ℕ, (1 + (Real.exp x - 1)) ^ k = Real.exp (k * x) := by
    intro k
    rw [add_sub_cancel, ← Real.exp_nat_mul]
  have hpow : (1 + (Real.exp x - 1)) ^ n = c := by
    rw [hpowk, hx, mul_div_cancel₀ _ hn0.ne', Real.exp_log hc]
  obtain ⟨F, hF, hF1, hF0, hFc, hFr⟩ :=
    exists_isOrientedDiffeo_dilationSteps_real hR hχ hK h1 h0 hb hχc a htL n
  refine ⟨F, hF, fun z hz => ?_, fun z hz => hF0 z (by rwa [dist_eq_norm]), hFc, hFr⟩
  rw [hF1 ρ z ?_ (by rwa [dist_eq_norm]), hpow]
  intro k hk
  rw [hpowk]
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk.le
  have hcn : Real.exp (n * x) = c := by rw [hx, mul_div_cancel₀ _ hn0.ne', Real.exp_log hc]
  rcases le_total 0 x with h | h
  · have h1' := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hkn h)
    rw [hcn] at h1'
    exact le_trans (mul_le_mul_of_nonneg_right h1' hρ.le) (le_max_right _ _)
  · have h1' : Real.exp (k * x) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) h)
    exact le_trans (by nlinarith) (le_max_left _ _)

/-- **Shifting three discs, commuting with conjugation.**  The map of
`PlaneDiffeo.exists_isOrientedDiffeo_shift` can be chosen to commute with conjugation. -/
theorem exists_isOrientedDiffeo_shift_real :
    ∃ F : ℂ ≃ₜ ℂ, IsOrientedDiffeo F ∧ (∀ z : ℂ, ‖z - (-13 / 48)‖ ≤ 1 / 96 → F z = z + 1 / 48) ∧
      (∀ z : ℂ, ‖z - (-11 / 48)‖ ≤ 1 / 96 → F z = z + 11 / 24) ∧
      (∀ z : ℂ, ‖z - 1 / 4‖ ≤ 1 / 96 → F z = z + 1 / 48) ∧
      (∀ z : ℂ, 1 / 2 ≤ ‖z‖ → F z = z) ∧ ∀ z : ℂ, F (conj z) = conj (F z) := by
  obtain ⟨F₁, h₁, h₁t, h₁i, h₁c⟩ := exists_isOrientedDiffeo_translate_real (1 / 4) (1 / 48)
    (r := 1 / 96) (R := 1 / 64) (by norm_num) (by norm_num)
  obtain ⟨F₂, h₂, h₂t, h₂i, h₂c⟩ := exists_isOrientedDiffeo_translate_real (-11 / 48) (11 / 24)
    (r := 1 / 96) (R := 1 / 64) (by norm_num) (by norm_num)
  obtain ⟨F₃, h₃, h₃t, h₃i, h₃c⟩ := exists_isOrientedDiffeo_translate_real (-13 / 48) (1 / 48)
    (r := 1 / 96) (R := 1 / 64) (by norm_num) (by norm_num)
  push_cast at h₁t h₂t h₃t
  have hre : ∀ (z c : ℂ) (ρ : ℝ), ‖z - c‖ ≤ ρ → c.re - ρ ≤ z.re ∧ z.re ≤ c.re + ρ :=
    fun z c ρ hz => by
      have h := abs_le.1 ((Complex.abs_re_le_norm (z - c)).trans hz)
      rw [Complex.sub_re] at h
      constructor <;> linarith [h.1, h.2]
  -- a point off the real interval swept by a move is fixed by it
  have hleft : ∀ (z : ℂ) (a v : ℝ), z.re + 1 / 64 ≤ min a (a + v) →
      ∀ t ∈ Icc (0 : ℝ) 1, 1 / 64 ≤ dist z ((a + t * v : ℝ) : ℂ) := fun z a v h t ht => by
    refine le_dist_of_le_abs_re ?_
    rw [Complex.ofReal_re, le_abs]
    right
    have := le_min_iff.1 h
    nlinarith [ht.1, ht.2]
  have hright : ∀ (z : ℂ) (a v : ℝ), max a (a + v) + 1 / 64 ≤ z.re →
      ∀ t ∈ Icc (0 : ℝ) 1, 1 / 64 ≤ dist z ((a + t * v : ℝ) : ℂ) := fun z a v h t ht => by
    refine le_dist_of_le_abs_re ?_
    rw [Complex.ofReal_re, le_abs]
    left
    have := max_le_iff.1 (show max a (a + v) ≤ z.re - 1 / 64 by linarith)
    nlinarith [ht.1, ht.2]
  have hfar : ∀ (z : ℂ) (a v : ℝ), 1 / 64 + max |a| |a + v| ≤ ‖z‖ →
      ∀ t ∈ Icc (0 : ℝ) 1, 1 / 64 ≤ dist z ((a + t * v : ℝ) : ℂ) := fun z a v h t ht => by
    refine le_dist_of_norm (x := max |a| |a + v|) (y := 0) (by linarith) ?_ (by simp)
    rw [Complex.ofReal_re, abs_le]
    have h1 := abs_le.1 (le_max_left |a| |a + v|)
    have h2 := abs_le.1 (le_max_right |a| |a + v|)
    constructor <;> nlinarith [ht.1, ht.2]
  refine ⟨F₁.trans (F₂.trans F₃), h₁.trans (h₂.trans h₃), ?_, ?_, ?_, ?_, fun z => ?_⟩
  · intro z hz'
    have hb := hre z _ _ hz'
    norm_num at hb
    change F₃ (F₂ (F₁ z)) = _
    rw [h₁i z (hleft z _ _ (by norm_num; linarith [hb.2])),
      h₂i z (hleft z _ _ (by norm_num; linarith [hb.2])), h₃t z hz']
  · intro z hz'
    have hb := hre z _ _ hz'
    norm_num at hb
    change F₃ (F₂ (F₁ z)) = _
    rw [h₁i z (hleft z _ _ (by norm_num; linarith [hb.2])), h₂t z hz',
      h₃i _ (hright _ _ _ (by simp only [Complex.add_re]; norm_num; linarith [hb.1]))]
  · intro z hz
    have hb := hre z _ _ hz
    norm_num at hb
    change F₃ (F₂ (F₁ z)) = _
    rw [h₁t z hz, h₂i _ (hright _ _ _ (by simp only [Complex.add_re]; norm_num; linarith [hb.1])),
      h₃i _ (hright _ _ _ (by simp only [Complex.add_re]; norm_num; linarith [hb.1]))]
  · intro z hz
    change F₃ (F₂ (F₁ z)) = _
    rw [h₁i z (hfar z _ _ (by norm_num; linarith)), h₂i z (hfar z _ _ (by norm_num; linarith)),
      h₃i z (hfar z _ _ (by norm_num; linarith))]
  · change F₃ (F₂ (F₁ (conj z))) = conj (F₃ (F₂ (F₁ z)))
    rw [h₁c, h₂c, h₃c]

end PlaneDiffeo
