/-
The complex structure given by a large field and a basis for it.
-/
import Canon.Lemmas.SeibergWitten.MovingField.FieldCurvature
import Canon.Lemmas.SeibergWitten.MovingField.Torsion
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The complex structure given by a field

A field without zeros on `ℂ × ℂ` gives a complex structure at each point. Where the field is near
the first factor, the structure is near multiplication by `i`. If the derivatives of the field are
bounded, then the structure and the basis given by the field change slowly with the point.

## Main results

* `SeibergWitten.MovingField.exists_isNearlyStandard`: **the structure** is nearly standard.
* `SeibergWitten.MovingField.exists_norm_fieldFrame_sub_le`: **the basis** is bounded and changes
  slowly with the point.
-/

open Complex EmbeddedContact Metric Set
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

/-- Functions of a vacuum are Lipschitz. -/
private theorem exists_norm_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℂ × ℂ → E} (hψ : ContDiffOn ℝ ∞ ψ {0}ᶜ) (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 1 ≤ C ∧
      ∀ {U : Set (ℂ × ℂ)} {s t : ℂ × ℂ → ℂ}, IsVacuumOn D U s t → ∀ p, closedBall p r ⊆ U →
        ∀ q ∈ U, ‖ψ (s p, t p)‖ ≤ C ∧ ‖ψ (s p, t p) - ψ (s q, t q)‖ ≤ C * ‖p - q‖ := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le hψ D
  refine ⟨1 + |C| + 2 * |C| / r, by
    have : 0 ≤ |C| + 2 * |C| / r := by positivity
    linarith, fun {U s t} hs p hp q hq => ?_⟩
  have h0 : ∀ x ∈ U, ‖ψ (s x, t x)‖ ≤ |C| := fun x hx => by
    simpa using ((hC hs).2 x hx 0 (by norm_num)).trans (le_abs_self C)
  have hpU := hp (mem_closedBall_self hr.le)
  have h1 : 0 ≤ 2 * |C| / r := by positivity
  refine ⟨(h0 p hpU).trans (by linarith), ?_⟩
  rcases le_total ‖p - q‖ r with h | h
  · have h2 := (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun x => ψ (s x, t x)) (C := |C|)
      (fun x hx => ((hC hs).1.contDiffAt (hs.isOpen.mem_nhds (hp hx))).differentiableAt (by simp))
      (fun x hx => by
        simpa [norm_iteratedFDeriv_one] using
          ((hC hs).2 x (hp hx) 1 (by norm_num)).trans (le_abs_self C))
      (mem_closedBall_iff_norm'.2 h) (mem_closedBall_self hr.le)
    refine h2.trans ?_
    gcongr
    linarith
  · refine (norm_sub_le _ _).trans ((add_le_add (h0 p hpU) (h0 q hq)).trans ?_)
    have h2 : 2 * |C| ≤ 2 * |C| / r * ‖p - q‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      gcongr
    nlinarith [norm_nonneg (p - q), abs_nonneg C]

private theorem contDiffOn_fieldFrame : ContDiffOn ℝ ∞ (fieldFrame Prod.fst Prod.snd) {0}ᶜ := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ × ℂ => conj z.1 := conjCLE.contDiff.comp contDiff_fst
  refine contDiffOn_clm_apply.2 fun x => contDiffOn_inv_norm_sq.smul (ContDiff.contDiffOn
    (.prodMk ?_ ?_))
  · exact (h1.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
  · exact (h1.smul contDiff_const).sub (contDiff_snd.smul contDiff_const)

/-- **The structure given by a field** is nearly standard where the field is near the first
factor. -/
theorem exists_isNearlyStandard (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {U V : Set (ℂ × ℂ)} {s t : ℂ × ℂ → ℂ}, IsVacuumOn D U s t → (∀ p ∈ V, closedBall p r ⊆ U) →
      (∀ p ∈ V, 20 * ‖t p‖ ≤ ‖s p‖) → IsNearlyStandard (fieldStructure s t) C V := by
  obtain ⟨C, hC, h⟩ := exists_norm_sub_le (contDiffOn_clm_apply.2 contDiffOn_fieldStructure) D hr
  refine ⟨C, hC, fun {U V s t} hs hV ht => ?_⟩
  have hVU (p) (hp : p ∈ V) : p ∈ U := hV p hp (mem_closedBall_self hr.le)
  refine ⟨fun p hp x => ?_, fun p hp x => ?_, fun p q hp hq =>
    (h hs p (hV p hp) q (hVU q hq)).2⟩
  all_goals
    have hm0 := hs.norm_sq_pos (hVU p hp)
    have hm := hm0.ne'
  · rw [← turn_inverse hm x, fieldStructure_turn hm, fieldStructure_turn hm, smul_smul, I_mul_I,
      neg_one_smul, map_neg]
  · have h0 : (‖s p‖ ^ 2 + ‖t p‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hm
    have h1 : fieldStructure s t p x - I • x = (I / (‖s p‖ ^ 2 + ‖t p‖ ^ 2 : ℝ)) •
        (-(2 * ‖t p‖ ^ 2 : ℝ) * x.1 - 2 * conj (s p) * t p * conj x.2,
          -(2 * ‖t p‖ ^ 2 : ℝ) * x.2 + 2 * conj (s p) * t p * conj x.1) := by
      ext1
      · simp [fieldStructure]
        field_simp
        ring
      · simp [fieldStructure]
        field_simp
        ring
    have h2 (a b c d : ℂ) (ha : ‖a‖ ≤ ‖x‖) (hb : ‖b‖ ≤ ‖x‖) (hc : ‖c‖ = 2 * ‖t p‖ ^ 2)
        (hd : ‖d‖ = 2 * (‖s p‖ * ‖t p‖)) :
        ‖c * a + d * b‖ ≤ (‖s p‖ ^ 2 + ‖t p‖ ^ 2) * (‖x‖ / 8) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hc, hd]
      have h3 : 2 * ‖t p‖ ^ 2 + 2 * (‖s p‖ * ‖t p‖) ≤ (‖s p‖ ^ 2 + ‖t p‖ ^ 2) / 8 := by
        nlinarith [ht p hp, norm_nonneg (t p), norm_nonneg (s p)]
      have h4 : 2 * ‖t p‖ ^ 2 * ‖a‖ ≤ 2 * ‖t p‖ ^ 2 * ‖x‖ := by gcongr
      have h5 : 2 * (‖s p‖ * ‖t p‖) * ‖b‖ ≤ 2 * (‖s p‖ * ‖t p‖) * ‖x‖ := by gcongr
      nlinarith [norm_nonneg x]
    rw [h1, norm_smul, norm_div, norm_I, norm_real, Real.norm_of_nonneg hm0.le, one_div,
      inv_mul_le_iff₀ hm0]
    have h3 : ‖(-(2 * ‖t p‖ ^ 2 : ℝ) : ℂ)‖ = 2 * ‖t p‖ ^ 2 := by
      rw [norm_neg, norm_real, Real.norm_of_nonneg (by positivity)]
    refine max_le ?_ (h2 _ _ _ _ (norm_snd_le x) ((norm_conj _).trans_le (norm_fst_le x)) h3 (by
      simp [mul_assoc]))
    rw [sub_eq_add_neg, ← neg_mul]
    exact h2 _ _ _ _ (norm_fst_le x) ((norm_conj _).trans_le (norm_snd_le x)) h3 (by
      simp [mul_assoc])

/-- **The basis given by a field** is bounded and changes slowly with the point. -/
theorem exists_norm_fieldFrame_sub_le (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {U : Set (ℂ × ℂ)} {s t : ℂ × ℂ → ℂ}, IsVacuumOn D U s t → ∀ p, closedBall p r ⊆ U →
      (∀ x, ‖x‖ ≤ C * ‖fieldFrame s t p x‖ ∧ ‖fieldFrame s t p x‖ ≤ C * ‖x‖) ∧
        ∀ q ∈ U, ‖fieldFrame s t p - fieldFrame s t q‖ ≤ C * ‖p - q‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_sub_le contDiffOn_fieldFrame D hr
  refine ⟨C + 2 * D ^ 2 + 2, by nlinarith [sq_nonneg D], fun {U s t} hs p hp => ?_⟩
  have hpU := hp (mem_closedBall_self hr.le)
  have hm := hs.norm_sq_pos hpU
  refine ⟨fun x => ⟨?_, ?_⟩, fun q hq => ((h hs p hp q hq).2).trans ?_⟩
  · have h1 := norm_sq_turn (s p) (t p) x
    have h2 : turn (s p) (t p) x = (‖s p‖ ^ 2 + ‖t p‖ ^ 2) • fieldFrame s t p x := by
      rw [fieldFrame, smul_apply, smul_inv_smul₀ hm.ne']
    rw [h2, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul, Real.norm_of_nonneg hm.le] at h1
    generalize fieldFrame s t p x = y at h1 ⊢
    have h3 : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = (‖s p‖ ^ 2 + ‖t p‖ ^ 2) * (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) :=
      mul_left_cancel₀ hm.ne' (by linarith)
    have h4 : ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le y) 2
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le y) 2
      linarith
    have h5 : ‖x‖ ^ 2 ≤ ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
      rcases max_choice ‖x.1‖ ‖x.2‖ with h | h <;> rw [Prod.norm_def, h] <;>
        linarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖]
    have h6 : ‖x‖ ≤ 2 * |D| * ‖y‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, sq_abs]
      calc _ ≤ (2 * D ^ 2) * (2 * ‖y‖ ^ 2) := by
            rw [h3] at h5
            exact h5.trans (by gcongr; exact hs.norm_sq_le hpU)
        _ = _ := by ring
    refine h6.trans ?_
    gcongr
    nlinarith [sq_nonneg (|D| - 1), sq_abs D]
  · refine ((fieldFrame s t p).le_of_opNorm_le (h hs p hp p hpU).1 x).trans ?_
    gcongr
    nlinarith [sq_nonneg D]
  · gcongr
    nlinarith [sq_nonneg D]

end SeibergWitten.MovingField
