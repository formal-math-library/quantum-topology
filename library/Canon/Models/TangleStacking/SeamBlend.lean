import Canon.Models.TangleStacking.PointMove
import Canon.Models.TangleStacking.JuxtapositionAssoc

open Set

noncomputable section

namespace TangleStacking

/-- The weight of the lower map's side: one from `½ - η` up, zero below `½ - 2η`. -/
def seamLow (η h : ℝ) : ℝ := cutoff η (1 / 2 - h)

/-- The weight of the upper map's side: one up to `½ + η`, zero above `½ + 2η`. -/
def seamHigh (η h : ℝ) : ℝ := cutoff η (h - 1 / 2)

/-- The seam blend of the lower map `f`, the upper map `f'` and the translation by `n`. -/
def seamBlend (f f' : ℝ × ℝ → ℝ) (n η : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - seamLow η p.2) * f (p.1, 2 * p.2) + (1 - seamHigh η p.2) * f' (p.1, 2 * p.2 - 1) +
    (seamLow η p.2 + seamHigh η p.2 - 1) * (p.1 + n)

/-- The two weights add up to at least one. -/
theorem one_le_seamLow_add_seamHigh {η : ℝ} (hη : 0 < η) (h : ℝ) :
    1 ≤ seamLow η h + seamHigh η h := by
  rcases le_or_gt h (1 / 2 + η) with hh | hh
  · have h1 : seamHigh η h = 1 := cutoff_of_le hη (by linarith)
    linarith [cutoff_nonneg η (1 / 2 - h), show seamLow η h = cutoff η (1 / 2 - h) from rfl]
  · have h1 : seamLow η h = 1 := cutoff_of_le hη (by linarith)
    linarith [cutoff_nonneg η (h - 1 / 2), show seamHigh η h = cutoff η (h - 1 / 2) from rfl]

/-- The seam blend is smooth. -/
theorem contDiff_seamBlend {f f' : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hf' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f') (n η : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (seamBlend f f' n η) := by
  have hl : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => seamLow η p.2 :=
    (contDiff_cutoff η).comp (contDiff_const.sub contDiff_snd)
  have hh : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => seamHigh η p.2 :=
    (contDiff_cutoff η).comp (contDiff_snd.sub contDiff_const)
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => f (p.1, 2 * p.2) :=
    hf.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => f' (p.1, 2 * p.2 - 1) :=
    hf'.comp (contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).sub contDiff_const))
  exact (((contDiff_const.sub hl).mul h1).add ((contDiff_const.sub hh).mul h2)).add
    (((hl.add hh).sub contDiff_const).mul (contDiff_fst.add contDiff_const))

/-- The seam blend has positive horizontal slope. -/
theorem fderiv_seamBlend_pos {f f' : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hf' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f') (hfp : ∀ p, 0 < fderiv ℝ f p (1, 0))
    (hfp' : ∀ p, 0 < fderiv ℝ f' p (1, 0)) (n : ℝ) {η : ℝ} (hη : 0 < η) (p : ℝ × ℝ) :
    0 < fderiv ℝ (seamBlend f f' n η) p (1, 0) := by
  obtain ⟨x, h⟩ := p
  set a := 1 - seamLow η h with ha
  set b := 1 - seamHigh η h with hb
  set c := seamLow η h + seamHigh η h - 1 with hc
  set A := fderiv ℝ f (x, 2 * h) (1, 0) with hA
  set B := fderiv ℝ f' (x, 2 * h - 1) (1, 0) with hB
  have hd : HasDerivAt (fun x => seamBlend f f' n η (x, h)) (a * A + b * B + c * 1) x := by
    have e1 := (hasDerivAt_level (differentiable_of_top hf) x (2 * h)).const_mul a
    have e2 := (hasDerivAt_level (differentiable_of_top hf') x (2 * h - 1)).const_mul b
    have e3 := ((hasDerivAt_id' x).add_const n).const_mul c
    exact (e1.add e2).add e3
  refine fderiv_pos_of_hasDerivAt (contDiff_seamBlend hf hf' n η) hd ?_
  have hlo : seamLow η h ≤ 1 := cutoff_le_one _ _
  have hhi : seamHigh η h ≤ 1 := cutoff_le_one _ _
  have hsum := one_le_seamLow_add_seamHigh hη h
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hApos : 0 < A := hfp _
  have hBpos : 0 < B := hfp' _
  set m := min (min A B) 1 with hm
  have hm0 : 0 < m := lt_min (lt_min hApos hBpos) one_pos
  have hmA : m ≤ A := (min_le_left _ _).trans (min_le_left _ _)
  have hmB : m ≤ B := (min_le_left _ _).trans (min_le_right _ _)
  have hm1 : m ≤ 1 := min_le_right _ _
  have habc : a + b + c = 1 := by rw [ha, hb, hc]; ring
  nlinarith [mul_le_mul_of_nonneg_left hmA ha0, mul_le_mul_of_nonneg_left hmB hb0,
    mul_le_mul_of_nonneg_left hm1 hc0]

/-- Below the middle plane the seam blend is the blend of the lower map with the translation. -/
theorem seamBlend_of_le_half (f f' : ℝ × ℝ → ℝ) (n : ℝ) {η : ℝ} (hη : 0 < η) {h : ℝ}
    (hh : h ≤ 1 / 2) (x : ℝ) :
    seamBlend f f' n η (x, h) = (1 - seamLow η h) * f (x, 2 * h) + seamLow η h * (x + n) := by
  have h1 : seamHigh η h = 1 := cutoff_of_le hη (by linarith)
  simp only [seamBlend, h1]
  ring

/-- Above the middle plane the seam blend is the blend of the upper map with the translation. -/
theorem seamBlend_of_half_le (f f' : ℝ × ℝ → ℝ) (n : ℝ) {η : ℝ} (hη : 0 < η) {h : ℝ}
    (hh : 1 / 2 ≤ h) (x : ℝ) :
    seamBlend f f' n η (x, h) =
      (1 - seamHigh η h) * f' (x, 2 * h - 1) + seamHigh η h * (x + n) := by
  have h1 : seamLow η h = 1 := cutoff_of_le hη (by linarith)
  simp only [seamBlend, h1]
  ring

/-- Well below the middle plane the seam blend is the lower map. -/
theorem seamBlend_of_le (f f' : ℝ × ℝ → ℝ) (n : ℝ) {η : ℝ} (hη : 0 < η) {h : ℝ}
    (hh : h ≤ 1 / 2 - 2 * η) (x : ℝ) : seamBlend f f' n η (x, h) = f (x, 2 * h) := by
  have h0 : seamLow η h = 0 := cutoff_of_ge hη (by linarith)
  rw [seamBlend_of_le_half f f' n hη (by linarith) x, h0]
  ring

/-- Well above the middle plane the seam blend is the upper map. -/
theorem seamBlend_of_ge (f f' : ℝ × ℝ → ℝ) (n : ℝ) {η : ℝ} (hη : 0 < η) {h : ℝ}
    (hh : 1 / 2 + 2 * η ≤ h) (x : ℝ) : seamBlend f f' n η (x, h) = f' (x, 2 * h - 1) := by
  have h0 : seamHigh η h = 0 := cutoff_of_ge hη (by linarith)
  rw [seamBlend_of_half_le f f' n hη (by linarith) x, h0]
  ring

/-- Near the middle plane the seam blend is the translation by `n`. -/
theorem seamBlend_of_near (f f' : ℝ × ℝ → ℝ) (n : ℝ) {η : ℝ} (hη : 0 < η) {h : ℝ}
    (h1 : 1 / 2 - η ≤ h) (h2 : h ≤ 1 / 2 + η) (x : ℝ) : seamBlend f f' n η (x, h) = x + n := by
  have hl : seamLow η h = 1 := cutoff_of_le hη (by linarith)
  have hh : seamHigh η h = 1 := cutoff_of_le hη (by linarith)
  simp only [seamBlend, hl, hh]
  ring

end TangleStacking
