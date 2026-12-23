import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.Model

/-!
# Shifts of the plane in narrow bands

A shift along a vertical band moves the points of a band `|x - a| < 1/20` up by a profile of the
height. It is injective and positive as long as the profile falls with a slope less than one; such
profiles rise and fall between the ends of given intervals.

## Main definitions

* `Canon.PretzelTwoThree.pushProfile`
* `Canon.PretzelTwoThree.bandShift`

## Main results

* `Canon.PretzelTwoThree.injective_bandShift`
* `Canon.PretzelTwoThree.det_fderiv_bandShift_pos`
-/

noncomputable section

open Real Set Function
open scoped ContDiff Topology

namespace Canon.PretzelTwoThree

/-- The amount `A` between `b` and `c`, and zero off `a` to `d`. -/
def pushProfile (A a b c d t : ℝ) : ℝ := A * (step a b t - step c d t)

lemma contDiff_pushProfile (A a b c d : ℝ) : ContDiff ℝ ∞ (pushProfile A a b c d) :=
  contDiff_const.mul ((contDiff_step a b).sub (contDiff_step c d))

section

variable {A a b c d t : ℝ} (hab : a < b) (hcd : c < d)
include hab hcd

lemma pushProfile_of_le (h : t ≤ a) (hac : a ≤ c) : pushProfile A a b c d t = 0 := by
  rw [pushProfile, step_of_le hab h, step_of_le hcd (h.trans hac), sub_zero, mul_zero]

lemma pushProfile_of_ge (h : d ≤ t) (hbd : b ≤ d) : pushProfile A a b c d t = 0 := by
  rw [pushProfile, step_of_ge hab (hbd.trans h), step_of_ge hcd h, sub_self, mul_zero]

lemma pushProfile_of_mem (h₁ : b ≤ t) (h₂ : t ≤ c) : pushProfile A a b c d t = A := by
  rw [pushProfile, step_of_ge hab h₁, step_of_le hcd h₂, sub_zero, mul_one]

/-- A profile that falls only where it has room for twice its amount has slope above `-1`. -/
lemma neg_one_lt_deriv_pushProfile (hA : 0 ≤ A ∧ 2 * A < d - c ∨ A ≤ 0 ∧ -(2 * A) < b - a)
    (t : ℝ) : -1 < deriv (pushProfile A a b c d) t := by
  have hd : ∀ a b : ℝ, HasDerivAt (step a b)
      (deriv smoothTransition ((t - a) / (b - a)) * (1 / (b - a))) t := fun a b =>
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t
      (((hasDerivAt_id' t).sub_const a).div_const _)
  have h := ((hd a b).sub (hd c d)).const_mul A
  have hs : deriv (pushProfile A a b c d) t = _ := h.deriv
  rw [hs]
  set u := deriv smoothTransition ((t - a) / (b - a))
  set v := deriv smoothTransition ((t - c) / (d - c))
  have hu : 0 ≤ u ∧ u ≤ 2 := ⟨smoothTransition.monotone.deriv_nonneg,
    deriv_smoothTransition_le_two _⟩
  have hv : 0 ≤ v ∧ v ≤ 2 := ⟨smoothTransition.monotone.deriv_nonneg,
    deriv_smoothTransition_le_two _⟩
  have ha : 0 < 1 / (b - a) := one_div_pos.2 (sub_pos.2 hab)
  have hc : 0 < 1 / (d - c) := one_div_pos.2 (sub_pos.2 hcd)
  rcases hA with ⟨h0, h2⟩ | ⟨h0, h2⟩
  · have : 2 * A * (1 / (d - c)) < 1 := by
      rw [mul_one_div, div_lt_one (sub_pos.2 hcd)]; exact h2
    nlinarith [mul_nonneg (mul_nonneg h0 hu.1) ha.le,
      mul_nonneg (mul_nonneg h0 (sub_nonneg.2 hv.2)) hc.le]
  · have : -(2 * A) * (1 / (b - a)) < 1 := by
      rw [mul_one_div, div_lt_one (sub_pos.2 hab)]; exact h2
    nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 h0) hv.1) hc.le,
      mul_nonneg (mul_nonneg (neg_nonneg.2 h0) (sub_nonneg.2 hu.2)) ha.le]

end

/-- One at `x = a`, zero off `|x - a| < 1/20`. -/
def narrowBand (a x : ℝ) : ℝ := 1 - step 0 (1 / 400) ((x - a) ^ 2)

lemma narrowBand_mem (a x : ℝ) : narrowBand a x ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (step_le_one _ _ _), sub_le_self _ (step_nonneg _ _ _)⟩

lemma narrowBand_self (a : ℝ) : narrowBand a a = 1 := by
  rw [narrowBand, sub_self, zero_pow two_ne_zero, step_of_le (by norm_num) le_rfl, sub_zero]

lemma narrowBand_of_far {a x : ℝ} (h : 1 / 400 ≤ (x - a) ^ 2) : narrowBand a x = 0 := by
  rw [narrowBand, step_of_ge (by norm_num) h, sub_self]

/-- The shift by `s` times the profile `e` of the height, in the band round `x = a`. -/
def bandShift (a : ℝ) (e : ℝ → ℝ) (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2 + s * narrowBand a p.1 * e p.2)

@[simp] lemma bandShift_zero (a : ℝ) (e : ℝ → ℝ) (p : ℝ × ℝ) : bandShift a e 0 p = p := by
  simp [bandShift]

lemma bandShift_of_far {a : ℝ} {e : ℝ → ℝ} {p : ℝ × ℝ} (s : ℝ)
    (h : 1 / 400 ≤ (p.1 - a) ^ 2 ∨ e p.2 = 0) : bandShift a e s p = p := by
  rcases h with h | h
  · simp [bandShift, narrowBand_of_far h]
  · simp [bandShift, h]

lemma contDiff_bandShift {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e) (a : ℝ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => bandShift a e x.1 x.2 := by
  have hb : ContDiff ℝ ∞ (narrowBand a) :=
    contDiff_const.sub ((contDiff_step _ _).comp ((contDiff_id.sub contDiff_const).pow 2))
  unfold bandShift
  fun_prop

section

variable {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e) (hslope : ∀ t, -1 < deriv e t) (a : ℝ) {s : ℝ}
  (hs : s ∈ Icc (0 : ℝ) 1)
include hslope hs

lemma one_add_mul_deriv_pos (x t : ℝ) : 0 < 1 + s * narrowBand a x * deriv e t := by
  obtain ⟨h₀, h₁⟩ := narrowBand_mem a x
  have hc₀ : 0 ≤ s * narrowBand a x := mul_nonneg hs.1 h₀
  have hc₁ : s * narrowBand a x ≤ 1 := mul_le_one₀ hs.2 h₀ h₁
  nlinarith [mul_nonneg hc₀ (neg_le_iff_add_nonneg'.1 (hslope t).le), hslope t]

include he in
theorem injective_bandShift : Injective (bandShift a e s) := by
  intro p q h
  simp only [bandShift, Prod.ext_iff] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [h₁] at h₂
  refine Prod.ext h₁ ?_
  refine (strictMono_of_deriv_pos (f := fun t => t + s * narrowBand a q.1 * e t)
    fun t => ?_).injective
    h₂
  rw [deriv_fun_add differentiableAt_fun_id
    ((he.differentiable (by simp) t).const_mul _), deriv_id'',
    deriv_const_mul _ (he.differentiable (by simp) t)]
  exact one_add_mul_deriv_pos hslope a hs _ t

include he in
/-- Between two zeros of the profile the height stays between them. -/
theorem bandShift_snd_mem {y₀ y₁ : ℝ} (h₀ : e y₀ = 0) (h₁ : e y₁ = 0) {p : ℝ × ℝ}
    (hp : p.2 ∈ Icc y₀ y₁) : (bandShift a e s p).2 ∈ Icc y₀ y₁ := by
  have mono : StrictMono fun t => t + s * narrowBand a p.1 * e t :=
    strictMono_of_deriv_pos fun t => by
      rw [deriv_fun_add differentiableAt_fun_id
        ((he.differentiable (by simp) t).const_mul _), deriv_id'',
        deriv_const_mul _ (he.differentiable (by simp) t)]
      exact one_add_mul_deriv_pos hslope a hs _ t
  have l := mono.monotone hp.1
  have u := mono.monotone hp.2
  simp only [h₀, h₁, mul_zero, add_zero] at l u
  exact ⟨l, u⟩

include he in
theorem det_fderiv_bandShift_pos (p : ℝ × ℝ) :
    0 < LinearMap.det (fderiv ℝ (bandShift a e s) p).toLinearMap := by
  have hb : ContDiff ℝ ∞ (narrowBand a) :=
    contDiff_const.sub ((contDiff_step _ _).comp ((contDiff_id.sub contDiff_const).pow 2))
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).fun_add
      ((((hb.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p
          hasFDerivAt_fst).const_mul s).fun_mul
        ((he.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd)))
  rw [HasFDerivAt.fderiv (f := bandShift a e s) hd,
    ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  linarith [one_add_mul_deriv_pos hslope a hs p.1 p.2]

end

end Canon.PretzelTwoThree

end
