import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Homotopy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Homotopies of tracks may be kept in a square

Tracks in a square that are homotopic in the plane are homotopic in a square a little larger: the
plane maps injectively into that one and the first square stands still.

## Main results

* `Canon.PlaneMotion.Homotopic.confine`
-/

noncomputable section

open Set Function
open scoped ContDiff
open Real (smoothTransition exp)

namespace Canon.PlaneMotion

/-- A smooth increasing map of the line into a bounded interval that is the identity on
`[-r, r]`. -/
theorem exists_line_into {r : ℝ} (hr : 0 ≤ r) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ StrictMono g ∧
    (∀ x, |x| ≤ r → g x = x) ∧ ∀ x, |g x| ≤ r + 3 := by
  set h : ℝ → ℝ := fun x => r + 3 - exp (r - x) with hh
  set g : ℝ → ℝ := fun x => x + smoothTransition (x - r) * (h x - x) -
    smoothTransition (-x - r) * (h (-x) + x) with hg
  have hhc : ContDiff ℝ ∞ h :=
    contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.sub contDiff_id))
  have hgc : ContDiff ℝ ∞ g :=
    (contDiff_id.add ((smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (hhc.sub contDiff_id))).sub ((smoothTransition.contDiff.comp
        (contDiff_id.neg.sub contDiff_const)).mul ((hhc.comp contDiff_id.neg).add contDiff_id))
  have hσd : ∀ t, HasDerivAt smoothTransition (deriv smoothTransition t) t := fun t =>
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt
  have hhd : ∀ x, HasDerivAt h (exp (r - x)) x := fun x => by
    simpa [hh] using (((hasDerivAt_id x).const_sub r).exp).const_sub (r + 3)
  have hσ0 : ∀ t ≤ 0, deriv smoothTransition t = 0 := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · exact IsLocalMin.deriv_eq_zero (.of_forall fun y => by
        rw [smoothTransition.zero]; exact smoothTransition.nonneg y)
    · exact (Filter.eventuallyEq_iff_exists_mem.2 ⟨Iio 0, Iio_mem_nhds ht, fun y hy =>
        smoothTransition.zero_of_nonpos (le_of_lt hy)⟩).deriv_eq.trans (deriv_const _ _)
  -- the derivative on either side
  have side : ∀ x, 0 < 1 + deriv smoothTransition (x - r) * (h x - x) +
      smoothTransition (x - r) * (exp (r - x) - 1) := fun x => by
    have h0 := smoothTransition.monotone.deriv_nonneg (x := x - r)
    have hb : deriv smoothTransition (x - r) ≠ 0 → x - r ∈ Icc (0 : ℝ) 1 := fun hne => by
      by_contra hx
      rcases not_and_or.1 hx with hx | hx <;> rw [not_le] at hx <;> refine hne ?_
      · exact hσ0 _ hx.le
      · exact (Filter.eventuallyEq_iff_exists_mem.2 ⟨Ioi 1, Ioi_mem_nhds hx, fun y hy =>
          smoothTransition.one_of_one_le (le_of_lt hy)⟩).deriv_eq.trans (deriv_const _ _)
    have h1 : 0 ≤ deriv smoothTransition (x - r) * (h x - x) := by
      by_cases hd : deriv smoothTransition (x - r) = 0
      · simp [hd]
      · obtain ⟨a, b⟩ := hb hd
        have : exp (r - x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        exact mul_nonneg h0 (by simp only [hh]; linarith)
    obtain ⟨a, b⟩ := And.intro (smoothTransition.nonneg (x - r)) (smoothTransition.le_one (x - r))
    rcases b.lt_or_eq with b | b
    · nlinarith [mul_nonneg a (Real.exp_pos (r - x)).le]
    · rw [b]; linarith [Real.exp_pos (r - x)]
  have hd : ∀ x, HasDerivAt g (1 + (deriv smoothTransition (x - r) * (h x - x) +
      smoothTransition (x - r) * (exp (r - x) - 1)) -
      (-deriv smoothTransition (-x - r) * (h (-x) + x) +
        smoothTransition (-x - r) * (-exp (r + x) + 1))) x := fun x => by
    have e₁ := ((hσd (x - r)).comp x ((hasDerivAt_id x).sub_const r)).mul
      ((hhd x).sub (hasDerivAt_id x))
    have e₂ := ((hσd (-x - r)).comp x ((hasDerivAt_id x).neg.sub_const r)).mul
      (((hhd (-x)).comp x (hasDerivAt_id x).neg).add (hasDerivAt_id x))
    have e := ((hasDerivAt_id x).add e₁).sub e₂
    refine (e.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · simp [hg]
    · simp [sub_eq_add_neg]
  refine ⟨g, hgc, strictMono_of_deriv_pos fun x => ?_, fun x hx => ?_, fun x => ?_⟩
  · rw [(hd x).deriv]
    rcases le_total x 0 with hx | hx
    · have e₁ : deriv smoothTransition (x - r) * (h x - x) = 0 ∧ smoothTransition (x - r) = 0 :=
        ⟨mul_eq_zero_of_left (hσ0 _ (by linarith)) _,
          smoothTransition.zero_of_nonpos (by linarith)⟩
      have := side (-x)
      rw [e₁.1, e₁.2]
      simp only [sub_neg_eq_add] at this
      linarith
    · have e₂ : deriv smoothTransition (-x - r) = 0 ∧ smoothTransition (-x - r) = 0 :=
        ⟨hσ0 _ (by linarith), smoothTransition.zero_of_nonpos (by linarith)⟩
      have := side x
      rw [e₂.1, e₂.2]
      linarith
  · rw [abs_le] at hx
    simp [hg, smoothTransition.zero_of_nonpos (show x - r ≤ 0 by linarith [hx.2]),
      smoothTransition.zero_of_nonpos (show -x - r ≤ 0 by linarith [hx.1])]
  · -- the bound
    have hb : ∀ y, y - smoothTransition (y - r) * y +
        smoothTransition (y - r) * h y ≤ r + 3 := fun y => by
      obtain ⟨a, b⟩ := And.intro (smoothTransition.nonneg (y - r)) (smoothTransition.le_one (y - r))
      have h1 : h y ≤ r + 3 := by simp [hh, Real.exp_nonneg]
      rcases le_total y (r + 1) with hy | hy
      · nlinarith [mul_le_mul_of_nonneg_left h1 a,
          mul_le_mul_of_nonneg_left (show y ≤ r + 3 by linarith) (sub_nonneg.2 b)]
      · rw [smoothTransition.one_of_one_le (show 1 ≤ y - r by linarith)]
        linarith
    rcases le_total x 0 with hx | hx
    · have h0 := smoothTransition.zero_of_nonpos (show x - r ≤ 0 by linarith)
      have := hb (-x)
      rw [abs_le]
      simp only [hg, h0, zero_mul, add_zero]
      have h2 : -x - smoothTransition (-x - r) * (-x) +
          smoothTransition (-x - r) * h (-x) ≥ 0 := by
        obtain ⟨a, b⟩ := And.intro (smoothTransition.nonneg (-x - r))
          (smoothTransition.le_one (-x - r))
        by_cases hs : smoothTransition (-x - r) = 0
        · simp [hs]; linarith
        · have : 0 ≤ -x - r := by
            by_contra hc
            exact hs (smoothTransition.zero_of_nonpos (by linarith))
          have : exp (r - -x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          have : 0 ≤ h (-x) := by simp only [hh]; linarith
          nlinarith
      constructor <;> linarith
    · have h0 := smoothTransition.zero_of_nonpos (show -x - r ≤ 0 by linarith)
      have := hb x
      rw [abs_le]
      simp only [hg, h0, zero_mul, sub_zero]
      have h2 : 0 ≤ x + smoothTransition (x - r) * (h x - x) := by
        obtain ⟨a, b⟩ := And.intro (smoothTransition.nonneg (x - r))
          (smoothTransition.le_one (x - r))
        by_cases hs : smoothTransition (x - r) = 0
        · simp [hs]; linarith
        · have : 0 ≤ x - r := by
            by_contra hc
            exact hs (smoothTransition.zero_of_nonpos (by linarith))
          have : exp (r - x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          have : 0 ≤ h x := by simp only [hh]; linarith
          nlinarith
      constructor <;> linarith

variable {C S : Set ℂ} {γ δ : ℂ → ℝ → ℂ}

/-- Tracks in the square of half side `r` that are homotopic in the plane are homotopic in every
set that holds the square of half side `r + 3`. -/
theorem Homotopic.confine (h : Homotopic univ S γ δ) {r : ℝ} (hr : 0 ≤ r)
    (hγ : ∀ q ∈ S, ∀ z, |(γ q z).re| ≤ r ∧ |(γ q z).im| ≤ r)
    (hδ : ∀ q ∈ S, ∀ z, |(δ q z).re| ≤ r ∧ |(δ q z).im| ≤ r)
    (hC : ∀ w : ℂ, |w.re| ≤ r + 3 → |w.im| ≤ r + 3 → w ∈ C) : Homotopic C S γ δ := by
  obtain ⟨g, hg, hinj, hid, hbd⟩ := exists_line_into hr
  set φ : ℂ → ℂ := fun w => ⟨g w.re, g w.im⟩
  have hφ : ContDiff ℝ ∞ φ := Complex.equivRealProdCLM.symm.contDiff.comp
    ((hg.comp Complex.reCLM.contDiff).prodMk (hg.comp Complex.imCLM.contDiff))
  have hφi : Injective φ := fun a b e => by
    simp only [φ, Complex.mk.injEq] at e
    exact Complex.ext (hinj.injective e.1) (hinj.injective e.2)
  have hφid : ∀ w : ℂ, |w.re| ≤ r → |w.im| ≤ r → φ w = w := fun w a b =>
    Complex.ext (hid _ a) (hid _ b)
  set Φ : (ℂ → ℝ → ℂ) → ℂ → ℝ → ℂ := fun γ q z => φ (γ q z) with hΦ
  have hSid : ∀ q ∈ S, φ q = q := fun q hq => by
    have := hγ q hq 0
    rw [h.left.ends q hq 0 (by simp)] at this
    exact hφid q this.1 this.2
  have map : ∀ {γ}, IsTracks univ S γ → IsTracks C S (Φ γ) := fun hγ =>
    ⟨fun q hq => hφ.comp (hγ.contDiff q hq),
      fun q hq z hz => by simp only [hΦ, hγ.ends q hq z hz, hSid q hq],
      fun q _ z => hC _ (hbd _) (hbd _),
      fun q hq q' hq' z e => hγ.injective q hq q' hq' z (hφi e)⟩
  have e₀ : ∀ q ∈ S, Φ γ q = γ q := fun q hq => funext fun z =>
    hφid _ (hγ q hq z).1 (hγ q hq z).2
  have e₁ : ∀ q ∈ S, Φ δ q = δ q := fun q hq => funext fun z =>
    hφid _ (hδ q hq z).1 (hδ q hq z).2
  refine ((Homotopic.of_eq (map h.left) e₀).symm.trans ?_).trans
    (Homotopic.of_eq (map h.right) e₁)
  refine Relation.TransGen.lift Φ (fun α β => ?_) _ _ h
  rintro ⟨Γ, hsm, hΓ, h₀, h₁⟩
  exact ⟨fun s => Φ (Γ s), fun q hq => hφ.comp (hsm q hq), fun s => map (hΓ s),
    fun q hq => funext fun z => by simp only [hΦ, h₀ q hq],
    fun q hq => funext fun z => by simp only [hΦ, h₁ q hq]⟩

end Canon.PlaneMotion
