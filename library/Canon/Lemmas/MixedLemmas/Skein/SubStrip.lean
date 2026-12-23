/-
Widening a strip inside another strip with the same centre line.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.Division
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Strips with one centre line

A strip embedded in the strip `T × [-1, 1]` along the centre line of the latter can be widened,
through such strips, until it fills the whole width.  First the map is read closer and closer to
the centre line and scaled back across it; in the limit it is linear across the centre line, and
then only the scale is changed.

## Main definitions and results

* `MixedLemmas.Skein.IsSubStrip T f`: the map `f` embeds the strip over `T` into itself, centre line
  into centre line.
* `MixedLemmas.Skein.widen`: the family.
* `MixedLemmas.Skein.IsSubStrip.widen`: its members are embedded strips.
* `MixedLemmas.Skein.IsSubStrip.exists_widening`: a strip inside a strip can be widened.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace MixedLemmas.Skein

/-- The map `f` embeds the strip `T × [-1, 1]` into itself, with its centre line going into the
centre line. -/
structure IsSubStrip (T : Set ℝ) (f : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The strip goes into the strip. -/
  mapsTo : MapsTo f (T ×ˢ Icc (-1) 1) (T ×ˢ Icc (-1) 1)
  /-- The map is injective on the strip. -/
  injOn : InjOn f (T ×ˢ Icc (-1) 1)
  /-- Its differential is injective on the strip. -/
  immersion : ∀ x ∈ T ×ˢ Icc (-1 : ℝ) 1, Injective (fderiv ℝ f x)
  /-- The centre line goes into the centre line. -/
  core : ∀ t ∈ T, (f (t, 0)).2 = 0

/-- The scaling of the second coordinate by `a`. -/
def scaleSnd (a : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (a • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The scaling by a factor that is not zero is injective. -/
theorem scaleSnd_injective {a : ℝ} (ha : a ≠ 0) : Injective (scaleSnd a) := fun x y hxy => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
  exact Prod.ext h1 (mul_left_cancel₀ ha h2)

/-- The factor by which the distances from the centre line are shrunk at the time `u`: it is one
at the time zero, and zero from the time `1 / 2` on. -/
def shrink (u : ℝ) : ℝ :=
  Real.smoothTransition (1 - 2 * u)

/-- The part of the final scale at the time `u`: it is zero up to the time `1 / 2`. -/
def blend (u : ℝ) : ℝ :=
  Real.smoothTransition (2 * u - 1)

/-- The widening of the strip `(t, s) ↦ (p (t, s), s r (t, s))`, of slope at most `K` across the
centre line, to a strip of full width on the side `σ`. -/
def widen (p r : ℝ × ℝ → ℝ) (K σ u : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (p (x.1, shrink u * x.2), x.2 * ((1 - blend u) *
    (Real.exp (K * (shrink u - 1)) * r (x.1, shrink u * x.2)) + blend u * σ))

variable {T : Set ℝ} {p r : ℝ × ℝ → ℝ} {K σ : ℝ}

/-- The widening is smooth in all variables. -/
theorem contDiff_widen (hp : ContDiff ℝ ∞ p) (hr : ContDiff ℝ ∞ r) (K σ : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => widen p r K σ q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => shrink q.1 :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => blend q.1 :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  unfold widen
  fun_prop

/-- The widening starts at the given strip. -/
theorem widen_zero (p r : ℝ × ℝ → ℝ) (K σ : ℝ) (x : ℝ × ℝ) :
    widen p r K σ 0 x = (p x, x.2 * r x) := by
  simp [widen, shrink, blend, Real.smoothTransition.zero_of_nonpos]

/-- The widening ends at a strip of full width. -/
theorem widen_one (p r : ℝ × ℝ → ℝ) (K σ : ℝ) (x : ℝ × ℝ) :
    widen p r K σ 1 x = (p (x.1, 0), x.2 * σ) := by
  have h : Real.smoothTransition (2 - 1) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  simp [widen, shrink, blend, h, Real.smoothTransition.zero_of_nonpos]

/-- The widening of an embedded strip consists of embedded strips. -/
theorem IsSubStrip.widen (h : IsSubStrip T fun x => (p x, x.2 * r x)) (hp : ContDiff ℝ ∞ p)
    (hr : ContDiff ℝ ∞ r) (hK : ∀ x ∈ T ×ˢ Icc (-1 : ℝ) 1, |r x| ≤ K) (hσ : |σ| = 1)
    (hσr : ∀ t ∈ T, 0 < σ * r (t, 0)) (u : ℝ) : IsSubStrip T (widen p r K σ u) := by
  have hl0 : 0 ≤ shrink u := Real.smoothTransition.nonneg _
  have hl1 : shrink u ≤ 1 := Real.smoothTransition.le_one _
  have hm0 : 0 ≤ blend u := Real.smoothTransition.nonneg _
  have hm1 : blend u ≤ 1 := Real.smoothTransition.le_one _
  have hN : ∀ x ∈ T ×ˢ Icc (-1 : ℝ) 1, (x.1, shrink u * x.2) ∈ T ×ˢ Icc (-1 : ℝ) 1 :=
    fun x hx => ⟨hx.1, abs_le.1 (by
      rw [abs_mul, abs_of_nonneg hl0]
      exact mul_le_one₀ hl1 (abs_nonneg _) (abs_le.2 hx.2))⟩
  have hf : ContDiff ℝ ∞ fun x : ℝ × ℝ => (p x, x.2 * r x) := by fun_prop
  rcases hl0.eq_or_lt with hl | hl
  · -- the map is linear across the centre line
    set m := blend u with hmdef
    set g : ℝ → ℝ := fun t => (1 - m) * (Real.exp (K * (0 - 1)) * r (t, 0)) + m * σ with hg
    have hgs : ContDiff ℝ ∞ g := by fun_prop
    have hρ : ContDiff ℝ ∞ fun t => p (t, 0) := by fun_prop
    have hgσ : ∀ t ∈ T, 0 < σ * g t := fun t ht => by
      have h1 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
      have h2 : σ * g t = (1 - m) * (Real.exp (K * (0 - 1)) * (σ * r (t, 0))) + m := by
        simp only [hg]
        linear_combination m * h1
      have h3 := mul_pos (Real.exp_pos (K * (0 - 1))) (hσr t ht)
      rw [h2]
      rcases hm0.eq_or_lt with h4 | h4
      · rw [← h4]
        linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 hm1) h3.le]
    have hρd : ∀ t, HasDerivAt (fun t => p (t, 0)) (deriv (fun t => p (t, 0)) t) t := fun t =>
      (hρ.differentiable (by simp) t).hasDerivAt
    have hρ0 : ∀ t ∈ T, deriv (fun t => p (t, 0)) t ≠ 0 := fun t ht h0 => by
      have h0' : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) t :=
        (hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℝ))
      have h1 := (hf.differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt t h0'
      have h2 : HasDerivAt (fun t => (p (t, 0), (0 : ℝ) * r (t, 0))) (0, 0) t := by
        simp only [zero_mul]
        exact (h0 ▸ hρd t).prodMk (hasDerivAt_const t (0 : ℝ))
      have h3 := h.immersion (t, 0) ⟨ht, by simp⟩ ((h1.unique h2).trans (map_zero _).symm)
      exact one_ne_zero (congrArg Prod.fst h3)
    have e : Skein.widen p r K σ u = fun x => (p (x.1, 0), x.2 * g x.1) := by
      funext x
      simp only [Skein.widen, ← hl, zero_mul, hg, hmdef]
    rw [e]
    refine ⟨fun x hx => ⟨(h.mapsTo (x := (x.1, 0)) ⟨hx.1, by simp⟩).1, ?_⟩, fun x hx y hy hxy => ?_,
      fun x hx => ?_, fun t _ => zero_mul _⟩
    · have h1 : |r (x.1, 0)| ≤ K := hK _ ⟨hx.1, by simp⟩
      have h2 := Real.add_one_le_exp K
      have h3 : Real.exp (K * (0 - 1)) * Real.exp K = 1 := by
        rw [← Real.exp_add]
        simp
      have h4 := Real.exp_pos (K * (0 - 1))
      have h5 : |Real.exp (K * (0 - 1)) * r (x.1, 0)| ≤ 1 := by
        rw [abs_mul, abs_of_pos h4]
        nlinarith
      have h6 : |g x.1| ≤ 1 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul m, hσ, abs_of_nonneg hm0, abs_of_nonneg (sub_nonneg.2 hm1)]
        nlinarith
      exact abs_le.1 (by
        rw [abs_mul]
        exact mul_le_one₀ (abs_le.2 hx.2) (abs_nonneg _) h6)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
      have h3 : x.1 = y.1 := (Prod.ext_iff.1 (h.injOn (x₁ := (x.1, 0)) (x₂ := (y.1, 0))
        ⟨hx.1, by simp⟩ ⟨hy.1, by simp⟩ (Prod.ext h1 (by simp)))).1
      simp only [h3] at h2
      exact Prod.ext h3 (mul_right_cancel₀ (right_ne_zero_of_mul (hgσ _ hy.1).ne') h2)
    · have h0 : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
        hasFDerivAt_fst
      have h1 := ((hρd x.1).comp_hasFDerivAt x h0).prodMk ((hasFDerivAt_snd (𝕜 := ℝ)).mul
        ((hgs.differentiable (by simp) x.1).hasDerivAt.comp_hasFDerivAt x h0))
      have h2 : fderiv ℝ (fun x => (p (x.1, 0), x.2 * g x.1)) x = _ := h1.fderiv
      rw [h2]
      intro v w hvw
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hvw
      have h5 : v.1 = w.1 := mul_left_cancel₀ (hρ0 _ hx.1) h3
      have h6 : x.2 * (deriv g x.1 * v.1) + g x.1 * v.2 =
        x.2 * (deriv g x.1 * w.1) + g x.1 * w.2 := h4
      rw [h5] at h6
      exact Prod.ext h5 (mul_left_cancel₀ (right_ne_zero_of_mul (hgσ _ hx.1).ne')
        (add_left_cancel h6))
  · -- the map is the given one, scaled
    have hm : blend u = 0 := Real.smoothTransition.zero_of_nonpos (by
      by_contra hu
      refine hl.ne' (Real.smoothTransition.zero_of_nonpos ?_)
      linarith)
    set l := shrink u with hldef
    set c := Real.exp (K * (l - 1)) with hcdef
    have hc : 0 < c := Real.exp_pos _
    have hcl : c / l ≠ 0 := by positivity
    have e : Skein.widen p r K σ u =
        scaleSnd (c / l) ∘ (fun x : ℝ × ℝ => (p x, x.2 * r x)) ∘ scaleSnd l := by
      funext x
      refine Prod.ext rfl ?_
      show x.2 * ((1 - blend u) * (c * r (x.1, l * x.2)) + blend u * σ) =
        c / l * (l * x.2 * r (x.1, l * x.2))
      rw [hm]
      field_simp
      ring
    rw [e]
    refine ⟨fun x hx => ⟨(h.mapsTo (hN x hx)).1, ?_⟩, ?_, fun x hx => ?_, fun t _ => ?_⟩
    · have h1 := abs_le.2 (h.mapsTo (hN x hx)).2
      have h2 : |x.2 * r (x.1, l * x.2)| ≤ K := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 hx.2)).trans (hK _ (hN x hx))
      have h3 : l * |x.2 * r (x.1, l * x.2)| ≤ 1 := by
        rw [← abs_of_pos hl, ← abs_mul, ← mul_assoc, abs_of_pos hl]
        exact h1
      have h4 := Real.add_one_le_exp (K * (1 - l))
      have h5 : c * Real.exp (K * (1 - l)) = 1 := by
        rw [hcdef, ← Real.exp_add]
        ring_nf
        exact Real.exp_zero
      refine abs_le.1 ?_
      show |c / l * (l * x.2 * r (x.1, l * x.2))| ≤ 1
      rw [show c / l * (l * x.2 * r (x.1, l * x.2)) = c * (x.2 * r (x.1, l * x.2)) by
        field_simp, abs_mul, abs_of_pos hc, ← h5]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      nlinarith
    · exact (scaleSnd_injective hcl).comp_injOn
        (h.injOn.comp (scaleSnd_injective hl.ne').injOn hN)
    · rw [((scaleSnd (c / l)).hasFDerivAt.comp x ((hf.differentiable (by simp) _).hasFDerivAt.comp x
        (scaleSnd l).hasFDerivAt)).fderiv]
      exact (scaleSnd_injective hcl).comp
        ((h.immersion _ (hN x hx)).comp (scaleSnd_injective hl.ne'))
    · simp [scaleSnd]

/-- **Widening a strip.**  A strip embedded in the strip over `T` along the centre line is widened,
through such strips, to one of full width with the same centre line.  The distances from the
centre line are those at parameters in a compact set `C`, as when `T` is compact or the strip
closes up. -/
theorem IsSubStrip.exists_widening {f : ℝ × ℝ → ℝ × ℝ} (h : IsSubStrip T f) (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ t, (f (t, 0)).2 = 0) (hT : IsPreconnected T) {C : Set ℝ} (hC : IsCompact C)
    (hfC : ∀ t ∈ T, ∃ c ∈ C, (fun s => (f (t, s)).2) = fun s => (f (c, s)).2) :
    ∃ (σ : ℝ) (H : ℝ → ℝ × ℝ → ℝ × ℝ), |σ| = 1 ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => H q.1 q.2) ∧ (∀ u, IsSubStrip T (H u)) ∧
      (∀ x, H 0 x = f x) ∧ (∀ x, H 1 x = ((f (x.1, 0)).1, x.2 * σ)) ∧
      (∀ u x, ∃ l ∈ Icc (0 : ℝ) 1, (H u x).1 = (f (x.1, l * x.2)).1) ∧
      ∀ k : ℝ, (∀ x, f (x.1 + 1, x.2) = f x + (k, 0)) →
        ∀ u x, H u (x.1 + 1, x.2) = H u x + (k, 0) := by
  obtain ⟨r, hr, hfr, -⟩ := QuantisationTheory.BVBFV.exists_eq_smul_of_zero_at_zero
    (F := fun x : ℝ × ℝ => (f x).2) (by fun_prop) h0
  obtain ⟨p, rfl⟩ : ∃ p : ℝ × ℝ → ℝ, f = fun x => (p x, x.2 * r x) :=
    ⟨fun x => (f x).1, funext fun x => Prod.ext rfl (hfr x)⟩
  have hp : ContDiff ℝ ∞ p := hf.fst
  -- the slopes across the centre line depend on the distances from it only
  have hrr : ∀ t t', ((fun s => s * r (t, s)) = fun s => s * r (t', s)) → ∀ s,
      r (t, s) = r (t', s) := fun t t' ht => congrFun (Continuous.ext_on
    (dense_compl_singleton (0 : ℝ)) (by fun_prop) (by fun_prop) fun s hs =>
      mul_left_cancel₀ hs (congrFun ht s))
  obtain ⟨K, hK⟩ := (hC.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    hr.continuous.continuousOn
  have hne : ∀ t ∈ T, r (t, 0) ≠ 0 := fun t ht hrt => by
    have h1 := (hp.differentiable (by simp) (t, 0)).hasFDerivAt.prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((t, 0) : ℝ × ℝ))).mul
        (hr.differentiable (by simp) (t, 0)).hasFDerivAt)
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (fun x => (p x, x.2 * r x)) (t, 0) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))).1
        (h.immersion (t, 0) ⟨ht, by simp⟩) (0, 1)
    have h2 : fderiv ℝ (fun x => (p x, x.2 * r x)) (t, 0) v = (0, 1) := hv
    have h3 : fderiv ℝ (fun x => (p x, x.2 * r x)) (t, 0) = _ := h1.fderiv
    rw [h3] at h2
    simpa [hrt] using congrArg Prod.snd h2
  obtain ⟨σ, hσ, hσr⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ t ∈ T, 0 < σ * r (t, 0) := by
    have h1 : IsPreconnected ((fun t => r (t, 0)) '' T) :=
      hT.image _ (hr.continuous.comp (by fun_prop)).continuousOn
    rcases h1.subset_or_subset isOpen_Ioi isOpen_Iio (Set.disjoint_left.2 fun x hx hx' =>
      lt_asymm (α := ℝ) (a := 0) hx hx') (by
        rintro _ ⟨t, ht, rfl⟩
        exact (hne t ht).lt_or_gt.symm) with h2 | h2
    · exact ⟨1, by simp, fun t ht => by simpa using h2 (mem_image_of_mem _ ht)⟩
    · exact ⟨-1, by simp, fun t ht => by simpa using h2 (mem_image_of_mem _ ht)⟩
  refine ⟨σ, Skein.widen p r K σ, hσ, contDiff_widen hp hr K σ, h.widen hp hr (fun x hx => ?_) hσ
    hσr, widen_zero p r K σ, widen_one p r K σ, fun u x => ⟨shrink u,
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, rfl⟩, fun k hk u x => ?_⟩
  · obtain ⟨c, hc, hcx⟩ := hfC x.1 hx.1
    rw [show r x = r (c, x.2) from hrr x.1 c hcx x.2]
    exact hK (c, x.2) ⟨hc, hx.2⟩
  · have h1 : ∀ s, r (x.1 + 1, s) = r (x.1, s) := hrr _ _ (funext fun s => by
      simpa using congrArg Prod.snd (hk (x.1, s)))
    have h2 : ∀ s, p (x.1 + 1, s) = p (x.1, s) + k := fun s => congrArg Prod.fst (hk (x.1, s))
    simp [Skein.widen, h1, h2]

end MixedLemmas.Skein
