/-
A height function whose regular levels meet a hypersurface along two given walls.
-/
import Canon.Lemmas.Supplements.FilledBordism.SeamFunction

/-!
# Heights with two walls

Let a hypersurface `K` with a two-sided collar in a manifold be cut by two walls, the zero sets of
two functions `w₀` and `w₁`.  Then the manifold has a height function whose level `-3/2` is the
graph of `-w₀` over the part of `K` where `w₀` is negative, and whose level `3/2` is that of `-w₁`,
on the positive side of `K`.

## Main definitions and results

* `Supplements.IsCornerHeight κ w₀ w₁ u`: the height `u` is given by `w₀` and `w₁`.
* `Supplements.exists_isCornerHeight`: the height function exists.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

section Steps

/-- A smooth function that is the identity from `-1/16` on and `-h` up to `-1/8`. -/
def foldStep (h : ℝ) : ℝ := h * (1 - 2 * Real.smoothTransition (-16 * h - 1))

theorem contDiff_foldStep : ContDiff ℝ ∞ foldStep := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold foldStep
  fun_prop

theorem foldStep_of_ge {h : ℝ} (hh : -1 / 16 ≤ h) : foldStep h = h := by
  unfold foldStep
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem foldStep_of_le {h : ℝ} (hh : h ≤ -1 / 8) : foldStep h = -h := by
  unfold foldStep
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem abs_foldStep_le (h : ℝ) : |foldStep h| ≤ |h| := by
  unfold foldStep
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg h) (abs_le.2 ?_)
  have h0 := Real.smoothTransition.nonneg (-16 * h - 1)
  have h1 := Real.smoothTransition.le_one (-16 * h - 1)
  constructor <;> linarith

theorem neg_le_foldStep (h : ℝ) : -1 / 8 ≤ foldStep h := by
  rcases le_total h (-1 / 8) with h1 | h1
  · rw [foldStep_of_le h1]
    linarith
  rcases le_total (-1 / 16) h with h2 | h2
  · rw [foldStep_of_ge h2]
    linarith
  · have h3 : |h| ≤ 1 / 8 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith [(abs_le.1 ((abs_foldStep_le h).trans h3)).1]

/-- A smooth function that is `3/2 - t` up to `3/4` and `0` from `1` on. -/
def rampStep (t : ℝ) : ℝ := (3 / 2 - t) * Real.smoothTransition (4 - 4 * t)

theorem contDiff_rampStep : ContDiff ℝ ∞ rampStep := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold rampStep
  fun_prop

theorem rampStep_of_le {t : ℝ} (h : t ≤ 3 / 4) : rampStep t = 3 / 2 - t := by
  unfold rampStep
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem rampStep_of_ge {t : ℝ} (h : 1 ≤ t) : rampStep t = 0 := by
  unfold rampStep
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem rampStep_mem_Icc {t : ℝ} (h : 3 / 4 ≤ t) : rampStep t ∈ Icc 0 (3 / 4) := by
  rcases le_total 1 t with h1 | h1
  · rw [rampStep_of_ge h1]
    norm_num
  · have h2 := Real.smoothTransition.nonneg (4 - 4 * t)
    have h3 := Real.smoothTransition.le_one (4 - 4 * t)
    unfold rampStep
    constructor <;> nlinarith

end Steps

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K N : Type*} [TopologicalSpace K]
  [ChartedSpace H K] [TopologicalSpace N] [ChartedSpace H' N]

/-- In the two-sided collar `κ` the height `u` is the sum of `w₀` and the coordinate, less `3/2`,
where the sum is small, and the negative of this for `w₁`.  Elsewhere it is small. -/
structure IsCornerHeight (κ : ℝ × K → N) (w₀ w₁ : K → ℝ) (u : N → ℝ) : Prop where
  eq_zero x : x ∉ range κ → u x = 0
  eq₀ p : w₀ p.2 + foldStep p.1 < 3 / 4 → u (κ p) = w₀ p.2 + foldStep p.1 - 3 / 2
  eq₁ p : w₁ p.2 + foldStep p.1 < 3 / 4 → u (κ p) = 3 / 2 - (w₁ p.2 + foldStep p.1)
  abs_apply_le p : 3 / 4 ≤ w₀ p.2 + foldStep p.1 → 3 / 4 ≤ w₁ p.2 + foldStep p.1 → |u (κ p)| ≤ 3 / 4

/-- The height function exists. -/
theorem exists_isCornerHeight [CompactSpace K] [T2Space N] {κ : ℝ × K → N} {w₀ w₁ : K → ℝ}
    (hd : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod I) J ∞ κ) (hi : Injective κ) (h : IsSidePair I w₀ w₁) :
    ∃ u : N → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ u ∧ IsCornerHeight κ w₀ w₁ u := by
  let g : ℝ × K → ℝ := fun p =>
    rampStep (w₁ p.2 + foldStep p.1) - rampStep (w₀ p.2 + foldStep p.1)
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × K => foldStep p.1 :=
    contDiff_foldStep.contMDiff.comp contMDiff_fst
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ g :=
    (contDiff_rampStep.contMDiff.comp ((h.contMDiff₁.comp contMDiff_snd).add hψ)).sub
      (contDiff_rampStep.contMDiff.comp ((h.contMDiff₀.comp contMDiff_snd).add hψ))
  have h2 : ∀ t, rampStep (2 + foldStep t) = 0 := fun t =>
    rampStep_of_ge (by linarith [neg_le_foldStep t])
  refine ⟨extend κ g 0, Manifold.contMDiff_extend_zero hd hi hg
    (isCompact_Icc.prod isCompact_univ : IsCompact (Icc (-3 : ℝ) 3 ×ˢ univ)) fun p hp => ?_,
    fun x hx => extend_apply' _ _ _ hx, fun p hp => ?_, fun p hp => ?_, fun p hp₀ hp₁ => ?_⟩
  · have h3 : 3 ≤ foldStep p.1 := by
      by_contra! h3
      refine hp ⟨?_, trivial⟩
      rcases le_total p.1 (-1 / 8) with h4 | h4
      · rw [foldStep_of_le h4] at h3
        constructor <;> linarith
      · rcases le_total (-1 / 16) p.1 with h5 | h5
        · rw [foldStep_of_ge h5] at h3
          constructor <;> linarith
        · constructor <;> linarith
    have h4 := (abs_le.1 (h.abs_le₀ p.2)).1
    have h5 := (abs_le.1 (h.abs_le₁ p.2)).1
    show rampStep _ - rampStep _ = 0
    rw [rampStep_of_ge (by linarith), rampStep_of_ge (by linarith), sub_zero]
  · rw [hi.extend_apply]
    have h3 : w₁ p.2 = 2 := (h.eq_two p.2).resolve_left fun h3 => by
      linarith [neg_le_foldStep p.1]
    show rampStep _ - rampStep _ = _
    rw [h3, h2, rampStep_of_le hp.le]
    ring
  · rw [hi.extend_apply]
    have h3 : w₀ p.2 = 2 := (h.eq_two p.2).resolve_right fun h3 => by
      linarith [neg_le_foldStep p.1]
    show rampStep _ - rampStep _ = _
    rw [h3, h2, rampStep_of_le hp.le]
    ring
  · rw [hi.extend_apply, abs_le]
    have h3 := rampStep_mem_Icc hp₀
    have h4 := rampStep_mem_Icc hp₁
    constructor
    · show -(3 / 4) ≤ rampStep _ - rampStep _
      linarith [h3.2, h4.1]
    · show rampStep _ - rampStep _ ≤ 3 / 4
      linarith [h3.1, h4.2]

section Levels

variable {κ : ℝ × K → N} {w₀ w₁ : K → ℝ} {u : N → ℝ}

omit [TopologicalSpace K] [ChartedSpace H K] [TopologicalSpace N] [ChartedSpace H' N] in
/-- The two walls may be exchanged. -/
theorem IsCornerHeight.neg (h : IsCornerHeight κ w₀ w₁ u) : IsCornerHeight κ w₁ w₀ (-u) where
  eq_zero x hx := neg_eq_zero.2 (h.eq_zero x hx)
  eq₀ p hp := (congrArg Neg.neg (h.eq₁ p hp)).trans (neg_sub _ _)
  eq₁ p hp := (congrArg Neg.neg (h.eq₀ p hp)).trans (neg_sub _ _)
  abs_apply_le p h₀ h₁ := (abs_neg _).trans_le (h.abs_apply_le p h₁ h₀)

omit [TopologicalSpace K] [ChartedSpace H K] [TopologicalSpace N] [ChartedSpace H' N] in
/-- On the positive side of the hypersurface the part above `-3/2` is the part above the graph of
`-w₀`. -/
theorem IsCornerHeight.le_apply_iff (h : IsCornerHeight κ w₀ w₁ u) {p : ℝ × K} (hp : 0 ≤ p.1) :
    -(3 / 2) ≤ u (κ p) ↔ 0 ≤ w₀ p.2 + p.1 := by
  have hψ := foldStep_of_ge (h := p.1) (by linarith)
  have h₀ := h.eq₀ p
  have h₁ := h.eq₁ p
  have h₂ := h.abs_apply_le p
  rw [hψ] at h₀ h₁ h₂
  rcases lt_or_ge (w₀ p.2 + p.1) (3 / 4) with h3 | h3
  · rw [h₀ h3]
    constructor <;> intro <;> linarith
  · refine iff_of_true ?_ (by linarith)
    rcases lt_or_ge (w₁ p.2 + p.1) (3 / 4) with h4 | h4
    · rw [h₁ h4]
      linarith
    · linarith [(abs_le.1 (h₂ h3 h4)).1]

omit [TopologicalSpace K] [ChartedSpace H K] [TopologicalSpace N] [ChartedSpace H' N] in
/-- On the positive side of the hypersurface the part below `3/2` is the part above the graph of
`-w₁`. -/
theorem IsCornerHeight.apply_le_iff (h : IsCornerHeight κ w₀ w₁ u) {p : ℝ × K} (hp : 0 ≤ p.1) :
    u (κ p) ≤ 3 / 2 ↔ 0 ≤ w₁ p.2 + p.1 :=
  neg_le_neg_iff.symm.trans (h.neg.le_apply_iff hp)

end Levels

section Critical

/-- The differential of the sum of a function on `K` and the folded coordinate. -/
theorem hasMFDerivAt_add_foldStep {w : K → ℝ} {p : ℝ × K} {D : E →L[ℝ] ℝ}
    (hw : HasMFDerivAt I 𝓘(ℝ, ℝ) w p.2 D) :
    HasMFDerivAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (fun q : ℝ × K => w q.2 + foldStep q.1) p
      (D.comp (ContinuousLinearMap.snd ℝ ℝ E) +
        deriv foldStep p.1 • ContinuousLinearMap.fst ℝ ℝ E) := by
  have h1 := hw.comp p (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I) p)
  have h2 := (contDiff_foldStep.differentiable (by simp)
    p.1).hasDerivAt.hasFDerivAt.hasMFDerivAt.comp p (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I) p)
  exact (h1.add h2).congr_mfderiv
    (ContinuousLinearMap.ext fun v => congrArg (D v.2 + ·) (mul_comm v.1 (deriv foldStep p.1)))

/-- Where the sum of the folded coordinate and a function without small critical values is small,
it is not critical. -/
theorem exists_fderiv_ne_zero {a t : ℝ} {D : E →L[ℝ] ℝ} (h : |a + foldStep t| ≤ 1 / 2)
    (hD : |a| < 1 → ∃ v, D v ≠ 0) :
    ∃ v : ℝ × E, (D.comp (ContinuousLinearMap.snd ℝ ℝ E) +
      deriv foldStep t • ContinuousLinearMap.fst ℝ ℝ E) v ≠ 0 := by
  by_cases h0 : deriv foldStep t = 0
  · have h1 : t ∈ Icc (-1 / 8) (-1 / 16) := by
      constructor <;> by_contra! h1
      · have h2 : foldStep =ᶠ[𝓝 t] fun h => -h := by
          filter_upwards [Iio_mem_nhds h1] with s hs using foldStep_of_le hs.le
        simp [h2.deriv_eq] at h0
      · have h2 : foldStep =ᶠ[𝓝 t] fun h => h := by
          filter_upwards [Ioi_mem_nhds h1] with s hs using foldStep_of_ge hs.le
        simp [h2.deriv_eq] at h0
    have h2 : |t| ≤ 1 / 8 := abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have h3 := abs_le.1 ((abs_foldStep_le t).trans h2)
    have h4 := abs_le.1 h
    obtain ⟨v, hv⟩ := hD (abs_lt.2 ⟨by linarith, by linarith⟩)
    exact ⟨(0, v), by simpa using hv⟩
  · exact ⟨(1, 0), by simpa using h0⟩

variable {κ : ℝ × K → N} {w₀ w₁ : K → ℝ} {u : N → ℝ}

omit [TopologicalSpace N] in
/-- Where the height is close to `-3/2`, its differential is that of the sum of `w₀` and the folded
coordinate. -/
theorem IsCornerHeight.hasMFDerivAt_comp (h : IsCornerHeight κ w₀ w₁ u) (hw : Continuous w₀)
    {p : ℝ × K} (hp : w₀ p.2 + foldStep p.1 < 3 / 4) {D : E →L[ℝ] ℝ}
    (hD : HasMFDerivAt I 𝓘(ℝ, ℝ) w₀ p.2 D) :
    HasMFDerivAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (u ∘ κ) p
      (D.comp (ContinuousLinearMap.snd ℝ ℝ E) +
        deriv foldStep p.1 • ContinuousLinearMap.fst ℝ ℝ E) := by
  have h1 := (hasMFDerivAt_add_foldStep hD).sub
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ).prod I) (I' := 𝓘(ℝ, ℝ)) (3 / 2 : ℝ) p)
  refine (h1.congr_mfderiv (sub_zero _)).congr_of_eventuallyEq ?_
  have h2 : Continuous fun q : ℝ × K => w₀ q.2 + foldStep q.1 :=
    (hw.comp continuous_snd).add (contDiff_foldStep.continuous.comp continuous_fst)
  filter_upwards [(isOpen_lt h2 continuous_const).mem_nhds hp] with q hq using h.eq₀ q hq

omit [TopologicalSpace K] [TopologicalSpace N] in
/-- Where the height lies between `1` and `2`, up to its sign, it is close to one of the walls. -/
theorem IsCornerHeight.exists_side (h : IsCornerHeight κ w₀ w₁ u) {x : N} (hx : |u x| ∈ Icc 1 2) :
    ∃ p, κ p = x ∧ (|w₀ p.2 + foldStep p.1| ≤ 1 / 2 ∨ |w₁ p.2 + foldStep p.1| ≤ 1 / 2) := by
  obtain ⟨p, rfl⟩ : x ∈ range κ := by
    by_contra h1
    rw [h.eq_zero x h1, abs_zero] at hx
    linarith [hx.1]
  refine ⟨p, rfl, ?_⟩
  rcases lt_or_ge (w₀ p.2 + foldStep p.1) (3 / 4) with h₀ | h₀
  · rw [h.eq₀ p h₀, abs_of_neg (by linarith)] at hx
    exact .inl (abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  rcases lt_or_ge (w₁ p.2 + foldStep p.1) (3 / 4) with h₁ | h₁
  · rw [h.eq₁ p h₁, abs_of_pos (by linarith)] at hx
    exact .inr (abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  · linarith [hx.1, h.abs_apply_le p h₀ h₁]

omit [TopologicalSpace K] [ChartedSpace H K] in
theorem mfderiv_neg_apply (u : N → ℝ) (x : N) (v : TangentSpace J x) :
    @Eq ℝ (mfderiv J 𝓘(ℝ, ℝ) (-u) x v) (-(mfderiv J 𝓘(ℝ, ℝ) u x v : ℝ)) :=
  DFunLike.congr_fun (mfderiv_neg (I := J) (f := u) (x := x)) v

/-- The differential of a height in the collar. -/
theorem mfderiv_comp_collar (hd : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod I) J ∞ κ) {g : N → ℝ}
    (hg : ContMDiff J 𝓘(ℝ, ℝ) ∞ g) {p : ℝ × K} {D : ℝ × E →L[ℝ] ℝ}
    (hD : HasMFDerivAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (g ∘ κ) p D) (v : ℝ × E) :
    mfderiv J 𝓘(ℝ, ℝ) g (κ p) (mfderiv (𝓘(ℝ, ℝ).prod I) J κ p v) = D v :=
  (mfderiv_comp_apply p (hg.mdifferentiableAt (by simp)) ((hd p).mdifferentiableAt (by simp))
    v).symm.trans (congrArg (fun A => A v) hD.mfderiv)

section Wall

variable (hd : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod I) J ∞ κ) (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u)
  (h : IsCornerHeight κ w₀ w₁ u) (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w₀) {p : ℝ × K}
  (hp : |w₀ p.2 + foldStep p.1| ≤ 1 / 2)
  (hne : |w₀ p.2| < 1 → ∃ v, mfderiv I 𝓘(ℝ, ℝ) w₀ p.2 v ≠ (0 : ℝ))

include hd hu h hw hp hne

/-- The height has no critical points close to the first wall. -/
theorem IsCornerHeight.exists_mfderiv_ne_zero_of_wall :
    ∃ v : TangentSpace J (κ p), mfderiv J 𝓘(ℝ, ℝ) u (κ p) v ≠ (0 : ℝ) := by
  obtain ⟨v, hv⟩ := exists_fderiv_ne_zero (E := E) (D := mfderiv I 𝓘(ℝ, ℝ) w₀ p.2) hp hne
  exact ⟨mfderiv (𝓘(ℝ, ℝ).prod I) J κ p v, (mfderiv_comp_collar hd hu (h.hasMFDerivAt_comp
    hw.continuous (by linarith [(abs_le.1 hp).2]) (hw.mdifferentiableAt (by simp)).hasMFDerivAt)
      v).trans_ne hv⟩

/-- Close to the first wall the hypersurface and the levels of the height are transverse. -/
theorem IsCornerHeight.exists_mfderiv_eq_zero_of_wall {f : N → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f)
    (hfκ : ∀ p, f (κ p) = clampStep p.1) (h0 : p.1 = 0) :
    ∃ v : TangentSpace J (κ p), mfderiv J 𝓘(ℝ, ℝ) f (κ p) v ≠ (0 : ℝ) ∧
      mfderiv J 𝓘(ℝ, ℝ) u (κ p) v = (0 : ℝ) := by
  have h1 : deriv foldStep p.1 = 1 := by
    have h2 : foldStep =ᶠ[𝓝 p.1] fun h => h := by
      filter_upwards [Ioi_mem_nhds (show (-1 / 16 : ℝ) < p.1 by rw [h0]; norm_num)] with s hs
        using foldStep_of_ge (le_of_lt hs)
    rw [h2.deriv_eq, deriv_id'']
  have h3 : HasDerivAt clampStep 1 p.1 := h0 ▸ hasDerivAt_clampStep_zero
  rw [h0, foldStep_of_ge (by norm_num), add_zero] at hp
  let D : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) w₀ p.2
  obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := hne (hp.trans_lt (by norm_num))
  let y : ℝ × E := (1, -(D v)⁻¹ • v)
  refine ⟨mfderiv (𝓘(ℝ, ℝ).prod I) J κ p y, ?_, ?_⟩
  · have h4 : f ∘ κ = clampStep ∘ Prod.fst := funext hfκ
    have h5 := h3.hasFDerivAt.hasMFDerivAt.comp p
      (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I) p)
    refine (mfderiv_comp_collar (D := (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).comp
      (ContinuousLinearMap.fst ℝ ℝ E)) hd hf (h4 ▸ h5) y).trans_ne ?_
    exact (one_mul (1 : ℝ)).trans_ne one_ne_zero
  · refine (mfderiv_comp_collar hd hu (h.hasMFDerivAt_comp (D := D)
      hw.continuous ?_ (hw.mdifferentiableAt (by simp)).hasMFDerivAt) y).trans ?_
    · rw [h0, foldStep_of_ge (by norm_num), add_zero]
      linarith [(abs_le.1 hp).2]
    · have h4 : D (-(D v)⁻¹ • v) + deriv foldStep p.1 * 1 = 0 := by
        rw [h1, map_smul, smul_eq_mul, neg_mul, inv_mul_cancel₀ hv]
        norm_num
      exact h4

end Wall

variable (hd : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod I) J ∞ κ) (hw : IsSidePair I w₀ w₁)
  (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (h : IsCornerHeight κ w₀ w₁ u)

include hd hw hu h

/-- The height has no critical points between `1` and `2`, up to its sign. -/
theorem IsCornerHeight.exists_mfderiv_ne_zero {x : N} (hx : |u x| ∈ Icc 1 2) :
    ∃ v : TangentSpace J x, mfderiv J 𝓘(ℝ, ℝ) u x v ≠ (0 : ℝ) := by
  obtain ⟨p, rfl, h₀ | h₁⟩ := h.exists_side hx
  · exact h.exists_mfderiv_ne_zero_of_wall hd hu hw.contMDiff₀ h₀ (hw.mfderiv_ne_zero₀ p.2)
  · obtain ⟨v, hv⟩ := h.neg.exists_mfderiv_ne_zero_of_wall hd hu.neg hw.contMDiff₁ h₁
      (hw.mfderiv_ne_zero₁ p.2)
    exact ⟨v, fun h2 => hv ((mfderiv_neg_apply u _ v).trans (neg_eq_zero.2 h2))⟩

/-- Between `1` and `2`, up to its sign, the levels of the height are transverse to the
hypersurface. -/
theorem IsCornerHeight.exists_mfderiv_eq_zero {f : N → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f)
    (hfκ : ∀ p, f (κ p) = clampStep p.1) {x : N} (h0 : f x = 0) (hx : |u x| ∈ Icc 1 2) :
    ∃ v : TangentSpace J x, mfderiv J 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ) ∧
      mfderiv J 𝓘(ℝ, ℝ) u x v = (0 : ℝ) := by
  obtain ⟨p, rfl, hp⟩ := h.exists_side hx
  have h1 : p.1 = 0 := clampStep_eq_zero_iff.1 ((hfκ p).symm.trans h0)
  rcases hp with h₀ | h₁
  · exact h.exists_mfderiv_eq_zero_of_wall hd hu hw.contMDiff₀ h₀ (hw.mfderiv_ne_zero₀ p.2) hf
      hfκ h1
  · obtain ⟨v, hv, hv'⟩ := h.neg.exists_mfderiv_eq_zero_of_wall hd hu.neg hw.contMDiff₁ h₁
      (hw.mfderiv_ne_zero₁ p.2) hf hfκ h1
    exact ⟨v, hv, neg_eq_zero.1 ((mfderiv_neg_apply u _ v).symm.trans hv')⟩

end Critical

end Supplements

end
