/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Skein.EndNormal.Straight

/-!
# A straight end run through at constant speed

A rectangle of a boundary tangle which leaves its end along a straight ribbon of a chart at the
boundary, over a segment orthogonal to the boundary line run through with positive speed, can
be moved, by an isotopy of the tangle inside the ribbon, so that the segment is run through at
constant speed near the end.

## Main results

* `Skein.KRel.exists_contDiff_linear_start`: a smooth function with positive derivative which
  is linear near `0` and a given function farther on.
* `Skein.KRel.exists_isotopicB_endWindow_linear`: the isotopy to constant speed.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-- **A linear start.**  Let `X₀` be smooth with `X₀ 0 = 0` and derivative at least `κ > 0` on
`[0, w]`, and let `0 < v`.  Then there is a smooth function `X₁` which is `τ ↦ κ * τ` up to
`v / 2` and `X₀` from `v` on, lies between `κ * τ` and `X₀ τ` on `[0, w]`, and has derivative at
least `κ` on `[0, w]`. -/
theorem exists_contDiff_linear_start {X₀ : ℝ → ℝ} (hX : ContDiff ℝ ∞ X₀) (hX0 : X₀ 0 = 0)
    {w κ : ℝ} (hder : ∀ τ ∈ Icc (0 : ℝ) w, κ ≤ deriv X₀ τ) {v : ℝ} (hv : 0 < v) :
    ∃ X₁ : ℝ → ℝ, ContDiff ℝ ∞ X₁ ∧ (∀ τ, τ ≤ v / 2 → X₁ τ = κ * τ) ∧
      (∀ τ, v ≤ τ → X₁ τ = X₀ τ) ∧ (∀ τ ∈ Icc (0 : ℝ) w, κ * τ ≤ X₁ τ ∧ X₁ τ ≤ X₀ τ) ∧
      ∀ τ ∈ Icc (0 : ℝ) w, κ ≤ deriv X₁ τ := by
  have hab : v / 2 < v := by linarith
  set sw : ℝ → ℝ := MonotoneInterpolation.switch (v / 2) v with hsw
  have hswc : ContDiff ℝ ∞ sw := MonotoneInterpolation.contDiff_switch _ _
  have hsw0 : ∀ τ, 0 ≤ sw τ := MonotoneInterpolation.switch_nonneg _ _
  have hsw1 : ∀ τ, sw τ ≤ 1 := MonotoneInterpolation.switch_le_one _ _
  -- `X₀` lies above the line of slope `κ` on `[0, w]`
  have hge : ∀ τ ∈ Icc (0 : ℝ) w, κ * τ ≤ X₀ τ := by
    intro τ hτ
    have hmono : MonotoneOn (fun t => X₀ t - κ * t) (Icc (0 : ℝ) w) := by
      have hXc := hX.continuous
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 w) (by fun_prop)
        (fun t _ => ((hX.differentiable (by simp) t).sub
          ((differentiable_id t).const_mul κ)).differentiableWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun t => X₀ t - κ * t) (deriv X₀ t - κ * 1) t :=
        (hX.differentiable (by simp) t).hasDerivAt.sub ((hasDerivAt_id t).const_mul κ)
      rw [hd.deriv]
      linarith [hder t ⟨ht.1.le, ht.2.le⟩]
    have h := hmono ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ hτ.1
    simp only [hX0, mul_zero, sub_zero] at h
    linarith
  refine ⟨fun τ => (1 - sw τ) * (κ * τ) + sw τ * X₀ τ, by fun_prop, fun τ hτ => ?_,
    fun τ hτ => ?_, fun τ hτ => ⟨?_, ?_⟩, fun τ hτ => ?_⟩
  · simp only [hsw, MonotoneInterpolation.switch_of_le hab hτ, sub_zero, one_mul, zero_mul,
      add_zero]
  · simp only [hsw, MonotoneInterpolation.switch_of_ge hab hτ, sub_self, zero_mul, one_mul,
      zero_add]
  · nlinarith [hge τ hτ, hsw0 τ, hsw1 τ]
  · nlinarith [hge τ hτ, hsw0 τ, hsw1 τ]
  · have hswd : HasDerivAt sw (deriv sw τ) τ := (hswc.differentiable (by simp) τ).hasDerivAt
    have hXd : HasDerivAt X₀ (deriv X₀ τ) τ := (hX.differentiable (by simp) τ).hasDerivAt
    have hd : HasDerivAt (fun τ => (1 - sw τ) * (κ * τ) + sw τ * X₀ τ)
        ((0 - deriv sw τ) * (κ * τ) + (1 - sw τ) * (κ * 1) +
          (deriv sw τ * X₀ τ + sw τ * deriv X₀ τ)) τ :=
      (((hasDerivAt_const τ (1 : ℝ)).sub hswd).mul ((hasDerivAt_id τ).const_mul κ)).add
        (hswd.mul hXd)
    rw [hd.deriv]
    have h1 : 0 ≤ deriv sw τ := MonotoneInterpolation.deriv_switch_nonneg hab τ
    nlinarith [hge τ hτ, hder τ hτ, hsw0 τ, hsw1 τ, mul_nonneg h1 (sub_nonneg.2 (hge τ hτ)),
      mul_nonneg (hsw0 τ) (sub_nonneg.2 (hder τ hτ))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **A straight end is run through at constant speed.**  Let the rectangle `j` leave its end
`e` along the ribbon of constant height `z₀` over the segment of the chart `ψ × f` orthogonal
to the boundary line at `(0, y₀)`, run through by `X₀` with positive derivative, as far as the
distance `w`.  Then the tangle is isotopic to one whose rectangle `j` leaves the end along the
same ribbon at a constant speed `κ > 0`, as far as a distance `w₁`; the new parametrisation is
the old one at the parameters of the rectangle `j` at a distance more than `v₀` from the end,
and on the other rectangles. -/
theorem exists_isotopicB_endWindow_linear [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) (hp : IsTangleParam I (I.boundary S) c a) {j : Fin m} {e : Bool}
    {w y₀ z₀ : ℝ} {X₀ : ℝ → ℝ} (hw : 0 < w) (hw1 : w < 1)
    (hwin : ∀ τ ∈ Icc (0 : ℝ) w, ∀ s ∈ Icc (-1 : ℝ) 1,
      a j (fromEnd e τ, s) = halfChart ψ f ((X₀ τ, y₀), z₀ + s / 4))
    (hX : ContDiff ℝ ∞ X₀) (hX0 : X₀ 0 = 0) (hder : ∀ τ ∈ Icc (0 : ℝ) w, 0 < deriv X₀ τ)
    (hy₀ : |y₀| ≤ 3) (hz₀ : |z₀| ≤ 11 / 4) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    ∃ (a₁ : Fin m → ℝ × ℝ → S × ℝ) (h₁ : IsTangleParam I (I.boundary S) c a₁) (w₁ κ : ℝ),
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h₁ σ)) ∧
      0 < w₁ ∧ w₁ ≤ w ∧ 0 < κ ∧
      (∀ τ ∈ Icc (0 : ℝ) w₁, ∀ s ∈ Icc (-1 : ℝ) 1,
        a₁ j (fromEnd e τ, s) = halfChart ψ f ((κ * τ, y₀), z₀ + s / 4)) ∧
      (∀ j' p, (j' = j → v₀ < fromEnd e p.1) → a₁ j' p = a j' p) ∧
      ∀ j', ∀ p ∈ bandRect, a₁ j' p = a j' p ∨ (a₁ j' p).1 ∈ ψ '' standardHalfDisc := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) w := ⟨le_rfl, hw.le⟩
  set κ : ℝ := deriv X₀ 0 / 2 with hκ
  have hκpos : 0 < κ := half_pos (hder 0 h00)
  -- a window along which the speed is at least `κ` and the segment stays in the box
  have hev₁ : ∀ᶠ τ in 𝓝 (0 : ℝ), κ < deriv X₀ τ ∧ X₀ τ < 3 := by
    have h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), κ < deriv X₀ τ :=
      continuousAt_const.eventually_lt (hX.continuous_deriv (by simp)).continuousAt
        (by rw [hκ]; linarith [hder 0 h00])
    have h2 : ∀ᶠ τ in 𝓝 (0 : ℝ), X₀ τ < 3 :=
      hX.continuous.continuousAt.eventually (gt_mem_nhds (by rw [hX0]; norm_num))
    exact h1.and h2
  obtain ⟨r₁, hr₁, hgood⟩ := exists_pos_forall_Icc_of_eventually hev₁
  set w' : ℝ := min w r₁ with hw'
  have hw'pos : 0 < w' := lt_min hw hr₁
  have hw'w : w' ≤ w := min_le_left _ _
  have hsubw : Icc (0 : ℝ) w' ⊆ Icc (0 : ℝ) w := Icc_subset_Icc le_rfl hw'w
  have hsubr : ∀ τ ∈ Icc (0 : ℝ) w', τ ∈ Icc (0 : ℝ) r₁ := fun τ hτ =>
    ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
  have hderκ : ∀ τ ∈ Icc (0 : ℝ) w', κ ≤ deriv X₀ τ := fun τ hτ => (hgood τ (hsubr τ hτ)).1.le
  -- the box about the end
  have hend : ∀ s ∈ Icc (-1 : ℝ) 1,
      a j (fromEnd e 0, s) = halfChart ψ f ((0, y₀), z₀ + s / 4) := by
    intro s hs
    rw [hwin 0 h00 s hs, hX0]
  obtain ⟨η, hη, hηbox⟩ := exists_pos_forall_eq_endWindow hψ.1.continuous hf.1.continuous hp j e
    hw'pos hend
  have hev₂ : ∀ᶠ τ in 𝓝 (0 : ℝ), |X₀ τ| ≤ η := by
    have h1 : ContinuousAt (fun τ => |X₀ τ|) 0 := hX.continuous.abs.continuousAt
    have h2 : |X₀ 0| < η := by simpa [hX0] using hη
    exact (h1.eventually_lt continuousAt_const h2).mono fun τ hτ => hτ.le
  obtain ⟨r₂, hr₂, hnear₀⟩ := exists_pos_forall_Icc_of_eventually hev₂
  set v : ℝ := min (min (w' / 2) v₀) r₂ with hv
  have hvpos : 0 < v := lt_min (lt_min (by positivity) hv₀) hr₂
  have hvw' : v < w' := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hvv₀ : v ≤ v₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hvr₂ : v ≤ r₂ := min_le_right _ _
  obtain ⟨X₁, hX₁, hX₁lin, hX₁far, hX₁between, hX₁der⟩ :=
    exists_contDiff_linear_start hX hX0 hderκ hvpos
  -- the family
  set X : ℝ → ℝ → ℝ := fun u τ => X₀ τ + u * (X₁ τ - X₀ τ) with hXdef
  have hX00 : X 0 = X₀ := by
    funext τ
    simp [hXdef]
  have hXu : ∀ u : ℝ, ContDiff ℝ ∞ (X u) := fun u => by
    show ContDiff ℝ ∞ fun τ => X₀ τ + u * (X₁ τ - X₀ τ)
    fun_prop
  have hXuder : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) w', κ ≤ deriv (X u) τ := by
    intro u hu τ hτ
    have hd : HasDerivAt (X u) (deriv X₀ τ + u * (deriv X₁ τ - deriv X₀ τ)) τ :=
      (hX.differentiable (by simp) τ).hasDerivAt.add
        (((hX₁.differentiable (by simp) τ).hasDerivAt.sub
          (hX.differentiable (by simp) τ).hasDerivAt).const_mul u)
    rw [hd.deriv]
    nlinarith [hderκ τ hτ, hX₁der τ hτ, hu.1, hu.2,
      mul_nonneg hu.1 (sub_nonneg.2 (hX₁der τ hτ)),
      mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 (hderκ τ hτ))]
  have hXubetween : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) w', κ * τ ≤ X u τ ∧ X u τ ≤ X₀ τ := by
    intro u hu τ hτ
    obtain ⟨b1, b2⟩ := hX₁between τ hτ
    have b3 : κ * τ ≤ X₀ τ := b1.trans b2
    constructor
    · show κ * τ ≤ X₀ τ + u * (X₁ τ - X₀ τ)
      nlinarith [hu.1, hu.2, mul_nonneg hu.1 (sub_nonneg.2 b1),
        mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 b3)]
    · show X₀ τ + u * (X₁ τ - X₀ τ) ≤ X₀ τ
      nlinarith [hu.1, mul_nonneg hu.1 (sub_nonneg.2 b2)]
  have hzbox : ∀ s ∈ Icc (-1 : ℝ) 1, z₀ + s / 4 ∈ Icc (-3 : ℝ) 3 := by
    intro s hs
    have hz := abs_le.1 hz₀
    exact ⟨by linarith [hz.1, hs.1], by linarith [hz.2, hs.2]⟩
  obtain ⟨a₁, h₁, hiso, hwin₁, hoff, hloc⟩ := exists_isotopicB_endWindow hψ hf hp (j := j) (e := e)
    (w := w') (v := v) (η := η) (X := X) (Y := fun _ _ => y₀) (Z := fun _ _ => z₀)
    ⟨hvpos.le, hvw', lt_of_le_of_lt hw'w hw1⟩ hηbox
    (fun τ hτ s hs => by
      rw [hX00]
      exact hwin τ (hsubw hτ) s hs)
    (by
      show ContDiff ℝ ∞ fun q : ℝ × ℝ => X₀ q.2 + q.1 * (X₁ q.2 - X₀ q.2)
      fun_prop)
    contDiff_const contDiff_const
    (fun u _ τ hτ => ⟨by simp [hXdef, hX₁far τ hτ.1], rfl, rfl⟩)
    (fun u _ => by simp [hXdef, hX0, hX₁lin 0 (by positivity)])
    (fun u hu τ hτ => lt_of_lt_of_le (mul_pos hκpos hτ.1)
      (hXubetween u hu τ ⟨hτ.1.le, hτ.2⟩).1)
    (fun u _ => rfl)
    (fun u hu τ hτ => Or.inl (lt_of_lt_of_le hκpos (hXuder u hu τ hτ)).ne')
    (fun u hu τ hτ s hs => by
      obtain ⟨b1, b2⟩ := hXubetween u hu τ hτ
      exact ⟨(mul_nonneg hκpos.le hτ.1).trans b1, b2.trans (hgood τ (hsubr τ hτ)).2.le, hy₀,
        hzbox s hs⟩)
    (fun u hu τ hτ τ' hτ' h1 _ =>
      injOn_Icc_of_deriv_ne_zero (hXu u)
        (fun t ht => (lt_of_lt_of_le hκpos (hXuder u hu t ht)).ne') hτ hτ' h1)
    (fun u hu τ hτ => by
      have hτ' : τ ∈ Icc (0 : ℝ) w' := ⟨hτ.1, hτ.2.trans hvw'.le⟩
      obtain ⟨b1, b2⟩ := hXubetween u hu τ hτ'
      have b0 : 0 ≤ X u τ := (mul_nonneg hκpos.le hτ.1).trans b1
      have e1 := hnear₀ τ ⟨hτ.1, hτ.2.trans hvr₂⟩
      refine ⟨?_, by simp [hη.le], by simp [hη.le]⟩
      rw [abs_of_nonneg b0]
      exact b2.trans ((le_abs_self _).trans e1))
  have hv2 : v / 2 ≤ w' := by linarith
  refine ⟨a₁, h₁, v / 2, κ, hiso, half_pos hvpos, hv2.trans hw'w, hκpos,
    fun τ hτ s hs => ?_, fun j' p h => hoff j' p fun hj hmem => ?_, hloc⟩
  · rw [hwin₁ τ ⟨hτ.1, hτ.2.trans hv2⟩ s hs]
    simp [curveRibbon, hXdef, hX₁lin τ hτ.2]
  · exact absurd (h hj) (not_lt.2 (hmem.2.trans hvv₀))

end Skein.KRel
