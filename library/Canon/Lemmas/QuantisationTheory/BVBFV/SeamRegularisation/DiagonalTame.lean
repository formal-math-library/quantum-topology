/-
Forms over feet, heights and width on velocities scaled at the diagonal of the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.BandStability

/-!
# Tame velocities at the diagonal

Near a pair of equal feet the scale is the distance of the feet plus the width.  A velocity is
tame there if it is a multiple of the scaling velocity up to terms of the order of the scale in
the difference of the feet, and of the order of the scale and of the square root of the width in
the heights and the width.  A form is stable if on such velocities in windows it depends on the
feet alone up to an error which tends to zero, small of exponent `j` if it is at most any multiple
of the power `j` of the width over the order of the heights, and it has a trace if it tends to a
form of the second foot on the velocities of that foot.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.IsDiagonalTame`, `IsPairTame`: the velocities.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsDiagonalStable`, `IsDiagonalSmall`,
  `IsDiagonalVerticalSmall`: stable and small.
* `QuantisationTheory.BVBFV.SeamRegularisation.HasDiagonalTrace`, `HasPairTrace`: the trace, in
  windows and at all heights.
* `QuantisationTheory.BVBFV.SeamRegularisation.sideHeights`, `wrongHeights`: sets of heights.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsDiagonalTame.exists_pullback`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsTameStable.isDiagonalStable`
* `QuantisationTheory.BVBFV.SeamRegularisation.HasPairTrace.hasDiagonalTrace`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}

/-- The distance of the feet plus the width. -/
def windowScale (v : E × E) (w : ℝ) : ℝ :=
  ‖v.1 - v.2‖ + w

/-- The order of the velocities of heights and width. -/
def heightOrder (v : E × E) (w : ℝ) : ℝ :=
  min (windowScale v w) (√w)

/-- **Tame velocities at the diagonal**: scaling feet, heights and width up to the orders. -/
def IsDiagonalTame (C : ℝ) (v : E × E) (h : ℝ × ℝ × ℝ)
    (u : Fin q → (E × E) × (ℝ × ℝ × ℝ)) : Prop :=
  ∀ i, ‖(u i).1‖ ≤ C ∧ ∃ lam : ℝ, |lam| * √(windowScale v h.2.2) ≤ C ∧
    ‖(u i).1.1 - (u i).1.2 - lam • (v.1 - v.2)‖ ≤ C * windowScale v h.2.2 ∧
    ‖(u i).2 - lam • h‖ ≤ C * heightOrder v h.2.2

/-- **Tame velocities of a pair**: scaling it up to its size, the heights included. -/
def IsPairTame (C : ℝ) (v : E × E) (h : ℝ × ℝ × ℝ)
    (u : Fin q → (E × E) × (ℝ × ℝ × ℝ)) : Prop :=
  ∀ i, ‖(u i).1‖ ≤ C ∧ ∃ lam : ℝ, |lam| * √(‖v.1 - v.2‖ + ‖h‖) ≤ C ∧
    ‖(u i).1.1 - (u i).1.2 - lam • (v.1 - v.2)‖ ≤ C * (‖v.1 - v.2‖ + ‖h‖) ∧
    ‖(u i).2 - lam • h‖ ≤ C * (‖v.1 - v.2‖ + ‖h‖)

/-- **Stable at the diagonal**: in windows at small scales, on tame velocities, the form depends on
the feet and their velocities alone up to any given error. -/
def IsDiagonalStable (O : Set (E × E)) (H : Set (ℝ × ℝ × ℝ))
    (D : (E × E) × (ℝ × ℝ × ℝ) → ((E × E) × (ℝ × ℝ × ℝ)) [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ C ε : ℝ, 0 < ε → ∃ r > (0 : ℝ), ∀ v ∈ O, ‖v.1 - v.2‖ ≤ r → ∀ w ∈ Ioc 0 r,
    ∀ h ∈ windowHeights C w, h ∈ H → ∀ h' ∈ windowHeights C w, h' ∈ H →
      ∀ u u', IsDiagonalTame C v h u → IsDiagonalTame C v h' u' →
        (∀ i, (u' i).1 = (u i).1) → |D (v, h) u - D (v, h') u'| ≤ ε

/-- **Small of exponent `j`**: in windows at small scales, on tame velocities, at most any
multiple of that power of the width over the order of the heights. -/
def IsDiagonalSmall (O : Set (E × E)) (H : Set (ℝ × ℝ × ℝ)) (j : ℕ)
    (D : (E × E) × (ℝ × ℝ × ℝ) → ((E × E) × (ℝ × ℝ × ℝ)) [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ C ε : ℝ, 0 < ε → ∃ r > (0 : ℝ), ∀ v ∈ O, ‖v.1 - v.2‖ ≤ r → ∀ w ∈ Ioc 0 r,
    ∀ h ∈ windowHeights C w, h ∈ H → ∀ u, IsDiagonalTame C v h u →
      |D (v, h) u| ≤ ε * (w / heightOrder v w) ^ j

/-- **Small of exponent `j` if the first velocity moves no foot.** -/
def IsDiagonalVerticalSmall (O : Set (E × E)) (H : Set (ℝ × ℝ × ℝ)) (j : ℕ)
    (D : (E × E) × (ℝ × ℝ × ℝ) → ((E × E) × (ℝ × ℝ × ℝ)) [⋀^Fin (q + 1)]→L[ℝ] ℝ) : Prop :=
  ∀ C ε : ℝ, 0 < ε → ∃ r > (0 : ℝ), ∀ v ∈ O, ‖v.1 - v.2‖ ≤ r → ∀ w ∈ Ioc 0 r,
    ∀ h ∈ windowHeights C w, h ∈ H → ∀ u, IsDiagonalTame C v h u → (u 0).1 = 0 →
      |D (v, h) u| ≤ ε * (w / heightOrder v w) ^ j

/-- **The trace in windows**: at small scales, on tame velocities, the form is that of the second
foot on the velocities of that foot, up to any given error. -/
def HasDiagonalTrace (O : Set (E × E)) (H : Set (ℝ × ℝ × ℝ)) (τ : E → E [⋀^Fin q]→L[ℝ] ℝ)
    (D : (E × E) × (ℝ × ℝ × ℝ) → ((E × E) × (ℝ × ℝ × ℝ)) [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ C ε : ℝ, 0 < ε → ∃ r > (0 : ℝ), ∀ v ∈ O, ‖v.1 - v.2‖ ≤ r → ∀ w ∈ Ioc 0 r,
    ∀ h ∈ windowHeights C w, h ∈ H → ∀ u, IsDiagonalTame C v h u →
      |D (v, h) u - τ v.2 fun i => (u i).1.2| ≤ ε

/-- **The trace at all heights.** -/
def HasPairTrace (O : Set (E × E)) (H : Set (ℝ × ℝ × ℝ)) (τ : E → E [⋀^Fin q]→L[ℝ] ℝ)
    (D : (E × E) × (ℝ × ℝ × ℝ) → ((E × E) × (ℝ × ℝ × ℝ)) [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ C ε : ℝ, 0 < ε → ∃ r > (0 : ℝ), ∀ v ∈ O, ∀ h ∈ H, 0 < h.2.2 → ‖v.1 - v.2‖ + ‖h‖ ≤ r →
    ∀ u, IsPairTame C v h u → |D (v, h) u - τ v.2 fun i => (u i).1.2| ≤ ε

/-- Where a height exceeds the width. -/
def sideHeights : Set (ℝ × ℝ × ℝ) :=
  {h | h.2.2 < |h.1| ∨ h.2.2 < |h.2.1|}

/-- The heights of the wrong quadrant. -/
def wrongHeights : Set (ℝ × ℝ × ℝ) :=
  {h | 4 * h.2.2 < h.1 ∧ h.2.1 < -(4 * h.2.2)}

variable {v : E × E} {w : ℝ}

omit [NormedSpace ℝ E] in
theorem windowScale_pos (hw : 0 < w) : 0 < windowScale v w :=
  add_pos_of_nonneg_of_pos (norm_nonneg _) hw

omit [NormedSpace ℝ E] in
theorem heightOrder_pos (hw : 0 < w) : 0 < heightOrder v w :=
  lt_min (windowScale_pos hw) (Real.sqrt_pos.2 hw)

/-- Heights in a window are at most the window times the width. -/
theorem norm_le_of_mem_windowHeights {C : ℝ} {h : ℝ × ℝ × ℝ} (hw : 0 ≤ w)
    (hh : h ∈ windowHeights C w) : ‖h‖ ≤ (|C| + 1) * w := by
  obtain ⟨h1, h2, h3⟩ := hh
  have hC : C * w ≤ (|C| + 1) * w :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hw
  refine norm_prod_le_iff.2 ⟨h1.trans hC, norm_prod_le_iff.2 ⟨h2.trans hC, ?_⟩⟩
  rw [Real.norm_eq_abs, h3, abs_of_nonneg hw]
  exact le_mul_of_one_le_left hw (by linarith [abs_nonneg C])

theorem IsDiagonalTame.mono {C C' : ℝ} {h : ℝ × ℝ × ℝ}
    {u : Fin q → (E × E) × (ℝ × ℝ × ℝ)} (hu : IsDiagonalTame C v h u) (hC : C ≤ C')
    (hw : 0 < h.2.2) : IsDiagonalTame C' v h u := fun i => by
  obtain ⟨h1, lam, h2, h3, h4⟩ := hu i
  exact ⟨h1.trans hC, lam, h2.trans hC,
    h3.trans (mul_le_mul_of_nonneg_right hC (windowScale_pos hw).le),
    h4.trans (mul_le_mul_of_nonneg_right hC (heightOrder_pos hw).le)⟩

omit [NormedSpace ℝ E] in
/-- In a window a multiple of the heights bounded at the scale is of the order of the square
root of the width. -/
theorem abs_mul_norm_le_sqrt {C lam : ℝ} {h : ℝ × ℝ × ℝ} (hw : 0 < w)
    (hh : h ∈ windowHeights C w) (hlam : |lam| * √(windowScale v w) ≤ C) :
    |lam| * ‖h‖ ≤ C * ((|C| + 1) * √w) := by
  refine (mul_le_mul_of_nonneg_left (norm_le_of_mem_windowHeights hw.le hh) (abs_nonneg _)).trans ?_
  have h1 : |lam| * √w ≤ C := le_trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (norm_nonneg _))) (abs_nonneg _)) hlam
  calc |lam| * ((|C| + 1) * w) = |lam| * √w * ((|C| + 1) * √w) := by
        rw [show |lam| * √w * ((|C| + 1) * √w) = |lam| * ((|C| + 1) * (√w * √w)) by ring,
          Real.mul_self_sqrt hw.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- **A homogeneous map of heights keeps tame velocities tame.** -/
theorem IsDiagonalTame.exists_pullback {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hg : ∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → ContDiffAt ℝ ∞ g h)
    (hhom : ∀ c : ℝ, 0 < c → ∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → g (c • h) = c • g h)
    (hwd : ∀ h, (g h).2.2 = h.2.2) (C : ℝ) :
    ∃ C' : ℝ, ∀ v : E × E, ∀ w > (0 : ℝ), ∀ h ∈ windowHeights C w,
      g h ∈ windowHeights C' w ∧ ∀ u : Fin q → (E × E) × (ℝ × ℝ × ℝ), IsDiagonalTame C v h u →
        IsDiagonalTame C' v (g h) fun i => ((u i).1, fderiv ℝ g h (u i).2) := by
  obtain ⟨A, hA, hb⟩ := isStageBounded_of_homogeneous (f := fun x => g x.1)
    (fun h hh τ => (hg h hh).comp (h, τ) contDiffAt_fst)
    (fun c hc h hh _ => hhom c hc h hh) (fun h _ => hwd h) C
  refine ⟨(A + 1) * (|C| + 1), fun v w hw h hh => ?_⟩
  obtain ⟨hmem, hd⟩ := hb w hw h hh 0 ⟨le_rfl, zero_le_one⟩
  have hAC : A ≤ (A + 1) * (|C| + 1) := by nlinarith [abs_nonneg C]
  refine ⟨windowHeights_mono hw.le hAC hmem, fun u hu i => ?_⟩
  obtain ⟨h1, lam, h2, h3, h4⟩ := hu i
  have hC : C ≤ (A + 1) * (|C| + 1) := by nlinarith [abs_nonneg C, le_abs_self C]
  have hh0 : 0 < h.2.2 := by rw [hh.2.2]; exact hw
  have hgd : HasFDerivAt g (fderiv ℝ g h) h :=
    ((hg h hh0).differentiableAt (by simp)).hasFDerivAt
  have hfd : fderiv ℝ (fun x : (ℝ × ℝ × ℝ) × ℝ => g x.1) (h, 0) =
      (fderiv ℝ g h).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ) :=
    (hgd.comp (h, (0 : ℝ)) hasFDerivAt_fst).fderiv
  have heuler : fderiv ℝ g h h = g h := by
    have e : (fun c : ℝ => g (c • h)) =ᶠ[𝓝 1] fun c => c • g h :=
      eventually_of_mem (Ioi_mem_nhds one_pos) fun c hc => hhom c hc h hh0
    have d1 : HasDerivAt (fun c : ℝ => g (c • h)) (fderiv ℝ g h h) 1 := by
      have := hgd.comp_hasDerivAt_of_eq (1 : ℝ)
        (ContinuousLinearMap.toSpanSingleton ℝ h).hasFDerivAt.hasDerivAt (by simp)
      simpa [Function.comp_def] using this
    have d2 : HasDerivAt (fun c : ℝ => c • g h) (g h) 1 := by
      have := ((ContinuousLinearMap.toSpanSingleton ℝ (g h)).hasFDerivAt (x := (1 : ℝ))).hasDerivAt
      simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at this
      exact this
    exact d1.unique (d2.congr_of_eventuallyEq e)
  rw [show (g h).2.2 = h.2.2 from hwd h]
  refine ⟨h1.trans hC, lam, h2.trans hC,
    h3.trans (mul_le_mul_of_nonneg_right hC (windowScale_pos hh0).le), ?_⟩
  show ‖fderiv ℝ g h (u i).2 - lam • g h‖ ≤ _
  have h5 := hd ((u i).2 - lam • h) 0
  rw [hfd, abs_zero, mul_zero, add_zero] at h5
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', map_sub, map_smul,
    heuler] at h5
  refine h5.trans ((mul_le_mul_of_nonneg_left h4 hA).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg C, le_abs_self C])
    (heightOrder_pos hh0).le

variable {O : Set (E × E)} {H : Set (ℝ × ℝ × ℝ)}
  {τ : E → E [⋀^Fin q]→L[ℝ] ℝ}
  {D : (E × E) × (ℝ × ℝ × ℝ) → ((E × E) × (ℝ × ℝ × ℝ)) [⋀^Fin q]→L[ℝ] ℝ}

/-- **A form stable on velocities bounded by the square root of the width is stable at the
diagonal.** -/
theorem IsTameStable.isDiagonalStable (hD : IsTameStable O D) : IsDiagonalStable O H D :=
  fun C ε hε => by
  obtain ⟨r, hr, hb⟩ := hD ((|C| + 1) * (|C| + 1) + |C|) ε hε
  refine ⟨r, hr, fun v hv _ w hw h hh _ h' hh' _ u u' hu hu' he => ?_⟩
  have hC : C ≤ (|C| + 1) * (|C| + 1) + |C| := by nlinarith [abs_nonneg C, le_abs_self C]
  have key : ∀ {h : ℝ × ℝ × ℝ} {u : Fin q → (E × E) × (ℝ × ℝ × ℝ)}, h ∈ windowHeights C w →
      IsDiagonalTame C v h u →
      IsTame ((|C| + 1) * (|C| + 1) + |C|) w u := fun {h u} hh hu i => by
    obtain ⟨h1, lam, h2, -, h4⟩ := hu i
    refine ⟨h1.trans hC, ?_⟩
    rw [hh.2.2] at h2 h4
    have h5 := abs_mul_norm_le_sqrt hw.1 hh h2
    have h6 : C * heightOrder v w ≤ |C| * √w := (mul_le_mul_of_nonneg_right (le_abs_self C)
      (heightOrder_pos hw.1).le).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg C))
    calc ‖(u i).2‖ = ‖((u i).2 - lam • h) + lam • h‖ := by rw [sub_add_cancel]
      _ ≤ |C| * √w + C * ((|C| + 1) * √w) := (norm_add_le _ _).trans (add_le_add (h4.trans h6)
          (by rw [norm_smul, Real.norm_eq_abs]; exact h5))
      _ ≤ _ := by
          rw [add_comm, ← mul_assoc, ← add_mul]
          refine mul_le_mul_of_nonneg_right (add_le_add_left ?_ _) (Real.sqrt_nonneg w)
          exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
  exact hb v hv w hw h (windowHeights_mono hw.1.le hC hh) h' (windowHeights_mono hw.1.le hC hh')
    u u' (key hh hu) (key hh' hu') he

/-- **A trace at all heights is one in windows.** -/
theorem HasPairTrace.hasDiagonalTrace (hD : HasPairTrace O H τ D) :
    HasDiagonalTrace O H τ D := fun C ε hε => by
  obtain ⟨r, hr, hb⟩ := hD ((|C| + 1) * (|C| + 1)) ε hε
  refine ⟨r / (2 * (|C| + 1)), by positivity, fun v hv hd w hw h hh hH u hu => ?_⟩
  have hhw := hh.2.2
  have hn := norm_le_of_mem_windowHeights hw.1.le hh
  have hwh : w ≤ ‖h‖ := by
    rw [← hhw]
    exact (le_abs_self _).trans (((norm_snd_le h.2).trans (norm_snd_le h)))
  have hsc : windowScale v w ≤ ‖v.1 - v.2‖ + ‖h‖ := add_le_add le_rfl hwh
  have hsc' : ‖v.1 - v.2‖ + ‖h‖ ≤ (|C| + 1) * windowScale v w := by
    rw [windowScale, mul_add]
    exact add_le_add (le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg C])) hn
  refine hb v hv h hH (by rw [hhw]; exact hw.1) ?_ u fun i => ?_
  · refine hsc'.trans ?_
    rw [le_div_iff₀ (by positivity)] at hd
    have h7 := hw.2
    rw [le_div_iff₀ (by positivity)] at h7
    rw [windowScale]
    nlinarith [abs_nonneg C, norm_nonneg (v.1 - v.2), hw.1]
  · obtain ⟨h1, lam, h2, h3, h4⟩ := hu i
    rw [hhw] at h2 h3 h4
    have h0 : 0 ≤ |C| := abs_nonneg C
    have hC : C ≤ (|C| + 1) * (|C| + 1) := by nlinarith [le_abs_self C]
    refine ⟨h1.trans hC, lam, ?_, ?_, ?_⟩
    · refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsc') (abs_nonneg _)).trans ?_
      rw [Real.sqrt_mul (by positivity), mul_left_comm, mul_comm]
      refine mul_le_mul (h2.trans ((le_abs_self C).trans (by linarith))) ?_ (Real.sqrt_nonneg _)
        (by positivity)
      exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    · exact h3.trans (mul_le_mul hC hsc (windowScale_pos hw.1).le (by positivity))
    · exact h4.trans (mul_le_mul hC ((min_le_left _ _).trans hsc) (heightOrder_pos hw.1).le
        (by positivity))

end QuantisationTheory.BVBFV.SeamRegularisation
