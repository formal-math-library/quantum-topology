/-
Stages, pull-backs and cut-offs of forms small at the diagonal of the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.DiagonalTame

/-!
# The calculus of small forms at the diagonal

A form stable at the diagonal, or small of some exponent, is small of that exponent if the first
velocity moves no foot.  The integral along a homogeneous stage gains one exponent, the width over
the order of the heights; a pull-back along homogeneous heights changes a stable form by a small
one and keeps the trace; a differential cut off by a function homogeneous of degree zero loses the
exponent, as the function does not see the scaling velocity.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsDiagonalVerticalSmall.stage`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsDiagonalStable.pullback_sub`
* `QuantisationTheory.BVBFV.SeamRegularisation.HasDiagonalTrace.pullback`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsDiagonalSmall.cutOff`
-/

open Set Filter Function MeasureTheory
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
  {O O' : Set (E × E)} {H H' : Set (ℝ × ℝ × ℝ)} {j : ℕ} {τ : E → E [⋀^Fin q]→L[ℝ] ℝ}
  {D D' : (E × E) × (ℝ × ℝ × ℝ) → ((E × E) × (ℝ × ℝ × ℝ)) [⋀^Fin q]→L[ℝ] ℝ}

omit [NormedSpace ℝ E] in
/-- A positive width in a window bounds the window below. -/
theorem zero_le_of_mem_windowHeights {C w : ℝ} {h : ℝ × ℝ × ℝ} (hw : 0 < w)
    (hh : h ∈ windowHeights C w) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hh.1) hw

theorem IsDiagonalSmall.mono (h : IsDiagonalSmall O H j D) (hO : O' ⊆ O) (hH : H' ⊆ H) :
    IsDiagonalSmall O' H' j D := fun C ε hε =>
  let ⟨r, hr, hb⟩ := h C ε hε
  ⟨r, hr, fun v hv hd w hw a ha haH => hb v (hO hv) hd w hw a ha (hH haH)⟩

theorem IsDiagonalStable.mono (h : IsDiagonalStable O H D) (hO : O' ⊆ O) (hH : H' ⊆ H) :
    IsDiagonalStable O' H' D := fun C ε hε =>
  let ⟨r, hr, hb⟩ := h C ε hε
  ⟨r, hr, fun v hv hd w hw a ha haH a' ha' haH' =>
    hb v (hO hv) hd w hw a ha (hH haH) a' ha' (hH haH')⟩

theorem HasDiagonalTrace.mono (h : HasDiagonalTrace O H τ D) (hO : O' ⊆ O) (hH : H' ⊆ H) :
    HasDiagonalTrace O' H' τ D := fun C ε hε =>
  let ⟨r, hr, hb⟩ := h C ε hε
  ⟨r, hr, fun v hv hd w hw a ha haH => hb v (hO hv) hd w hw a ha (hH haH)⟩

/-- A sum of small forms is small. -/
theorem IsDiagonalSmall.add (h : IsDiagonalSmall O H j D) (h' : IsDiagonalSmall O H j D') :
    IsDiagonalSmall O H j (D + D') := fun C ε hε => by
  obtain ⟨r, hr, hb⟩ := h C (ε / 2) (half_pos hε)
  obtain ⟨r', hr', hb'⟩ := h' C (ε / 2) (half_pos hε)
  refine ⟨min r r', lt_min hr hr', fun v hv hd w hw a ha hH u hu => ?_⟩
  have h1 := hb v hv (hd.trans (min_le_left _ _)) w ⟨hw.1, hw.2.trans (min_le_left _ _)⟩ a ha
    hH u hu
  have h2 := hb' v hv (hd.trans (min_le_right _ _)) w ⟨hw.1, hw.2.trans (min_le_right _ _)⟩ a ha
    hH u hu
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply]
  exact (abs_add_le _ _).trans (by linarith)

theorem IsDiagonalSmall.neg (h : IsDiagonalSmall O H j D) : IsDiagonalSmall O H j (-D) :=
  fun C ε hε => by
  obtain ⟨r, hr, hb⟩ := h C ε hε
  refine ⟨r, hr, fun v hv hd w hw a ha hH u hu => ?_⟩
  simpa only [Pi.neg_apply, ContinuousAlternatingMap.neg_apply, abs_neg] using
    hb v hv hd w hw a ha hH u hu

theorem IsDiagonalSmall.sub (h : IsDiagonalSmall O H j D) (h' : IsDiagonalSmall O H j D') :
    IsDiagonalSmall O H j (D - D') :=
  sub_eq_add_neg D D' ▸ h.add h'.neg

/-- The difference of stable forms is stable. -/
theorem IsDiagonalStable.sub (h : IsDiagonalStable O H D) (h' : IsDiagonalStable O H D') :
    IsDiagonalStable O H (D - D') := fun C ε hε => by
  obtain ⟨r, hr, hb⟩ := h C (ε / 2) (half_pos hε)
  obtain ⟨r', hr', hb'⟩ := h' C (ε / 2) (half_pos hε)
  refine ⟨min r r', lt_min hr hr', fun v hv hd w hw a ha hH a' ha' hH' u u' hu hu' he => ?_⟩
  have h1 := hb v hv (hd.trans (min_le_left _ _)) w ⟨hw.1, hw.2.trans (min_le_left _ _)⟩
    a ha hH a' ha' hH' u u' hu hu' he
  have h2 := hb' v hv (hd.trans (min_le_right _ _)) w ⟨hw.1, hw.2.trans (min_le_right _ _)⟩
    a ha hH a' ha' hH' u u' hu hu' he
  simp only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith)

/-- **A form with a trace is stable.** -/
theorem HasDiagonalTrace.isDiagonalStable (h : HasDiagonalTrace O H τ D) :
    IsDiagonalStable O H D := fun C ε hε => by
  obtain ⟨r, hr, hb⟩ := h C (ε / 2) (half_pos hε)
  refine ⟨r, hr, fun v hv hd w hw a ha hH a' ha' hH' u u' hu hu' he => ?_⟩
  have h1 := hb v hv hd w hw a ha
    hH u hu
  have h2 := hb v hv hd w hw a' ha' hH' u' hu'
  simp only [he] at h2
  rw [abs_sub_comm] at h2
  exact (abs_sub_le _ _ _).trans (by linarith)

/-- A small form does not change a trace. -/
theorem HasDiagonalTrace.add_small (h : HasDiagonalTrace O H τ D)
    (h' : IsDiagonalSmall O H 0 D') : HasDiagonalTrace O H τ (D + D') := fun C ε hε => by
  obtain ⟨r, hr, hb⟩ := h C (ε / 2) (half_pos hε)
  obtain ⟨r', hr', hb'⟩ := h' C (ε / 2) (half_pos hε)
  refine ⟨min r r', lt_min hr hr', fun v hv hd w hw a ha hH u hu => ?_⟩
  have h1 := hb v hv (hd.trans (min_le_left _ _)) w ⟨hw.1, hw.2.trans (min_le_left _ _)⟩ a ha
    hH u hu
  have h2 := hb' v hv (hd.trans (min_le_right _ _)) w ⟨hw.1, hw.2.trans (min_le_right _ _)⟩ a ha
    hH u hu
  rw [pow_zero, mul_one] at h2
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, add_sub_right_comm]
  exact (abs_add_le _ _).trans (by linarith)

/-- **A stable form is small if the first velocity moves no foot.** -/
theorem IsDiagonalStable.isDiagonalVerticalSmall
    {D : (E × E) × (ℝ × ℝ × ℝ) → ((E × E) × (ℝ × ℝ × ℝ)) [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (h : IsDiagonalStable O H D) : IsDiagonalVerticalSmall O H 0 D := fun C ε hε => by
  obtain ⟨r, hr, hb⟩ := h C ε hε
  refine ⟨r, hr, fun v hv hd w hw a ha hH u hu h0 => ?_⟩
  have hC := zero_le_of_mem_windowHeights hw.1 ha
  have hw0 : 0 < a.2.2 := by rw [ha.2.2]; exact hw.1
  have hb' := hb v hv hd w hw a ha hH a ha hH u (update u 0 0) hu (fun i => ?_) fun i => ?_
  · rw [pow_zero, mul_one]
    rwa [ContinuousAlternatingMap.map_coord_zero _ (m := update u 0 0) (0 : Fin (q + 1))
      (update_self (0 : Fin (q + 1)) 0 u), sub_zero] at hb'
  · rcases eq_or_ne i 0 with rfl | hi
    · rw [update_self]
      refine ⟨norm_zero.trans_le hC, 0, ?_, ?_, ?_⟩
      · simpa using hC
      · simpa using mul_nonneg hC (windowScale_pos (v := v) hw0).le
      · simpa using mul_nonneg hC (heightOrder_pos (v := v) hw0).le
    · rw [update_of_ne hi]
      exact hu i
  · rcases eq_or_ne i 0 with rfl | hi
    · rw [update_self, h0, Prod.fst_zero]
    · rw [update_of_ne hi]

theorem IsDiagonalSmall.isDiagonalVerticalSmall
    {D : (E × E) × (ℝ × ℝ × ℝ) → ((E × E) × (ℝ × ℝ × ℝ)) [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (h : IsDiagonalSmall O H j D) : IsDiagonalVerticalSmall O H j D := fun C ε hε =>
  let ⟨r, hr, hb⟩ := h C ε hε
  ⟨r, hr, fun v hv hd w hw a ha hH u hu _ => hb v hv hd w hw a ha hH u hu⟩

/-- **The integral along a homogeneous stage gains one exponent.** -/
theorem IsDiagonalVerticalSmall.stage
    {D : (E × E) × (ℝ × ℝ × ℝ) → ((E × E) × (ℝ × ℝ × ℝ)) [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hD : IsDiagonalVerticalSmall O H' j D) {f : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ}
    (hf : ∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → ∀ t, ContDiffAt ℝ ∞ f (h, t))
    (hhom : ∀ w : ℝ, 0 < w → ∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → ∀ t, f (w • h, t) = w • f (h, t))
    (hwd : ∀ h t, (f (h, t)).2.2 = h.2.2)
    (hH : ∀ h ∈ H, 0 < h.2.2 → ∀ t ∈ Icc (0 : ℝ) 1, f (h, t) ∈ H')
    (hD' : ∀ C : ℝ, ∃ r > (0 : ℝ), ∀ v ∈ O, ‖v.1 - v.2‖ ≤ r → ∀ w ∈ Ioc 0 r,
      ∀ h ∈ windowHeights C w, h ∈ H → ∀ u : Fin q → (E × E) × (ℝ × ℝ × ℝ),
        D' (v, h) u = ∫ t in (0 : ℝ)..1, D (v, f (h, t))
          (Fin.cons (0, fderiv ℝ f (h, t) (0, 1))
            fun i => ((u i).1, fderiv ℝ f (h, t) ((u i).2, 0)))) :
    IsDiagonalSmall O H (j + 1) D' := fun C ε hε => by
  obtain ⟨A, hA, hfb⟩ := isStageBounded_of_homogeneous hf hhom hwd C
  set K := (A + 1) * (|C| + 1)
  have hAK : A ≤ K := by nlinarith [abs_nonneg C, mul_nonneg hA (abs_nonneg C)]
  have hCK : C ≤ K := by nlinarith [le_abs_self C, mul_nonneg hA (abs_nonneg C)]
  obtain ⟨r, hr, hb⟩ := hD K ε hε
  obtain ⟨r', hr', he⟩ := hD' C
  refine ⟨min r r', lt_min hr hr', fun v hv hd w hw h hh hhH u hu => ?_⟩
  have hw0 := hw.1
  have hσ : 0 < heightOrder v w := heightOrder_pos hw0
  rw [he v hv (hd.trans (min_le_right _ _)) w ⟨hw0, hw.2.trans (min_le_right _ _)⟩ h hh hhH u,
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ε * (w / heightOrder v w) ^ (j + 1)) fun t ht => ?_).trans
    (by rw [sub_zero, abs_one, mul_one])
  rw [uIoc_of_le zero_le_one] at ht
  obtain ⟨hfw, hfd⟩ := hfb w hw0 h hh t ⟨ht.1.le, ht.2⟩
  set a : ℝ := w / heightOrder v w with ha
  have ha0 : 0 < a := div_pos hw0 hσ
  set e₀ : (E × E) × (ℝ × ℝ × ℝ) := (0, a⁻¹ • fderiv ℝ f (h, t) (0, 1))
  have hcons : (Fin.cons (0, fderiv ℝ f (h, t) (0, 1))
      fun i => ((u i).1, fderiv ℝ f (h, t) ((u i).2, 0)) : Fin (q + 1) → (E × E) × (ℝ × ℝ × ℝ)) =
      update (Fin.cons e₀ fun i => ((u i).1, fderiv ℝ f (h, t) ((u i).2, 0))) 0 (a • e₀) := by
    rw [Fin.update_cons_zero]
    refine congrArg (fun x => Fin.cons (α := fun _ => (E × E) × (ℝ × ℝ × ℝ)) x _) ?_
    simp [e₀, smul_smul, mul_inv_cancel₀ ha0.ne']
  have hh0 : 0 < h.2.2 := by rw [hh.2.2]; exact hw0
  have htame : IsDiagonalTame K v (f (h, t))
      (Fin.cons e₀ fun i => ((u i).1, fderiv ℝ f (h, t) ((u i).2, 0))) := by
    have hK : 0 ≤ K := hA.trans hAK
    have hw2 : (f (h, t)).2.2 = w := hfw.2.2
    refine Fin.cases ?_ fun i => ?_
    · simp only [Fin.cons_zero, e₀, hw2, Prod.fst_zero, Prod.snd_zero, norm_zero, sub_self]
      refine ⟨hK, 0, ?_, ?_, ?_⟩
      · simpa using hK
      · simpa using mul_nonneg hK (windowScale_pos (v := v) hw0).le
      simp only [zero_smul, sub_zero, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ha0]
      rw [inv_mul_le_iff₀ ha0]
      refine (hfd 0 1).trans ?_
      rw [norm_zero, zero_add, abs_one, mul_one, ha, div_mul_eq_mul_div, le_div_iff₀ hσ,
        mul_comm A w, mul_assoc, ← mul_assoc w K, mul_comm w K, mul_assoc K]
      calc w * (A * heightOrder v w) ≤ w * (K * heightOrder v w) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hAK hσ.le) hw0.le
        _ = _ := by ring
    · simp only [Fin.cons_succ]
      obtain ⟨h1, lam, h2, h3, h4⟩ := hu i
      rw [hh.2.2] at h2 h3 h4
      rw [hw2]
      refine ⟨h1.trans hCK, lam, h2.trans hCK,
        h3.trans (mul_le_mul_of_nonneg_right hCK (windowScale_pos hw0).le), ?_⟩
      have hfh : HasFDerivAt f (fderiv ℝ f (h, t)) (h, t) :=
        ((hf h hh0 t).differentiableAt (by simp)).hasFDerivAt
      have heuler : fderiv ℝ f (h, t) (h, 0) = f (h, t) := by
        have d1 : HasDerivAt (fun c : ℝ => f (c • h, t)) (fderiv ℝ f (h, t) (h, 0)) 1 := by
          have := hfh.comp_hasDerivAt_of_eq (1 : ℝ)
            (((ContinuousLinearMap.toSpanSingleton ℝ h).hasFDerivAt.prodMk
              (hasFDerivAt_const t (1 : ℝ))).hasDerivAt) (by simp)
          simpa [Function.comp_def] using this
        have d2 := ((ContinuousLinearMap.toSpanSingleton ℝ (f (h, t))).hasFDerivAt
          (x := (1 : ℝ))).hasDerivAt
        simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at d2
        exact d1.unique (d2.congr_of_eventuallyEq
          (eventually_of_mem (Ioi_mem_nhds one_pos) fun c hc => hhom c hc h hh0 t))
      have h5 := hfd ((u i).2 - lam • h) 0
      rw [show (((u i).2 - lam • h, (0 : ℝ)) : (ℝ × ℝ × ℝ) × ℝ) =
        ((u i).2, 0) - lam • (h, (0 : ℝ)) by simp, map_sub, map_smul, heuler, abs_zero, mul_zero,
        add_zero] at h5
      refine h5.trans ((mul_le_mul_of_nonneg_left h4 hA).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg C, le_abs_self C]) hσ.le
  rw [hcons, ContinuousAlternatingMap.map_update_smul,
    update_eq_self_iff.2 (Fin.cons_zero _ _).symm,
    smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos ha0, pow_succ]
  refine (mul_le_mul_of_nonneg_left (hb v hv (hd.trans (min_le_left _ _)) w
    ⟨hw0, hw.2.trans (min_le_left _ _)⟩ _ (windowHeights_mono hw0.le hAK hfw)
    (hH h hhH hh0 t ⟨ht.1.le, ht.2⟩) _ htame (by simp [e₀])) ha0.le).trans_eq ?_
  ring

/-- **A pull-back along homogeneous heights changes a stable form by a small one.** -/
theorem IsDiagonalStable.pullback_sub (hD : IsDiagonalStable O H' D) {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hg : ∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → ContDiffAt ℝ ∞ g h)
    (hhom : ∀ c : ℝ, 0 < c → ∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → g (c • h) = c • g h)
    (hwd : ∀ h, (g h).2.2 = h.2.2)
    (hH : ∀ h ∈ H, 0 < h.2.2 → h ∈ H' ∧ g h ∈ H')
    (hD' : ∀ C : ℝ, ∃ r > (0 : ℝ), ∀ v ∈ O, ‖v.1 - v.2‖ ≤ r → ∀ w ∈ Ioc 0 r,
      ∀ h ∈ windowHeights C w, h ∈ H → ∀ u : Fin q → (E × E) × (ℝ × ℝ × ℝ),
        D' (v, h) u = D (v, g h) fun i => ((u i).1, fderiv ℝ g h (u i).2)) :
    IsDiagonalSmall O H 0 (D' - D) := fun C ε hε => by
  obtain ⟨C', hg'⟩ := IsDiagonalTame.exists_pullback (E := E) (q := q) hg hhom hwd C
  obtain ⟨r, hr, hb⟩ := hD (max C' C) ε hε
  obtain ⟨r', hr', he⟩ := hD' C
  refine ⟨min r r', lt_min hr hr', fun v hv hd w hw h hh hhH u hu => ?_⟩
  obtain ⟨hgw, hgu⟩ := hg' v w hw.1 h hh
  have hh0 : 0 < h.2.2 := by rw [hh.2.2]; exact hw.1
  simp only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, pow_zero, mul_one]
  rw [he v hv (hd.trans (min_le_right _ _)) w ⟨hw.1, hw.2.trans (min_le_right _ _)⟩ h hh hhH u]
  exact hb v hv (hd.trans (min_le_left _ _)) w ⟨hw.1, hw.2.trans (min_le_left _ _)⟩ _
    (windowHeights_mono hw.1.le (le_max_left _ _) hgw) (hH h hhH hh0).2 h
    (windowHeights_mono hw.1.le (le_max_right _ _) hh) (hH h hhH hh0).1 _ u
    ((hgu u hu).mono (le_max_left _ _) (by rw [hwd]; exact hh0))
    (hu.mono (le_max_right _ _) hh0) fun i => rfl

/-- **A pull-back along homogeneous heights keeps the trace.** -/
theorem HasDiagonalTrace.pullback (hD : HasDiagonalTrace O H' τ D) {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hg : ∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → ContDiffAt ℝ ∞ g h)
    (hhom : ∀ c : ℝ, 0 < c → ∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → g (c • h) = c • g h)
    (hwd : ∀ h, (g h).2.2 = h.2.2)
    (hH : ∀ h ∈ H, 0 < h.2.2 → g h ∈ H')
    (hD' : ∀ C : ℝ, ∃ r > (0 : ℝ), ∀ v ∈ O, ‖v.1 - v.2‖ ≤ r → ∀ w ∈ Ioc 0 r,
      ∀ h ∈ windowHeights C w, h ∈ H → ∀ u : Fin q → (E × E) × (ℝ × ℝ × ℝ),
        D' (v, h) u = D (v, g h) fun i => ((u i).1, fderiv ℝ g h (u i).2)) :
    HasDiagonalTrace O H τ D' := fun C ε hε => by
  obtain ⟨C', hg'⟩ := IsDiagonalTame.exists_pullback (E := E) (q := q) hg hhom hwd C
  obtain ⟨r, hr, hb⟩ := hD C' ε hε
  obtain ⟨r', hr', he⟩ := hD' C
  refine ⟨min r r', lt_min hr hr', fun v hv hd w hw h hh hhH u hu => ?_⟩
  obtain ⟨hgw, hgu⟩ := hg' v w hw.1 h hh
  rw [he v hv (hd.trans (min_le_right _ _)) w ⟨hw.1, hw.2.trans (min_le_right _ _)⟩ h hh hhH u]
  exact hb v hv (hd.trans (min_le_left _ _)) w ⟨hw.1, hw.2.trans (min_le_left _ _)⟩ _ hgw
    (hH h hhH (by rw [hh.2.2]; exact hw.1)) _ (hgu u hu)

/-- **A differential cut off by a function of degree zero loses one exponent.** -/
theorem IsDiagonalSmall.cutOff
    {P : (E × E) × (ℝ × ℝ × ℝ) → ((E × E) × (ℝ × ℝ × ℝ)) [⋀^Fin q]→L[ℝ] ℝ}
    (hP : IsDiagonalSmall O H (j + 1) P)
    {L D' : (E × E) × (ℝ × ℝ × ℝ) → ((E × E) × (ℝ × ℝ × ℝ)) [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hL : IsDiagonalSmall O H j L) {c : ℝ × ℝ × ℝ → ℝ}
    (hc : ∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → ContDiffAt ℝ ∞ c h)
    (hhom : ∀ w : ℝ, 0 < w → ∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → c (w • h) = c h)
    (hD' : ∀ C : ℝ, ∃ r > (0 : ℝ), ∀ v ∈ O, ‖v.1 - v.2‖ ≤ r → ∀ w ∈ Ioc 0 r,
      ∀ h ∈ windowHeights C w, h ∈ H → ∀ u : Fin (q + 1) → (E × E) × (ℝ × ℝ × ℝ),
        D' (v, h) u = ∑ i : Fin (q + 1),
          (-1 : ℤ) ^ (i : ℕ) • (fderiv ℝ c h (u i).2 * P (v, h) (i.removeNth u)) +
            c h * L (v, h) u) :
    IsDiagonalSmall O H j D' := fun C ε hε => by
  obtain ⟨A, hA, hcb⟩ := isCutBounded_of_homogeneous hc hhom C
  set K := A * |C| * (q + 1) + A + 1
  have hK : 0 < K := by positivity
  obtain ⟨r₁, hr₁, hb⟩ := hP C (ε / K) (by positivity)
  obtain ⟨r₂, hr₂, hb'⟩ := hL C (ε / K) (by positivity)
  obtain ⟨r₃, hr₃, he⟩ := hD' C
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), fun v hv hd w hw h hh hH u hu => ?_⟩
  obtain ⟨hw0, hwr⟩ := hw
  simp only [le_min_iff] at hwr hd
  obtain ⟨hcv, hcd⟩ := hcb w hw0 h hh
  have hσ : 0 < heightOrder v w := heightOrder_pos hw0
  have hh0 : 0 < h.2.2 := by rw [hh.2.2]; exact hw0
  set g := w / heightOrder v w with hgdef
  rw [he v hv hd.2.2 w ⟨hw0, hwr.2.2⟩ h hh hH u]
  have hterm : ∀ i : Fin (q + 1),
      |(-1 : ℤ) ^ (i : ℕ) • (fderiv ℝ c h (u i).2 * P (v, h) (i.removeNth u))| ≤
        A * |C| * (ε / K * g ^ j) := fun i => by
    rw [zsmul_eq_mul, abs_mul, Int.cast_pow, abs_pow, Int.cast_neg, Int.cast_one, abs_neg, abs_one,
      one_pow, one_mul, abs_mul]
    obtain ⟨-, lam, -, -, h4⟩ := hu i
    rw [hh.2.2] at h4
    have hdiff : HasFDerivAt c (fderiv ℝ c h) h :=
      ((hc h hh0).differentiableAt (by simp)).hasFDerivAt
    have heuler : fderiv ℝ c h h = 0 := by
      have d1 : HasDerivAt (fun s : ℝ => c (s • h)) (fderiv ℝ c h h) 1 := by
        have := hdiff.comp_hasDerivAt_of_eq (1 : ℝ)
          (ContinuousLinearMap.toSpanSingleton ℝ h).hasFDerivAt.hasDerivAt (by simp)
        simpa [Function.comp_def] using this
      exact d1.unique ((hasDerivAt_const (1 : ℝ) (c h)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds one_pos) fun s hs => hhom s hs h hh0))
    have h5 : |fderiv ℝ c h (u i).2| ≤ A * (|C| * heightOrder v w / w) := by
      have := hcd ((u i).2 - lam • h)
      rw [map_sub, map_smul, heuler, smul_zero, sub_zero] at this
      refine this.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hw0.le) hA)
      exact h4.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hσ.le)
    refine (mul_le_mul h5 (hb v hv hd.1 w ⟨hw0, hwr.1⟩ h hh hH (i.removeNth u)
      fun k => hu _) (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_succ, hgdef]
    field_simp
  have hlast : |c h * L (v, h) u| ≤ A * (ε / K * g ^ j) := by
    rw [abs_mul]
    exact mul_le_mul hcv (hb' v hv hd.2.1 w ⟨hw0, hwr.2.1⟩ h hh hH u hu) (abs_nonneg _) hA
  refine (abs_add_le _ _).trans ((add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hterm i)) hlast).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h0 : 0 ≤ ε / K * g ^ j := mul_nonneg (by positivity) (pow_nonneg (div_nonneg hw0.le hσ.le) _)
  have h1 : K * (ε / K * g ^ j) = ε * g ^ j := by field_simp
  have h2 : K * (ε / K * g ^ j) =
      A * |C| * (q + 1) * (ε / K * g ^ j) + A * (ε / K * g ^ j) + ε / K * g ^ j := by ring
  push_cast
  linarith

end QuantisationTheory.BVBFV.SeamRegularisation
