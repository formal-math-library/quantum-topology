/-
The linearised equation along graphs over nondegenerate orbits.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.CutSolution
import Canon.Lemmas.SeibergWitten.VortexLine.NearApproximate
import Canon.Lemmas.SeibergWitten.VortexSurface.AnnulusChart

/-!
# The linearised equation along graphs over nondegenerate orbits

Let a part of the zeros of a normal section be a graph over the core of a nondegenerate tube. The
linearised equation can be solved there up to a small error, in a part of the graph that is longer
by a fixed length.

## Main result

* `SeibergWitten.VortexSurface.exists_isSolvable_of_graph`: **the solution**.
-/

open Complex Filter Manifold MeasureTheory SeibergWitten.DiscSurface SeibergWitten.LargeField
open SeibergWitten.VortexLine Set
open EmbeddedContact (discPoint)
open FarFloer.Taubes (IsPeriodicField cylinderOperator exists_cut_solution)
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- An interval that contains a bounded set, and is not much longer. -/
private theorem exists_Icc_of_bounded {S J : Set ℝ} {M l : ℝ} (hS : ∀ t ∈ S, |t| ≤ M)
    (hJ : J.OrdConnected) (h : ∀ t ∈ S, Icc (t - l) (t + l) ⊆ J) (hl : 0 ≤ l) :
    ∃ b c, S ⊆ Icc b c ∧ Ioo (b - l) (c + l) ⊆ J := by
  rcases S.eq_empty_or_nonempty with rfl | hS0
  · exact ⟨l, -l, empty_subset _, by simp⟩
  have h1 : BddBelow S := ⟨-M, fun t ht => (abs_le.1 (hS t ht)).1⟩
  have h2 : BddAbove S := ⟨M, fun t ht => (abs_le.1 (hS t ht)).2⟩
  refine ⟨sInf S, sSup S, fun t ht => ⟨csInf_le h1 ht, le_csSup h2 ht⟩, fun x hx => ?_⟩
  obtain ⟨t, ht, htx⟩ := exists_lt_of_csInf_lt hS0 (show sInf S < x + l by linarith [hx.1])
  obtain ⟨t', ht', hxt⟩ := exists_lt_of_lt_csSup hS0 (show x - l < sSup S by linarith [hx.2])
  exact hJ.out (h t ht ⟨le_rfl, by linarith⟩) (h t' ht' ⟨by linarith, le_rfl⟩)
    ⟨by linarith, by linarith⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **The linearised equation along a graph** over the core of a nondegenerate tube can be solved.
The constants depend only on the flow along the core, not on the frame. -/
theorem exists_isSolvable_of_graph {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {e₀ : Fin 3 → (x : X) → TangentSpace (𝓡 3) x}
    {T₀ : LinearTube e₀} (hT₀ : T₀.IsNondegenerate) : ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → ∃ L : ℝ, 0 < L ∧
      ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
        {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω Z Z' : Set (ℝ × Y)}
        {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
        {T : LinearTube e} {J J' : Set ℝ} {a : ℂ → ℂ},
        IsCurveSetting he u v Ω σ P B d foot R → T.period = T₀.period → T.radius = T₀.radius →
        T.rotation = T₀.rotation → T.shear = T₀.shear →
        IsOpen J → J'.OrdConnected → J' ⊆ J → ContDiffOn ℝ ∞ a (re ⁻¹' J) →
        (∀ z, a (z + T.period * I) = a z) →
        (∀ z : ℂ, z.re ∈ J → ‖a z‖ < T.radius ∧ ‖fderiv ℝ a z‖ ≤ 1 ∧
          (z.re, T (z.im, a z)) ∈ interior Ω ∧ σ z.re (T (z.im, a z)) = 0 ∧
          ∀ᶠ p : ℝ × Y in 𝓝 (z.re, T (z.im, a z)), v p.1 p.2 = ![1, 0, 0]) →
        (∀ p ∈ Z, σ p.1 p.2 = 0 → Icc (p.1 - L) (p.1 + L) ⊆ J' ∧ ∃ s, p.2 = T (s, a ⟨p.1, s⟩)) →
        (∀ z : ℂ, z.re ∈ J' → (z.re, T (z.im, a z)) ∈ Z') →
        IsSolvable he u v σ P B d foot (curveRegion σ d foot Z) (curveRegion σ d foot Z') K δ := by
  obtain ⟨K₀, hK₀⟩ := exists_cut_solution (isSymmetricLoop_coreLoop T₀)
    (isNondegenerate_coreLoop T₀ hT₀)
  obtain ⟨N, hN⟩ := T₀.exists_norm_flow_le
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + |N| * T₀.radius := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    have h1 := T₀.radius_pos
    rw [hC]
    positivity
  obtain ⟨M, hM⟩ : ∃ M, M = (1 + C) * (1⁻¹ + (1 + C) * (1 + 1)) := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM]
    positivity
  refine ⟨(1 + C) * M ^ 2 * (T₀.period * √(max K₀ 0)), fun δ hδ => ?_⟩
  obtain ⟨L, hL, hcut⟩ := hK₀ ((δ / ((1 + C) * M ^ 2)) ^ 2) (by positivity)
  have hp := T₀.period_pos
  refine ⟨T₀.period * L + 1, by positivity, fun {e he u v Ω Z Z' σ P B d foot R T J J' a} hS hTp hTr
    hTn hTs hJ hJ' hJJ ha hap hJa hZ hZ' => ?_⟩
  have hloop : coreLoop T₀ = coreLoop T := by
    funext t
    rw [coreLoop, coreLoop, hTp, hTn, hTs]
  rw [← hTp] at hp hZ ⊢
  rw [hloop] at hcut
  have har (z : ℂ) (hz : z.re ∈ J) := (hJa z hz).1
  have haT (z : ℂ) (hz : z.re ∈ J) := And.intro (hJa z hz).1 (hJa z hz).2.2.2.2
  have h0 (z : ℂ) (hz : z.re ∈ J) := And.intro (hJa z hz).2.2.1 (hJa z hz).2.2.2.1
  have haC (z : ℂ) (hz : z.re ∈ J) (γ : ℂ) : ‖graphTilt T a z γ‖ ≤ C * ‖γ‖ := by
    have h1 : ‖fderiv ℝ a z γ‖ ≤ 1 * ‖γ‖ := (fderiv ℝ a z).le_of_opNorm_le (hJa z hz).2.1 γ
    have h2 : ‖flow (T.rotation z.im) (T.shear z.im) (a z)‖ ≤ |N| * T₀.radius := by
      rw [hTn, hTs]
      exact (hN z.im (a z)).2.trans (mul_le_mul (le_abs_self N) (hTr ▸ (har z hz).le)
        (norm_nonneg _) (abs_nonneg N))
    have h3 : ‖(γ.im : ℂ)‖ ≤ ‖γ‖ := by
      rw [norm_real]
      exact abs_im_le_norm γ
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hC, add_mul, mul_comm (|N| * _)]
    exact add_le_add h1 (mul_le_mul h3 h2 (norm_nonneg _) (norm_nonneg _))
  intro w hw hwΩ hwc
  have hd := hS.isRetraction
  have hwZ (t : ℝ) (y : Y) (h : σ t y = 0) (h' : w t y ≠ 0) : (t, y) ∈ Z :=
    mem_of_tsupport_spread hd hwΩ.2.2 h
      (subset_tsupport _ fun h1 => h' ((spread_of_eq_zero hd h).symm.trans h1))
  -- the interval of times
  obtain ⟨m, hm⟩ := (hw.2.1.isCompact.image continuous_fst).isBounded.exists_norm_le
  obtain ⟨l, hl⟩ : ∃ l, l = T.period * L := ⟨_, rfl⟩
  have hl0 : 0 < l := hl ▸ mul_pos hp hL
  rw [← hl] at hZ
  obtain ⟨b, c, hbc, hbcJ⟩ := exists_Icc_of_bounded (S := {t | ∃ y, σ t y = 0 ∧ w t y ≠ 0})
    (fun t ⟨y, _, h⟩ => hm t ⟨(t, y), subset_tsupport _ h, rfl⟩) hJ'
    (fun t ⟨y, h, h'⟩ => (hZ _ (hwZ t y h h') h).1) (by positivity)
  have hwF (t : ℝ) (y : Y) (h : σ t y = 0) (h' : w t y ≠ 0) :
      ∃ z : ℂ, z.re ∈ Icc b c ∧ (t, y) = (z.re, T (z.im, a z)) := by
    obtain ⟨s, hs⟩ := (hZ _ (hwZ t y h h') h).2
    exact ⟨⟨t, s⟩, hbc ⟨y, h, h'⟩, Prod.ext rfl hs⟩
  have hIoo {x : ℝ} (hx : x ∈ Icc (b - l) (c + l)) : x ∈ Ioo (b - (l + 1)) (c + (l + 1)) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hIcc {x : ℝ} (hx : x ∈ Icc b c) : x ∈ Icc (b - l) (c + l) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨K₁, k', hk, hkM⟩ :=
    exists_isCurveChart_annulus hJ ha hap hS haT h0 hC0 haC (hbcJ.trans hJJ)
  simp only [← hM] at hkM
  -- the function of the conormal spinor
  obtain ⟨f, hf, hfw⟩ := hk.exists_function w hw hwc _ (isCompact_annulus T b c)
    (fun ζ hζ => ⟨hζ.1, hIoo (hIcc hζ.2)⟩) fun t y h h' => by
      obtain ⟨z, hz, hzt⟩ := hwF t y h h'
      obtain ⟨ζ, h1, h2, h3⟩ := exists_annulusMap_eq hap (har z (hJJ (hbcJ (hIoo (hIcc hz)))))
      exact ⟨ζ, ⟨h1, h2 ▸ hz⟩, h3.trans hzt.symm⟩
  have hf0 (ζ : ℂ) (hζ : ζ ≠ 0) (h : (annulusPoint T ζ).re ∉ Icc b c) : f ζ = 0 := by
    by_cases hζb : (annulusPoint T ζ).re ∈ Ioo (b - (l + 1)) (c + (l + 1))
    · have h1 : w (annulusMap T a ζ).1 (annulusMap T a ζ).2 = 0 := by
        by_contra h1
        obtain ⟨z, hz, hzt⟩ := hwF _ _ (h0 _ (hJJ (hbcJ hζb))).2 h1
        have h2 : (annulusPoint T ζ).re = z.re := congrArg Prod.fst hzt
        exact h (h2 ▸ hz)
      have h2 := (hkM ζ hζ hζb (f ζ)).2.2
      rw [← hfw ζ ⟨hζ, hζb⟩, h1, norm_zero, mul_zero, mul_zero, norm_le_zero_iff] at h2
      exact (mul_eq_zero.1 h2).resolve_left (by simp [Real.pi_ne_zero, hζ])
    · exact image_eq_zero_of_notMem_tsupport fun h1 => hζb (hf.tsupport_subset h1).2
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℝ → ℝ → ℂ, g₀ = fun s t =>
    2 * Real.pi * I * conj (discPoint (s, t)) * f (discPoint (s, t)) := ⟨_, rfl⟩
  have hg₀s : IsPeriodicField g₀ := by
    rw [hg₀]
    exact isPeriodicField_discPoint (f := fun ζ => 2 * Real.pi * I * conj ζ * f ζ)
      ((contDiff_const.mul conjCLE.contDiff).mul hf.contDiff)
  have hg₀0 (s t : ℝ) (hs : T.period * s ∉ Icc b c) : g₀ s t = 0 := by
    simp only [hg₀]
    rw [hf0 (discPoint (s, t)) (exp_ne_zero _) (by rwa [annulusPoint_discPoint_re]), mul_zero]
  -- the solution
  obtain ⟨f', hf', hf'0, hf'g, hf'D⟩ := hcut hg₀s (a := b / T.period) (b := c / T.period)
    fun s t hs => hg₀0 s t fun h => hs.elim (fun h1 => h.1.not_gt ((lt_div_iff₀' hp).1 h1))
      fun h1 => h.2.not_gt ((div_lt_iff₀' hp).1 h1)
  have hf'1 (s t : ℝ) (hs : T.period * s ∉ Icc (b - l) (c + l)) : f' s t = 0 := by
    refine hf'0 s t (by_contra fun h => hs ?_)
    push Not at h
    constructor
    · have h1 := mul_le_mul_of_nonneg_left h.1 hp.le
      rwa [mul_sub, mul_div_cancel₀ _ hp.ne', ← hl] at h1
    · have h1 := mul_le_mul_of_nonneg_left h.2 hp.le
      rwa [mul_add, mul_div_cancel₀ _ hp.ne', ← hl] at h1
  obtain ⟨g, hg, hgf, hgs⟩ := exists_isPlaneTest_onAnnulus T hf' hf'1
  have hgU : tsupport g ⊆ {ζ | ζ ≠ 0 ∧ (annulusPoint T ζ).re ∈ Ioo (b - (l + 1)) (c + (l + 1))} :=
    hgs.trans fun ζ hζ => ⟨hζ.1, hIoo hζ.2⟩
  obtain ⟨η, w', hη, hw', hηv, hηw, hηU, hη0, hηs⟩ :=
    hk.exists_field g ⟨hg.contDiff, hg.hasCompactSupport, hgU⟩
  have hgF (t : ℝ) (y : Y) (h : (t, y) ∈ annulusMap T a '' tsupport g) :
      ∃ z : ℂ, z.re ∈ Icc (b - l) (c + l) ∧ (t, y) = (z.re, T (z.im, a z)) := by
    obtain ⟨ζ, hζ, hζt⟩ := h
    exact ⟨annulusPoint T ζ, (hgs hζ).2, hζt.symm⟩
  have hJl : Icc (b - l) (c + l) ⊆ J := fun x hx => hJJ (hbcJ (hIoo hx))
  -- the square means
  have i1 : ∫ s, ∫ t in (0 : ℝ)..1, ‖g₀ s t‖ ^ 2 ≤
      M ^ 2 * curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2 := by
    have h1 := (curveIntegral_annulus hJ ha hap hS har h0 hC0 haC
      (fun x hx => hJl (hIcc hx)) (φ := fun t y => ‖w t y‖ ^ 2) (hw.1.continuous.norm.pow 2)
      (fun _ _ => sq_nonneg _) (fun t y h1 h2 => hwF t y h1 fun h3 => h2 (by simp [h3]))
      (G := fun s t => ‖g₀ s t‖ ^ 2) (hg₀s.smooth.continuous.norm.pow 2)
      (fun s t => by simp only [hg₀s.periodic s t]) (fun s t hs => by simp [hg₀0 s t hs])
      (fun _ _ => sq_nonneg _) (sq_nonneg (M * T.period))).2 fun ζ hζ hζb => ?_
    · rw [mul_pow, mul_comm (M ^ 2), mul_assoc] at h1
      exact le_of_mul_le_mul_left h1 (by positivity)
    · have h2 := (hkM ζ hζ (hIoo (hIcc hζb)) (f ζ)).2.2
      rw [← hfw ζ ⟨hζ, hIoo (hIcc hζb)⟩, ← mul_assoc] at h2
      simp only [onAnnulus, hg₀, discPoint_annulusPoint T hζ]
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have i2 : curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2) ≤
      (1 + C) ^ 2 * M ^ 2 * (T.period ^ 2 * ∫ s, ∫ t in (0 : ℝ)..1, ‖f' s t‖ ^ 2) := by
    refine (curveIntegral_annulus hJ ha hap hS har h0 hC0 haC hJl (φ := fun t y => ‖η t y‖ ^ 2)
      (hη.1.continuous.norm.pow 2) (fun _ _ => sq_nonneg _)
      (fun t y h1 h2 => hgF t y (by_contra fun h3 => h2 (by simp [(hη0 t y h1 h3).1])))
      (G := fun s t => ‖f' s t‖ ^ 2) (hf'.smooth.continuous.norm.pow 2)
      (fun s t => by simp only [hf'.periodic s t]) (fun s t hs => by simp [hf'1 s t hs])
      (fun _ _ => sq_nonneg _) (sq_nonneg M)).1 fun ζ hζ hζb => ?_
    have h2 := (hkM ζ hζ (hIoo hζb) (g ζ)).1
    have h3 := (hηU ζ ⟨hζ, hIoo hζb⟩).1
    simp only [h3, onAnnulus]
    rw [hgf ζ hζ] at h2 ⊢
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hε : IsPeriodicField fun s t => cylinderOperator (fun _ => coreLoop T) f' s t - g₀ s t := by
    have h1 := hf'.cylinderOperator (isSymmetricLoop_coreLoop T)
    exact ⟨h1.smooth.sub hg₀s.smooth, fun s t => by rw [h1.periodic s t, hg₀s.periodic s t]⟩
  have i3 : curveIntegral e σ foot (fun t y => ‖w' t y - w t y‖ ^ 2) ≤ (1 + C) ^ 2 * M ^ 2 *
      ∫ s, ∫ t in (0 : ℝ)..1, ‖cylinderOperator (fun _ => coreLoop T) f' s t - g₀ s t‖ ^ 2 := by
    refine ((curveIntegral_annulus hJ ha hap hS har h0 hC0 haC hJl
      (φ := fun t y => ‖w' t y - w t y‖ ^ 2)
      ((hw'.1.continuous.sub hw.1.continuous).norm.pow 2) (fun _ _ => sq_nonneg _)
      (fun t y h1 h2 => ?_)
      (G := fun s t => ‖cylinderOperator (fun _ => coreLoop T) f' s t - g₀ s t‖ ^ 2)
      (hε.smooth.continuous.norm.pow 2) (fun s t => ?_) (fun s t hs => ?_)
      (fun _ _ => sq_nonneg _) (sq_nonneg (M / T.period))).1 fun ζ hζ hζb => ?_).trans_eq ?_
    · by_cases h3 : w t y = 0
      · exact hgF t y (by_contra fun h4 => h2 (by simp [h3, (hη0 t y h1 h4).2]))
      · exact (hwF t y h1 h3).imp fun z hz => ⟨hIcc hz.1, hz.2⟩
    · exact congrArg (fun x => ‖x‖ ^ 2) (hε.periodic s t)
    · have h2 : (fun s' => f' s' t) =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [(isClosed_Icc.isOpen_compl.preimage
          (continuous_const_mul T.period)).mem_nhds hs] with s' hs' using hf'1 s' t hs'
      simp only [cylinderOperator, h2.deriv_eq, funext fun t => hf'1 s t hs, hg₀0 s t (mt hIcc hs),
        deriv_const, mul_zero, map_zero, add_zero, sub_zero, norm_zero, zero_pow two_ne_zero]
    · have h1 := planeOperator_annulus T hf' (g := g)
        (z := ((annulusPoint T ζ).re / T.period, (annulusPoint T ζ).im / T.period))
      rw [discPoint_annulusPoint T hζ] at h1
      have h2 := h1 (eventuallyEq_of_mem (isOpen_ne.mem_nhds hζ) hgf)
      have h3 := (hkM ζ hζ (hIoo hζb) (planeOperator (fun _ => I • .id ℝ ℂ) (fun _ => -.id ℝ ℂ)
        (annulusTerm T) g ζ - f ζ)).2.1
      have h4 : g₀ ((annulusPoint T ζ).re / T.period) ((annulusPoint T ζ).im / T.period) =
          2 * Real.pi * I * conj ζ * f ζ := by
        simp only [hg₀, discPoint_annulusPoint T hζ]
      rw [map_sub, ← (hηU ζ ⟨hζ, hIoo hζb⟩).2, ← hfw ζ ⟨hζ, hIoo hζb⟩, mul_sub, h2, ← h4,
        ← le_div_iff₀' hp, mul_div_right_comm] at h3
      simp only [onAnnulus]
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h3 2
    · field_simp
  refine ⟨η, w', hη, hηs _ fun p _ h2 _ => ?_, hηv, hw', hηw, ?_, ?_⟩
  · obtain ⟨z, hz, hzt⟩ := hgF (foot p).1 (foot p).2 h2
    rw [← Prod.mk.eta (p := foot p), hzt]
    exact hZ' z (hbcJ (hIoo hz))
  · have h1 : (0 : ℝ) ≤ ∫ s, ∫ t in (0 : ℝ)..1, ‖g₀ s t‖ ^ 2 :=
      integral_nonneg fun s => intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
    calc curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2) ≤ (1 + C) ^ 2 * M ^ 2 *
          (T.period ^ 2 * (max K₀ 0 * ∫ s, ∫ t in (0 : ℝ)..1, ‖g₀ s t‖ ^ 2)) := by
          refine i2.trans ?_
          gcongr
          exact hf'g.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h1)
      _ ≤ (1 + C) ^ 2 * M ^ 2 * (T.period ^ 2 * (max K₀ 0 *
          (M ^ 2 * curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2))) := by gcongr
      _ = _ := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (le_max_right _ _)]
          ring
  · calc curveIntegral e σ foot (fun t y => ‖w' t y - w t y‖ ^ 2) ≤ (1 + C) ^ 2 * M ^ 2 *
          ((δ / ((1 + C) * M ^ 2)) ^ 2 *
            (M ^ 2 * curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2)) := by
          refine i3.trans ?_
          gcongr
          exact hf'D.trans (by gcongr)
      _ = _ := by
          field_simp

end SeibergWitten.VortexSurface
