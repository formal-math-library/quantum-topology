import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTools
import Canon.Other.Proofs.Skein.Torus.Orientation
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Bands with a prescribed germ

A positive band is changed near one point of its core so that it becomes a given positive germ
which has the same core. Nothing changes where the first variable is far from that point.

## Main results

* `Canon.IsBandOn.exists_insert_germ`
-/

noncomputable section

open Set Function Filter Module
open scoped Manifold ContDiff Topology

namespace Canon

open Skein.Torus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A linear map of the plane fixing the first axis pointwise has its lower entry as
determinant. -/
private lemma preservesOrientation_plane_iff {A : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hA : A (1, 0) = (1, 0)) :
    PreservesOrientation A.toLinearMap planeOrientation planeOrientation ↔ 0 < (A (0, 1)).2 := by
  rw [preservesOrientation_self_iff_det_pos, ← LinearMap.det_toMatrix (Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, hA]

/-- A positive band may be changed near a point of its core to a prescribed positive germ with the
same core. -/
theorem IsBandOn.exists_insert_germ [T2Space M] {o : ManifoldOrientation 𝓘(ℝ, E) M}
    {e : ℝ × ℝ → M} {w : ℝ} (he : IsBandOn E e w)
    (hpos : ∀ q ∈ strip w, PreservesOrientationAt planeManifoldOrientation o e q)
    {g : ℝ × ℝ → M} {x₀ : ℝ} (hg : ∀ᶠ q in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ g q)
    (hgpos : PreservesOrientationAt planeManifoldOrientation o g 0)
    (haxis : ∀ᶠ u in 𝓝 0, g (u, 0) = e (x₀ + u, 0)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ e' : ℝ × ℝ → M, ∃ w' : ℝ, IsBandOn E e' w' ∧ (∀ t, e' (t, 0) = e (t, 0)) ∧
      (∀ q ∈ strip w', PreservesOrientationAt planeManifoldOrientation o e' q) ∧
      (∀ᶠ q in 𝓝 0, e' (x₀ + q.1, q.2) = g q) ∧
      ∀ x s, ρ ≤ |x - x₀ - round (x - x₀)| → e' (x, s) = e (x, s) := by
  have hg0 : g 0 = e (x₀, 0) := by
    have h := haxis.self_of_nhds
    rw [add_zero] at h
    exact h
  have hl := he.isLocalDiffeomorphAt (mk_zero_mem_strip he.pos x₀)
  set L : ℝ × ℝ → ℝ × ℝ := hl.localInverse ∘ g with hLdef
  have hsrc : g 0 ∈ hl.localInverse.source := hg0 ▸ hl.localInverse_mem_source
  have hLev : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ L q ∧ e (L q) = g q := by
    filter_upwards [hg, hg.self_of_nhds.continuousAt.eventually
      (hl.localInverse.open_source.mem_nhds hsrc)] with q hq hqs
    exact ⟨contMDiffAt_iff_contDiffAt.1 ((hl.localInverse_contMDiffOn.contMDiffAt
      (hl.localInverse.open_source.mem_nhds hqs)).comp q hq), hl.localInverse_right_inv hqs⟩
  obtain ⟨hL, -⟩ := hLev.self_of_nhds
  have hL0 : L 0 = (x₀, 0) := by
    rw [hLdef, comp_apply, hg0]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  -- on the axis the lift is a translation
  have hLaxis : ∀ᶠ u : ℝ in 𝓝 0, L (u, 0) = (x₀ + u, 0) := by
    have hu : Tendsto (fun u : ℝ => ((u, 0) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
    have hnear : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), L q ∈ strip w ∩ {p | |p.1 - x₀| < 1 / 2} := by
      refine hL.continuousAt.eventually (((isOpen_strip w).inter
        (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const)).mem_nhds ?_)
      rw [hL0]
      exact ⟨mk_zero_mem_strip he.pos x₀, by simp⟩
    filter_upwards [haxis, hu.eventually hnear, hu.eventually hLev,
      Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)] with u h₁ h₂ h₃ h₄
    exact he.injOn_window x₀ h₂
      ⟨mk_zero_mem_strip he.pos _, by simpa [Real.dist_eq] using h₄⟩ (by rw [h₃.2, h₁])
  set D := fderiv ℝ L 0
  have hD : HasFDerivAt L D 0 := (hL.differentiableAt (by simp)).hasFDerivAt
  have hD1 : D (1, 0) = (1, 0) := by
    have h₁ : HasDerivAt (fun u : ℝ => L (u, 0)) (D (1, 0)) 0 :=
      hD.comp_hasDerivAt (0 : ℝ) (f := fun u : ℝ => ((u, 0) : ℝ × ℝ))
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ _))
    have h₂ : HasDerivAt (fun u : ℝ => L (u, 0)) (1, 0) 0 :=
      (HasDerivAt.prodMk (𝕜 := ℝ) ((hasDerivAt_id' (0 : ℝ)).const_add x₀)
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))).congr_of_eventuallyEq hLaxis
    exact h₁.unique h₂
  have hc : 0 < (D (0, 1)).2 := by
    have h₁ : PreservesOrientationAt planeManifoldOrientation o (e ∘ L) 0 :=
      hgpos.congr (hLev.mono fun q hq => hq.2)
    have h₂ := (hpos (L 0) (by rw [hL0]; exact mk_zero_mem_strip he.pos x₀)).of_comp_left h₁
      ((he.contMDiffAt _ (by rw [hL0]; exact mk_zero_mem_strip he.pos x₀)).mdifferentiableAt
        (by simp)) hD.differentiableAt.mdifferentiableAt
    refine (preservesOrientation_plane_iff hD1).1 ?_
    unfold PreservesOrientationAt differential at h₂
    rw [mfderiv_eq_fderiv] at h₂
    exact h₂
  have hslope : ∀ᶠ q : ℝ × ℝ in 𝓝 0, 0 < (fderiv ℝ L q (0, 1)).2 :=
    (((hL.fderiv_right (m := ∞) (by simp)).continuousAt).clm_apply continuousAt_const).snd
      |>.eventually (lt_mem_nhds hc)
  -- a window about the point
  obtain ⟨δ₁, hδ₁, hδ₁L⟩ := Metric.eventually_nhds_iff.1 (hLev.and hslope)
  obtain ⟨δ₂, hδ₂, hδ₂L⟩ := Metric.eventually_nhds_iff.1 hLaxis
  obtain ⟨r, hr, hr₁, hr₂, hr₃, hrρ⟩ : ∃ r, 0 < r ∧ r < δ₁ ∧ r < δ₂ ∧ r < 1 / 4 ∧ r ≤ ρ := by
    refine ⟨min (min δ₁ δ₂) (min (1 / 4) ρ) / 2, by positivity, ?_, ?_, ?_, ?_⟩
    all_goals
      linarith [min_le_left (min δ₁ δ₂) (min (1 / 4) ρ), min_le_right (min δ₁ δ₂) (min (1 / 4) ρ),
        min_le_left δ₁ δ₂, min_le_right δ₁ δ₂, min_le_left (1 / 4 : ℝ) ρ,
          min_le_right (1 / 4 : ℝ) ρ]
  have hLat : ∀ u y : ℝ, |u| < δ₁ → |y| < r → ContDiffAt ℝ ∞ L (u, y) ∧
      e (L (u, y)) = g (u, y) ∧ 0 < (fderiv ℝ L (u, y) (0, 1)).2 := fun u y hu hy => by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hδ₁L (show dist ((u, y) : ℝ × ℝ) 0 < δ₁ by
      simp only [Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero]
      exact max_lt hu (hy.trans hr₁))
    exact ⟨h₁, h₂, h₃⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
  have hχ : ∀ u, r ≤ |u| → χ u = 0 := fun u hu =>
    χ.zero_of_le_dist (by simpa [Real.dist_eq] using hu)
  set d : ℝ × ℝ → ℝ × ℝ := fun q => χ q.1 • (L q - (x₀ + q.1, q.2)) with hd
  have hds : ∀ u y : ℝ, |y| < r → ContDiffAt ℝ ∞ d (u, y) := fun u y hy => by
    rcases lt_or_ge |u| δ₁ with hu | hu
    · exact ((χ.contDiff.comp contDiff_fst).contDiffAt).smul ((hLat u y hu hy).1.sub
        ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffAt)
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_abs.comp continuous_fst).continuousAt.eventually
        (lt_mem_nhds (show r < |((u, y) : ℝ × ℝ).1| by change r < |u|; linarith))] with q hq
      simp [hd, hχ q.1 hq.le]
  have hd0 : ∀ u, d (u, 0) = 0 := fun u => by
    rcases lt_or_ge |u| δ₂ with hu | hu
    · simp [hd, hδ₂L (show dist u 0 < δ₂ by simpa [Real.dist_eq] using hu)]
    · simp [hd, hχ u (by linarith)]
  set h : ℝ × ℝ → ℝ × ℝ := fun q => q + d (q.1 - x₀ - round (q.1 - x₀), q.2) with hh
  -- near every point the reduction of the first variable is a shift
  have hloc : ∀ x₁ y₁ : ℝ, ∀ᶠ q in 𝓝 ((x₁, y₁) : ℝ × ℝ),
      h q = q + d (q.1 - x₀ - round (x₁ - x₀), q.2) := fun x₁ y₁ => by
    filter_upwards [((continuous_fst.sub (continuous_const (y := x₁))).abs.tendsto'
      ((x₁, y₁) : ℝ × ℝ) 0 (by simp)).eventually
        (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with q hq
    rcases eq_or_ne (round (q.1 - x₀)) (round (x₁ - x₀)) with heq | hne
    · simp [hh, heq]
    have hq' : |q.1 - x₁| < 1 / 4 := hq
    obtain ⟨a₁, a₂⟩ := abs_lt.1 hq'
    obtain ⟨b₁, b₂⟩ := abs_le.1 (abs_sub_round (x₁ - x₀))
    obtain ⟨c₁, c₂⟩ := abs_le.1 (abs_sub_round (q.1 - x₀))
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (round (q.1 - x₀) : ℝ) + 1 ≤ round (x₁ - x₀) := by
        exact_mod_cast Int.add_one_le_iff.2 hlt
      rw [hh]
      simp [hd, hχ _ (show r ≤ |q.1 - x₀ - round (q.1 - x₀)| by
          rw [abs_of_nonneg (by linarith)]; linarith),
        hχ _ (show r ≤ |q.1 - x₀ - round (x₁ - x₀)| by
          rw [abs_of_nonpos (by linarith)]; linarith)]
    · have : (round (x₁ - x₀) : ℝ) + 1 ≤ round (q.1 - x₀) := by
        exact_mod_cast Int.add_one_le_iff.2 hlt
      rw [hh]
      simp [hd, hχ _ (show r ≤ |q.1 - x₀ - round (q.1 - x₀)| by
          rw [abs_of_nonpos (by linarith)]; linarith),
        hχ _ (show r ≤ |q.1 - x₀ - round (x₁ - x₀)| by
          rw [abs_of_nonneg (by linarith)]; linarith)]
  have hhd : ∀ x y : ℝ, |y| < r → ContDiffAt ℝ ∞ h (x, y) := fun x y hy => by
    refine (contDiffAt_id.add ?_).congr_of_eventuallyEq (hloc x y)
    exact (hds (x - x₀ - round (x - x₀)) y hy).comp ((x, y) : ℝ × ℝ)
      (f := fun q : ℝ × ℝ => ((q.1 - x₀ - round (x - x₀), q.2) : ℝ × ℝ))
      (((contDiffAt_fst.sub contDiffAt_const).sub contDiffAt_const).prodMk contDiffAt_snd)
  have hhcore : ∀ x : ℝ, h (x, 0) = (x, 0) := fun x => by simp [hh, hd0]
  set e' := e ∘ h with he'
  have hmem : ∀ x, h (x, 0) ∈ strip w := fun x => by
    rw [hhcore]; exact mk_zero_mem_strip he.pos x
  -- along the core the changed band is positive
  have hcorepos : ∀ x : ℝ, PreservesOrientationAt planeManifoldOrientation o e' (x, 0) :=
      fun x => by
    have hhd0 := (hhd x 0 (by simpa using hr)).differentiableAt (by simp)
    set A := fderiv ℝ h (x, 0)
    have hA1 : A (1, 0) = (1, 0) := by
      have h₁ : HasDerivAt (fun u : ℝ => h (u, 0)) (A (1, 0)) x :=
        hhd0.hasFDerivAt.comp_hasDerivAt x (f := fun u : ℝ => ((u, 0) : ℝ × ℝ))
          ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ _))
      have h₂ : HasDerivAt (fun u : ℝ => h (u, 0)) (1, 0) x :=
        (HasDerivAt.prodMk (hasDerivAt_id' x) (hasDerivAt_const x (0 : ℝ))).congr_of_eventuallyEq
          (.of_forall hhcore)
      exact h₁.unique h₂
    have hA2 : 0 < (A (0, 1)).2 := by
      set m : ℝ := ((round (x - x₀) : ℤ) : ℝ)
      have h₁ : HasDerivAt (fun y : ℝ => h (x, y)) (A (0, 1)) 0 :=
        hhd0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun y : ℝ => ((x, y) : ℝ × ℝ))
          (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) x) (hasDerivAt_id' (0 : ℝ)))
      have heq : (fun y : ℝ => h (x, y)) =ᶠ[𝓝 0] fun y => (x, y) + d (x - x₀ - m, y) :=
        ((continuous_const.prodMk continuous_id).tendsto (0 : ℝ)).eventually (hloc x 0)
      have hl₀ : HasDerivAt (fun y : ℝ => ((x, y) : ℝ × ℝ)) (0, 1) 0 :=
        HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) x) (hasDerivAt_id' (0 : ℝ))
      rcases lt_or_ge |x - x₀ - m| δ₁ with hx | hx
      · obtain ⟨hLs, -, hs⟩ := hLat (x - x₀ - m) 0 hx (by simpa using hr)
        have hL' : HasDerivAt (fun y : ℝ => L (x - x₀ - m, y))
            (fderiv ℝ L (x - x₀ - m, 0) (0, 1)) 0 :=
          (hLs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
            (f := fun y : ℝ => ((x - x₀ - m, y) : ℝ × ℝ))
            (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (x - x₀ - m)) (hasDerivAt_id' (0 : ℝ)))
        have hl₁ : HasDerivAt (fun y : ℝ => ((x₀ + (x - x₀ - m), y) : ℝ × ℝ)) (0, 1) 0 :=
          HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) _) (hasDerivAt_id' (0 : ℝ))
        have h₂ : HasDerivAt (fun y : ℝ => h (x, y))
            ((0, 1) + χ (x - x₀ - m) • (fderiv ℝ L (x - x₀ - m, 0) (0, 1) - (0, 1))) 0 :=
          (hl₀.add ((hL'.sub hl₁).const_smul (χ (x - x₀ - m)))).congr_of_eventuallyEq heq
        rw [h₁.unique h₂]
        simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        set a := χ (x - x₀ - m)
        set b := (fderiv ℝ L (x - x₀ - m, 0) (0, 1)).2
        have ha0 : 0 ≤ a := χ.nonneg
        have ha1 : a ≤ 1 := χ.le_one
        rcases ha1.lt_or_eq with h | h
        · nlinarith [mul_nonneg ha0 hs.le]
        · rw [h]; linarith
      · have h₂ : HasDerivAt (fun y : ℝ => h (x, y)) (0, 1) 0 := by
          refine hl₀.congr_of_eventuallyEq (heq.trans (.of_forall fun y => ?_))
          simp [hd, hχ (x - x₀ - m) (by linarith)]
        rw [h₁.unique h₂]
        exact one_pos
    refine (hpos _ (hmem x)).comp ?_
      ((he.contMDiffAt _ (hmem x)).mdifferentiableAt (by simp)) hhd0.mdifferentiableAt
    unfold PreservesOrientationAt differential
    rw [mfderiv_eq_fderiv]
    exact (preservesOrientation_plane_iff hA1).2 hA2
  obtain ⟨r₁, hr₁0, hr₁r, hr₁w⟩ : ∃ r₁ > 0, r₁ ≤ r ∧ ∀ q ∈ strip r₁, h q ∈ strip w := by
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, h (x, s) ∈ strip w := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
      have hc : ContinuousAt (fun p : ℝ × ℝ => h (p.2, p.1)) (0, x) :=
        ContinuousAt.comp (x := ((0, x) : ℝ × ℝ)) (f := fun p : ℝ × ℝ => (p.2, p.1))
          (hhd x 0 (by simpa using hr)).continuousAt
          (continuous_snd.prodMk continuous_fst).continuousAt
      exact hc.eventually ((isOpen_strip w).mem_nhds (hmem x))
    obtain ⟨η, hη, hηh⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min η r, lt_min hη hr, min_le_right _ _, fun q hq => ?_⟩
    have h0 := hηh (show dist q.2 0 < η by
      simpa [Real.dist_eq] using lt_of_lt_of_le hq (min_le_left _ _))
      (Int.fract q.1) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have e₁ : (h q).2 = (h (Int.fract q.1, q.2)).2 := by
      simp only [hh, Prod.snd_add]
      rw [show q.1 - x₀ = Int.fract q.1 - x₀ + (⌊q.1⌋ : ℝ) by rw [← Int.self_sub_floor]; ring,
        round_add_intCast]
      push_cast
      ring_nf
    change |(h q).2| < w
    rw [e₁]
    exact h0
  obtain ⟨w₁, hw₁, hw₁r, hband⟩ := exists_isBandOn_of_core (e := e') (w₀ := r₁) hr₁0
    (fun x s => by
      simp only [he', comp_apply, hh]
      rw [show x + 1 - x₀ = x - x₀ + 1 by ring, round_add_one]
      push_cast
      rw [show x - x₀ + 1 - ((round (x - x₀) : ℝ) + 1) = x - x₀ - round (x - x₀) by ring,
        show ∀ z : ℝ × ℝ, ((x + 1, s) : ℝ × ℝ) + z = (x + z.1 + 1, s + z.2) from
          fun z => by ext <;> simp; ring, he.periodic]
      rfl)
    (fun q hq => (he.contMDiffAt _ (hr₁w q hq)).comp q
      (hhd q.1 q.2 (lt_of_lt_of_le hq hr₁r)).contMDiffAt)
    (fun x y hxy => by
      obtain ⟨-, m, hm⟩ := he.injective_mod _ (mk_zero_mem_strip he.pos x) _
        (mk_zero_mem_strip he.pos y) (by simpa [he', hhcore] using hxy)
      exact ⟨m, hm⟩)
    (fun x => (hcorepos x).bijective)
  refine ⟨e', w₁, hband, fun t => by simp [he', hhcore], fun q hq => ?_, ?_, fun x s hx => ?_⟩
  · have hconv : Convex ℝ (strip w₁) := by
      intro a ha b hb α β hα hβ hab
      change |(α • a + β • b).2| < w₁
      have ha' : a.2 ∈ Ioo (-w₁) w₁ := abs_lt.1 ha
      have hb' : b.2 ∈ Ioo (-w₁) w₁ := abs_lt.1 hb
      simpa using abs_lt.2 (convex_Ioo (-w₁) w₁ ha' hb' hα hβ hab)
    exact PreservesOrientationAt.of_isPreconnected hconv.isPreconnected
      (fun y hy => (hband.contMDiffAt y hy).of_le (by simp)) hband.bijective_mfderiv
      (mk_zero_mem_strip hband.pos 0) (hcorepos 0) hq
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (show (0 : ℝ) < r / 2 by positivity)]
      with q hq
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hq
    have h0 : round q.1 = 0 := by
      rw [round_eq_zero_iff]
      constructor <;> linarith [(abs_lt.1 hq.1).1, (abs_lt.1 hq.1).2]
    change e (h (x₀ + q.1, q.2)) = g q
    have e₁ : h (x₀ + q.1, q.2) = L q := by
      simp only [hh, add_sub_cancel_left, h0, Int.cast_zero, sub_zero, hd,
        χ.one_of_mem_closedBall (show q.1 ∈ Metric.closedBall (0 : ℝ) (r / 2) by
          simpa [Real.dist_eq] using hq.1.le), one_smul]
      simp
    rw [e₁, (hLat q.1 q.2 (by linarith [hq.1]) (by linarith [hq.2])).2.1]
  · change e (h (x, s)) = e (x, s)
    simp [hh, hd, hχ _ (hrρ.trans hx)]

end Canon

end
