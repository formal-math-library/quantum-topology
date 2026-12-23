import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Precedes
import Canon.Other.Proofs.Manifold.Surface.IdealArc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Boundary arcs have smooth parametrisations

A path in the boundary of a marked surface between marked points, injective and free of marked
points in between, runs along an ideal arc. The new parameter is a finite sum of steps, each of
them a smooth monotone function of the coordinate along the boundary in one chart, constant
outside the chart.

## Main results

* `Canon.MarkedSurface.exists_idealArc_of_boundary_path`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The smooth step between two values. -/
private def step (lo hi x : ℝ) : ℝ := Real.smoothTransition ((x - lo) / (hi - lo))

private lemma contDiff_step (lo hi : ℝ) : ContDiff ℝ ∞ (step lo hi) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private lemma monotone_step {lo hi : ℝ} (h : lo < hi) : Monotone (step lo hi) := fun x y hxy =>
  Real.smoothTransition.monotone (by gcongr)

private lemma step_of_le {lo hi x : ℝ} (h : lo < hi) (hx : x ≤ lo) : step lo hi x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_nonneg.2 h.le))

private lemma step_of_ge {lo hi x : ℝ} (h : lo < hi) (hx : hi ≤ x) : step lo hi x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 h)).2 (by linarith))

private lemma deriv_step_pos {lo hi x : ℝ} (h₁ : lo < x) (h₂ : x < hi) :
    0 < deriv (step lo hi) x := by
  have h : 0 < hi - lo := by linarith
  have hd : HasDerivAt (step lo hi)
      (deriv Real.smoothTransition ((x - lo) / (hi - lo)) * (1 / (hi - lo))) x :=
    HasDerivAt.comp x ((Real.smoothTransition.contDiff (n := ⊤)).differentiable
      (by simp) _).hasDerivAt
      (((hasDerivAt_id x).sub_const lo).div_const _)
  rw [hd.deriv]
  exact mul_pos (deriv_smoothTransition_pos (div_pos (by linarith) h)
    ((div_lt_one h).2 (by linarith))) (by positivity)

private lemma strictMonoOn_step {lo hi : ℝ} :
    StrictMonoOn (step lo hi) (Icc lo hi) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_step lo hi).continuous.continuousOn
    fun x hx => by
      rw [interior_Icc] at hx
      exact deriv_step_pos hx.1 hx.2

/-- Near a time a path in the boundary, injective there, has a monotone coordinate along the
boundary. -/
private lemma exists_coordinate {γ : ℝ → S.carrier} (hc : ContinuousOn γ (Icc 0 1))
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ S.boundary)
    (hi : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → (0 < a ∨ b < 1) → InjOn γ (Icc a b)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ δ ε : ℝ, 0 < δ ∧ ε * ε = 1 ∧
      (∀ u ∈ Icc (t - δ) (t + δ) ∩ Icc 0 1, γ u ∈ (extChartAt (𝓡∂ 2) (γ t)).source) ∧
      ContinuousOn (fun u => ε * extChartAt (𝓡∂ 2) (γ t) (γ u) 1)
        (Icc (t - δ) (t + δ) ∩ Icc 0 1) ∧
      StrictMonoOn (fun u => ε * extChartAt (𝓡∂ 2) (γ t) (γ u) 1)
        (Icc (t - δ) (t + δ) ∩ Icc 0 1) := by
  set e := extChartAt (𝓡∂ 2) (γ t)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    (hc t ht ((isOpen_extChartAt_source (γ t)).mem_nhds (mem_extChartAt_source (I := 𝓡∂ 2) (γ t))))
  set δ := min (r / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (half_pos hr) (by norm_num)
  set J := Icc (t - δ) (t + δ) ∩ Icc (0 : ℝ) 1
  have hJsrc : ∀ u ∈ J, γ u ∈ e.source := fun u hu => hsub ⟨by
    have h := min_le_left (r / 2) (1 / 4 : ℝ)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1.1, hu.1.2], hu.2⟩
  have hψ : ContinuousOn (fun u => e (γ u) 1) J :=
    (PiLp.continuous_apply 2 _ 1).comp_continuousOn
      ((continuousOn_extChartAt (γ t)).comp (hc.mono inter_subset_right) hJsrc)
  have hinj : InjOn (fun u => e (γ u) 1) J := by
    intro u hu u' hu' h
    refine hi (max (t - δ) 0) (min (t + δ) 1) (le_max_right _ _) (min_le_right _ _) ?_
      ⟨max_le hu.1.1 hu.2.1, le_min hu.1.2 hu.2.2⟩
      ⟨max_le hu'.1.1 hu'.2.1, le_min hu'.1.2 hu'.2.2⟩ (e.injOn (hJsrc u hu) (hJsrc u' hu') ?_)
    · have h4 := min_le_right (r / 2) (1 / 4 : ℝ)
      rcases lt_or_ge δ t with h' | h'
      · exact .inl (lt_max_of_lt_left (sub_pos.2 h'))
      · exact .inr (min_lt_of_left_lt (by linarith))
    · refine PiLp.ext fun i => ?_
      fin_cases i
      · exact (extChartAt_boundary_zero (hJsrc u hu) (hb u hu.2)).trans
          (extChartAt_boundary_zero (hJsrc u' hu') (hb u' hu'.2)).symm
      · exact h
  have hJ : J = Icc (max (t - δ) 0) (min (t + δ) 1) := Icc_inter_Icc
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc'
    (max_le (le_min (by linarith) (by linarith [ht.2])) (le_min (by linarith [ht.1]) zero_le_one))
    (hJ ▸ hψ) (hJ ▸ hinj) with hm | hm
  · rw [← hJ] at hm
    exact ⟨δ, 1, hδ, one_mul 1, hJsrc, by simpa using hψ, by simpa using hm⟩
  · rw [← hJ] at hm
    exact ⟨δ, -1, hδ, by norm_num, hJsrc, by simpa using hψ.fun_neg, by simpa using hm.neg⟩

/-- **Boundary arcs.** A path in the boundary between marked points, injective and free of marked
points in between, runs along an ideal arc with the same ends. -/
theorem exists_idealArc_of_boundary_path {γ : ℝ → S.carrier} (hc : ContinuousOn γ (Icc 0 1))
    (h0 : γ 0 ∈ S.marked) (h1 : γ 1 ∈ S.marked) (hi : InjOn γ (Ioo 0 1))
    (hbm : MapsTo γ (Ioo 0 1) (S.boundary \ S.marked)) :
    ∃ a : IdealArc S, a.inner = γ '' Ioo 0 1 ∧ a 0 = γ 0 ∧ a 1 = γ 1 := by
  classical
  have hb : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ S.boundary := by
    intro u hu
    refine ((ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S.carrier) (n := ∞)
      (by simp)).closure_subset_iff.2 (image_subset_iff.2 fun w hw => (hbm hw).1)) ?_
    exact ((hc u hu).mono Ioo_subset_Icc_self).mem_closure_image (by rwa [closure_Ioo zero_ne_one])
  have hinjI : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → (0 < a ∨ b < 1) → InjOn γ (Icc a b) := by
    intro a b ha hb1 hab u hu u' hu' h
    have hm : ∀ w ∈ Icc a b, γ w ∈ S.marked → w = 0 ∨ w = 1 := fun w hw hwm => by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc
        (show w ∈ Icc (0 : ℝ) 1 from ⟨ha.trans hw.1, hw.2.trans hb1⟩) with e | e | e
      exacts [.inl e, .inr e, absurd hwm (hbm e).2]
    by_cases hum : γ u ∈ S.marked
    · rcases hm u hu hum with rfl | rfl <;> rcases hm u' hu' (h ▸ hum) with rfl | rfl
      exacts [rfl, absurd hab (by rintro (q | q) <;> linarith [hu.1, hu'.2]),
        absurd hab (by rintro (q | q) <;> linarith [hu.2, hu'.1]), rfl]
    · have hI : ∀ w ∈ Icc a b, γ w ∉ S.marked → w ∈ Ioo (0 : ℝ) 1 := fun w hw hwm => by
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc
          (show w ∈ Icc (0 : ℝ) 1 from ⟨ha.trans hw.1, hw.2.trans hb1⟩) with rfl | rfl | e
        exacts [absurd h0 hwm, absurd h1 hwm, e]
      exact hi (hI u hu hum) (hI u' hu' (h ▸ hum)) h
  choose! δ ε hδ hε hsrc hvc hv using fun t (ht : t ∈ Icc (0 : ℝ) 1) =>
    exists_coordinate hc hb hinjI ht
  -- the steps
  set J : ℝ → Set ℝ := fun t => Icc (t - δ t) (t + δ t) ∩ Icc 0 1
  set v : ℝ → ℝ → ℝ := fun t u => ε t * extChartAt (𝓡∂ 2) (γ t) (γ u) 1
  set lo : ℝ → ℝ := fun t => if δ t / 2 ≤ t then v t (t - δ t / 2) else v t 0 - 1
  set hi' : ℝ → ℝ := fun t => if t + δ t / 2 ≤ 1 then v t (t + δ t / 2) else v t 1 + 1
  have hlo : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ J t,
      (t - δ t / 2 < u → lo t < v t u) ∧ (u ≤ t - δ t / 2 → v t u ≤ lo t) := by
    intro t ht u hu
    have hd := hδ t ht
    simp only [lo]
    split_ifs with h
    · have hm : t - δ t / 2 ∈ J t :=
        ⟨⟨by linarith, by linarith⟩, by linarith, by linarith [ht.2]⟩
      exact ⟨fun h' => hv t ht hm hu h', fun h' => (hv t ht).monotoneOn hu hm h'⟩
    · have hm : (0 : ℝ) ∈ J t := ⟨⟨by linarith, by linarith [ht.1]⟩, le_rfl, zero_le_one⟩
      exact ⟨fun _ => by linarith [(hv t ht).monotoneOn hm hu hu.2.1],
        fun h' => absurd h (not_not.2 (by linarith [hu.2.1]))⟩
  have hhi : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ J t,
      (u < t + δ t / 2 → v t u < hi' t) ∧ (t + δ t / 2 ≤ u → hi' t ≤ v t u) := by
    intro t ht u hu
    have hd := hδ t ht
    simp only [hi']
    split_ifs with h
    · have hm : t + δ t / 2 ∈ J t :=
        ⟨⟨by linarith, by linarith⟩, by linarith [ht.1], h⟩
      exact ⟨fun h' => hv t ht hu hm h', fun h' => (hv t ht).monotoneOn hm hu h'⟩
    · have hm : (1 : ℝ) ∈ J t := ⟨⟨by linarith [ht.2], by linarith⟩, zero_le_one, le_rfl⟩
      exact ⟨fun _ => by linarith [(hv t ht).monotoneOn hu hm hu.2.2],
        fun h' => absurd h (not_not.2 (by linarith [hu.2.2]))⟩
  have hlh : ∀ t ∈ Icc (0 : ℝ) 1, lo t < hi' t := fun t ht => by
    have hd := hδ t ht
    have hm : t ∈ J t := ⟨⟨by linarith, by linarith⟩, ht⟩
    exact ((hlo t ht t hm).1 (by linarith)).trans ((hhi t ht t hm).1 (by linarith))
  set G : ℝ → ℝ → ℝ := fun t u =>
    if u < t - δ t then 0 else if t + δ t < u then 1 else step (lo t) (hi' t) (v t u)
  have hGJ : ∀ t, ∀ u ∈ J t, G t u = step (lo t) (hi' t) (v t u) := fun t u hu => by
    simp [G, not_lt.2 hu.1.1, not_lt.2 hu.1.2]
  have hG0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, u ≤ t - δ t / 2 → G t u = 0 := by
    intro t ht u hu h
    by_cases h' : u < t - δ t
    · simp [G, h']
    · have hm : u ∈ J t := ⟨⟨not_lt.1 h', by linarith [hδ t ht]⟩, hu⟩
      rw [hGJ t u hm]
      exact step_of_le (hlh t ht) ((hlo t ht u hm).2 h)
  have hG1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, t + δ t / 2 ≤ u → G t u = 1 := by
    intro t ht u hu h
    have hd := hδ t ht
    by_cases h' : t + δ t < u
    · simp [G, h', show ¬ u < t - δ t by linarith]
    · have hm : u ∈ J t := ⟨⟨by linarith, not_lt.1 h'⟩, hu⟩
      rw [hGJ t u hm]
      exact step_of_ge (hlh t ht) ((hhi t ht u hm).2 h)
  have hGm : ∀ t ∈ Icc (0 : ℝ) 1, MonotoneOn (G t) (Icc 0 1) := by
    intro t ht u hu u' hu' huu
    have hd := hδ t ht
    have h01 : ∀ w, 0 ≤ G t w ∧ G t w ≤ 1 := fun w => by
      simp only [G, step]
      split_ifs
      exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩,
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩]
    by_cases h₁ : u < t - δ t
    · rw [show G t u = 0 from hG0 t ht u hu (by linarith)]
      exact (h01 u').1
    by_cases h₂ : t + δ t < u'
    · rw [show G t u' = 1 from hG1 t ht u' hu' (by linarith)]
      exact (h01 u).2
    have hm : u ∈ J t := ⟨⟨not_lt.1 h₁, by linarith⟩, hu⟩
    have hm' : u' ∈ J t := ⟨⟨by linarith, not_lt.1 h₂⟩, hu'⟩
    rw [hGJ t u hm, hGJ t u' hm']
    exact monotone_step (hlh t ht) ((hv t ht).monotoneOn hm hm' huu)
  have hGc : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (G t) (Icc 0 1) := by
    intro t ht s hs
    have hd := hδ t ht
    rcases le_or_gt s (t - δ t) with h₁ | h₁
    · refine continuousWithinAt_const (b := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
        (hG0 t ht s hs (by linarith))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show s < t - δ t / 2 by linarith)),
        self_mem_nhdsWithin] with u hu hu'
      exact hG0 t ht u hu' hu.le
    rcases le_or_gt (t + δ t) s with h₂ | h₂
    · refine continuousWithinAt_const (b := (1 : ℝ)) |>.congr_of_eventuallyEq ?_
        (hG1 t ht s hs (by linarith))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show t + δ t / 2 < s by linarith)),
        self_mem_nhdsWithin] with u hu hu'
      exact hG1 t ht u hu' hu.le
    have hm : s ∈ J t := ⟨⟨h₁.le, h₂.le⟩, hs⟩
    have hnb : J t ∈ 𝓝[Icc 0 1] s :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds h₁ h₂)) self_mem_nhdsWithin
    refine (((contDiff_step (lo t) (hi' t)).continuous.continuousAt.comp_continuousWithinAt
      (hvc t ht s hm)).congr (fun u hu => hGJ t u hu) (hGJ t s hm)).mono_of_mem_nhdsWithin hnb
  -- finitely many steps suffice
  obtain ⟨T, hT⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhds_subcover'
    (fun t _ => Metric.ball t (δ t / 2)) fun t ht => Metric.ball_mem_nhds t (half_pos (hδ t ht))
  have hcov : ∀ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ T, |s - (t : ℝ)| < δ t / 2 := fun s hs => by
    obtain ⟨t, htT, hts⟩ := mem_iUnion₂.1 (hT hs)
    exact ⟨t, htT, by rwa [← Real.dist_eq]⟩
  set F : ℝ → ℝ := fun u => ∑ t ∈ T, G t u
  have hFc : ContinuousOn F (Icc 0 1) := continuousOn_finsetSum _ fun t _ => hGc t t.2
  have hFs : StrictMonoOn F (Icc 0 1) := by
    intro u hu u' hu' huu
    obtain ⟨t, htT, htu⟩ := hcov u hu
    rw [abs_lt] at htu
    have hd := hδ t t.2
    refine Finset.sum_lt_sum (fun i _ => hGm i i.2 hu hu' huu.le) ⟨t, htT, ?_⟩
    obtain ⟨w, hw₁, hw₂⟩ := exists_between (lt_min huu (show u < t + δ t / 2 by linarith))
    rw [lt_min_iff] at hw₂
    have hw : w ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu'.2]⟩
    have hm : u ∈ J t := ⟨⟨by linarith, by linarith⟩, hu⟩
    have hmw : w ∈ J t := ⟨⟨by linarith, by linarith⟩, hw⟩
    refine lt_of_lt_of_le ?_ (hGm t t.2 hw hu' hw₂.1.le)
    rw [hGJ t u hm, hGJ t w hmw]
    exact strictMonoOn_step
      ⟨((hlo t t.2 u hm).1 (by linarith)).le, ((hhi t t.2 u hm).1 (by linarith)).le⟩
      ⟨((hlo t t.2 w hmw).1 (by linarith)).le, ((hhi t t.2 w hmw).1 (by linarith)).le⟩
      (hv t t.2 hm hmw hw₁)
  -- the new parameter
  set A := F 0
  set B := F 1
  have hAB : A < B := hFs (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  have himg : ∀ u ∈ Icc (0 : ℝ) 1, F u ∈ Icc A B := fun u hu =>
    ⟨hFs.monotoneOn (left_mem_Icc.2 zero_le_one) hu hu.1,
      hFs.monotoneOn hu (right_mem_Icc.2 zero_le_one) hu.2⟩
  let E : Icc (0 : ℝ) 1 ≃o Icc A B :=
    StrictMono.orderIsoOfSurjective (fun u => ⟨F u, himg u u.2⟩)
      (fun u u' h => hFs u.2 u'.2 h) fun y => by
        obtain ⟨u, hu, e⟩ := intermediate_value_Icc zero_le_one hFc y.2
        exact ⟨⟨u, hu⟩, Subtype.ext e⟩
  set aff : ℝ → ℝ := fun w => A + w * (B - A)
  set τ : ℝ → ℝ := fun w => E.symm (projIcc A B hAB.le (aff w))
  have hτc : Continuous τ := continuous_subtype_val.comp
    (E.symm.continuous.comp (continuous_projIcc.comp (by fun_prop)))
  have hτmem : ∀ w, τ w ∈ Icc (0 : ℝ) 1 := fun w => (E.symm _).2
  have hFτ : ∀ w ∈ Icc (0 : ℝ) 1, F (τ w) = aff w := fun w hw => by
    have hm : aff w ∈ Icc A B := ⟨by simp only [aff]; nlinarith [hw.1],
      by simp only [aff]; nlinarith [hw.2]⟩
    have h := congrArg Subtype.val (E.apply_symm_apply (projIcc A B hAB.le (aff w)))
    conv_rhs at h => rw [projIcc_of_mem _ hm]
    exact h
  have hτ0 : τ 0 = 0 := hFs.injOn (hτmem 0) (left_mem_Icc.2 zero_le_one)
    (by rw [hFτ 0 (left_mem_Icc.2 zero_le_one)]; simp [aff, A])
  have hτ1 : τ 1 = 1 := hFs.injOn (hτmem 1) (right_mem_Icc.2 zero_le_one)
    (by rw [hFτ 1 (right_mem_Icc.2 zero_le_one)]; simp [aff, B])
  have hτI : ∀ w ∈ Ioo (0 : ℝ) 1, τ w ∈ Ioo (0 : ℝ) 1 := fun w hw => by
    have e := hFτ w (Ioo_subset_Icc_self hw)
    refine ⟨(hτmem w).1.lt_of_ne fun h => ?_, (hτmem w).2.lt_of_ne fun h => ?_⟩
    · rw [← h] at e
      simp only [aff, A] at e
      nlinarith [hw.1]
    · rw [h] at e
      simp only [aff, B] at e
      nlinarith [hw.2]
  set c : ℝ → S.carrier := fun w => γ (τ w)
  have hsm : ∀ w ∈ Ioo (0 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ c w ∧ mfderiv 𝓘(ℝ) (𝓡∂ 2) c w (1 : ℝ) ≠ 0 := by
    intro w₀ hw₀
    set s := τ w₀
    have hsI := hτI w₀ hw₀
    obtain ⟨⟨t, ht⟩, htT, hts⟩ := hcov s (Ioo_subset_Icc_self hsI)
    simp only [abs_lt] at hts
    have hd := hδ t ht
    set e := extChartAt (𝓡∂ 2) (γ t)
    set p : ℝ → EuclideanSpace ℝ (Fin 2) := fun x => !₂[0, ε t * x]
    set L : ℝ → S.carrier := fun x => e.symm (p x)
    set x₀ := v t s
    have hev : ∀ᶠ u in 𝓝 s, u ∈ J t ∧ p (v t u) = e (γ u) := by
      filter_upwards [Ioo_mem_nhds hsI.1 hsI.2,
        Ioo_mem_nhds (show t - δ t < s by linarith) (show s < t + δ t by linarith)] with u hu hu'
      have hm : u ∈ J t := ⟨Ioo_subset_Icc_self hu', Ioo_subset_Icc_self hu⟩
      refine ⟨hm, PiLp.ext fun i => ?_⟩
      fin_cases i
      · exact (extChartAt_boundary_zero (hsrc t ht u hm) (hb u hm.2)).symm
      · show ε t * (ε t * e (γ u) 1) = e (γ u) 1
        rw [← mul_assoc, hε t ht, one_mul]
    obtain ⟨hsJ, hps⟩ := hev.self_of_nhds
    have hpc : Continuous p := by fun_prop
    have hptarget : ∀ᶠ x in 𝓝 x₀, p x ∈ e.target := by
      refine tendsto_nhdsWithin_iff.2 ⟨hpc.continuousAt, .of_forall fun x => ?_⟩
        (show e.target ∈ 𝓝[range (𝓡∂ 2)] p x₀ from hps ▸
          extChartAt_target_mem_nhdsWithin' (hsrc t ht s hsJ))
      rw [range_modelWithCornersEuclideanHalfSpace]
      show (0 : ℝ) ≤ p x 0
      simp [p]
    have hLs : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ L x₀ := by
      have hp : ContDiff ℝ ∞ p := by
        refine (contDiff_piLp 2).2 fun i => ?_
        fin_cases i
        · exact contDiff_const
        · exact contDiff_const.mul contDiff_id
      refine ((contMDiffOn_extChartAt_symm (γ t) _ hptarget.self_of_nhds).comp x₀
        hp.contMDiff.contMDiffAt.contMDiffWithinAt (mapsTo_preimage p e.target)).contMDiffAt ?_
      exact hptarget
    have hL : ∀ᶠ u in 𝓝 s, L (v t u) = γ u := hev.mono fun u ⟨hu, h⟩ => by
      simp only [L, h]
      exact e.left_inv (hsrc t ht u hu)
    have hvcs : ContinuousAt (v t) s := (hvc t ht s hsJ).continuousAt (hev.mono fun u h => h.1)
    -- each step near `s` as a monotone function of the coordinate
    have hΦ : ∀ t' : Icc (0 : ℝ) 1, ∃ Φ : ℝ → ℝ, ContDiffAt ℝ ∞ Φ x₀ ∧ 0 ≤ deriv Φ x₀ ∧
        (t'.1 = t → 0 < deriv Φ x₀) ∧ ∀ᶠ u in 𝓝 s, G t' u = Φ (v t u) := by
      rintro ⟨t', ht'⟩
      have hd' := hδ t' ht'
      obtain ⟨Φ, hΦs, hpos, heq⟩ : ∃ Φ : ℝ → ℝ, ContDiffAt ℝ ∞ Φ x₀ ∧
          (t' = t → 0 < deriv Φ x₀) ∧ ∀ᶠ u in 𝓝 s, G t' u = Φ (v t u) := by
        rcases le_or_gt s (t' - δ t') with h₁ | h₁
        · refine ⟨fun _ => 0, contDiffAt_const, fun e => by subst e; linarith, ?_⟩
          filter_upwards [Ioo_mem_nhds hsI.1 hsI.2,
            Iio_mem_nhds (show s < t' - δ t' / 2 by linarith)] with u hu hu'
          exact hG0 t' ht' u (Ioo_subset_Icc_self hu) hu'.le
        rcases le_or_gt (t' + δ t') s with h₂ | h₂
        · refine ⟨fun _ => 1, contDiffAt_const, fun e => by subst e; linarith, ?_⟩
          filter_upwards [Ioo_mem_nhds hsI.1 hsI.2,
            Ioi_mem_nhds (show t' + δ t' / 2 < s by linarith)] with u hu hu'
          exact hG1 t' ht' u (Ioo_subset_Icc_self hu) hu'.le
        set e' := extChartAt (𝓡∂ 2) (γ t')
        set ρ : ℝ → ℝ := fun x => ε t' * e' (L x) 1
        have hm : s ∈ J t' := ⟨⟨h₁.le, h₂.le⟩, Ioo_subset_Icc_self hsI⟩
        have hLx : L x₀ = γ s := hL.self_of_nhds
        have hρ : ContDiffAt ℝ ∞ ρ x₀ := by
          have h : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun x => e' (L x)) x₀ :=
            ContMDiffAt.comp x₀ (g := e')
              (contMDiffAt_extChartAt' (by rw [hLx]; simpa [e'] using hsrc t' ht' s hm)) hLs
          exact contDiffAt_const.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp x₀ h.contDiffAt)
        refine ⟨fun x => step (lo t') (hi' t') (ρ x),
          (contDiff_step _ _).contDiffAt.comp x₀ hρ, fun e => ?_, ?_⟩
        · subst e
          rw [EventuallyEq.deriv_eq (f := step (lo t') (hi' t'))]
          · exact deriv_step_pos ((hlo t' ht' s hm).1 (by linarith))
              ((hhi t' ht' s hm).1 (by linarith))
          · filter_upwards [hptarget] with x hx
            show step _ _ (ε t' * e' (e'.symm (p x)) 1) = _
            rw [e'.right_inv hx]
            congr 1
            show ε t' * (ε t' * x) = x
            rw [← mul_assoc, hε t' ht', one_mul]
        · filter_upwards [hL, Ioo_mem_nhds hsI.1 hsI.2, Ioo_mem_nhds h₁ h₂] with u hu hu₁ hu₂
          show _ = step _ _ (ε t' * e' (L (v t u)) 1)
          rw [hu]
          exact hGJ t' u ⟨Ioo_subset_Icc_self hu₂, Ioo_subset_Icc_self hu₁⟩
      refine ⟨Φ, hΦs, ?_, hpos, heq⟩
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
        (heq.and (hev.and (eventually_mem_set.2 (Icc_mem_nhds hsI.1 hsI.2))))
      set K := Icc (s - r / 2) (s + r / 2)
      have hK : ∀ u ∈ K, G t' u = Φ (v t u) ∧ u ∈ J t ∧ u ∈ Icc (0 : ℝ) 1 := fun u hu => by
        obtain ⟨h₁, h₂, h₃⟩ := hball (y := u) (by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hu.1, hu.2])
        exact ⟨h₁, h₂.1, h₃⟩
      have hKm : s - r / 2 ∈ K ∧ s + r / 2 ∈ K ∧ s ∈ K :=
        ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩, by linarith, by linarith⟩
      have hnb : v t '' K ∈ 𝓝 x₀ := by
        refine mem_of_superset (Icc_mem_nhds
          (hv t ht (hK _ hKm.1).2.1 hsJ (by linarith))
          (hv t ht hsJ (hK _ hKm.2.1).2.1 (by linarith))) ?_
        exact intermediate_value_Icc (by linarith)
          ((hvc t ht).mono fun u hu => (hK u hu).2.1)
      have hmono : MonotoneOn Φ (v t '' K) := by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ h
        rw [← (hK u hu).1, ← (hK u' hu').1]
        exact hGm t' ht' (hK u hu).2.2 (hK u' hu').2.2
          (((hv t ht).le_iff_le (hK u hu).2.1 (hK u' hu').2.1).1 h)
      refine HasDerivWithinAt.nonneg_of_monotoneOn ?_
        ((hΦs.differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt (s := v t '' K)) hmono
      exact accPt_iff_nhds.2 fun U hU => by
        obtain ⟨l, hl, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hnb)
        refine ⟨x₀ + l / 2, hsub ?_, by linarith⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
    choose Φ hΦs hΦn hΦp hΦe using hΦ
    set Ψ : ℝ → ℝ := fun x => ∑ t' ∈ T, Φ t' x
    have hΨs : ContDiffAt ℝ ∞ Ψ x₀ := ContDiffAt.sum fun t' _ => hΦs t'
    have hd1 : HasDerivAt Ψ (∑ t' ∈ T, deriv (Φ t') x₀) x₀ := HasDerivAt.fun_sum fun t' _ =>
      ((hΦs t').differentiableAt (by simp)).hasDerivAt
    set D := ∑ t' ∈ T, deriv (Φ t') x₀
    have hD : 0 < D := Finset.sum_pos' (fun t' _ => hΦn t') ⟨⟨t, ht⟩, htT, hΦp ⟨t, ht⟩ rfl⟩
    have hΨv : ∀ᶠ u in 𝓝 s, F u = Ψ (v t u) := by
      filter_upwards [(T.eventually_all).2 fun t' _ => hΦe t'] with u hu
      exact Finset.sum_congr rfl fun t' ht' => hu t' ht'
    set x : ℝ → ℝ := fun w => v t (τ w)
    have hxc : ContinuousAt x w₀ := ContinuousAt.comp (g := v t) (f := τ) hvcs hτc.continuousAt
    have hΨx : ∀ᶠ w in 𝓝 w₀, Ψ (x w) = aff w := by
      filter_upwards [hτc.continuousAt.eventually hΨv, Icc_mem_nhds hw₀.1 hw₀.2] with w h hw
      exact h.symm.trans (hFτ w hw)
    let D' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 D hD.ne')
    have hfd : HasFDerivAt Ψ (D' : ℝ →L[ℝ] ℝ) x₀ := hd1.hasFDerivAt.congr_fderiv (by
      ext
      simp [D'])
    set inv := hΨs.localInverse hfd (by simp)
    have hinv : ∀ᶠ y in 𝓝 x₀, inv (Ψ y) = y :=
      (hΨs.hasStrictFDerivAt' hfd (by simp)).eventually_left_inverse
    have hxw : x =ᶠ[𝓝 w₀] inv ∘ aff := by
      filter_upwards [hxc.eventually hinv, hΨx] with w h h'
      exact h.symm.trans (congrArg inv h')
    have hxs : ContDiffAt ℝ ∞ x w₀ := by
      refine ContDiffAt.congr_of_eventuallyEq ?_ hxw
      refine ContDiffAt.comp w₀ ?_
        ((contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffAt)
      have := hΨs.to_localInverse hfd (by simp)
      rwa [show Ψ x₀ = aff w₀ from hΨx.self_of_nhds] at this
    have hce : c =ᶠ[𝓝 w₀] L ∘ x := (hτc.continuousAt.eventually hL).mono fun w h => h.symm
    have hcs : ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ c w₀ :=
      (ContMDiffAt.comp w₀ (g := L) hLs hxs.contMDiffAt).congr_of_eventuallyEq hce
    refine ⟨hcs, fun h0' => ?_⟩
    have hx' : deriv x w₀ ≠ 0 := fun h => by
      have h₁ : HasDerivAt (Ψ ∘ x) (D * deriv x w₀) w₀ :=
        hd1.comp w₀ (hxs.differentiableAt (by simp)).hasDerivAt
      have h₂ : HasDerivAt (Ψ ∘ x) (1 * (B - A)) w₀ :=
        (((hasDerivAt_id w₀).mul_const (B - A)).const_add A).congr_of_eventuallyEq hΨx
      have h₃ := h₁.unique h₂
      rw [h, mul_zero, one_mul] at h₃
      linarith
    apply hx'
    have hes : γ s ∈ (chartAt (EuclideanHalfSpace 2) (γ t)).source := by
      simpa [e] using hsrc t ht s hsJ
    set C₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ) (𝓡∂ 2) c w₀ with hC₁
    set C₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (c w₀)
    have hec : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (e ∘ c) w₀ (C₂.comp C₁) :=
      ((contMDiffAt_extChartAt' (n := ∞) (x := γ t) (x' := c w₀)
        hes).mdifferentiableAt (by simp)).hasMFDerivAt.comp w₀
        (hcs.mdifferentiableAt (by simp)).hasMFDerivAt
    have hf : HasFDerivAt (e ∘ c) (C₂.comp C₁) w₀ := hasMFDerivAt_iff_hasFDerivAt.1 hec
    have h1d : HasDerivAt (e ∘ c) 0 w₀ := hf.hasDerivAt.congr_deriv (by
      show C₂ (C₁ (1 : ℝ)) = 0
      rw [show C₁ (1 : ℝ) = 0 from h0', map_zero])
    have h2d : HasDerivAt (fun w => ε t * e (c w) 1) (ε t * 0) w₀ :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt w₀ h1d).congr_deriv
        (map_zero _)).const_mul _
    exact h2d.deriv.trans (mul_zero _)
  refine ⟨{ toFun := c
            continuousOn := hc.comp hτc.continuousOn fun w _ => hτmem w
            zero_mem := by show γ (τ 0) ∈ _; rwa [hτ0]
            one_mem := by show γ (τ 1) ∈ _; rwa [hτ1]
            injOn := fun w hw w' hw' h => ?_
            notMem_marked := fun w hw => (hbm (hτI w hw)).2
            contMDiffOn := fun w hw => (hsm w hw).1.contMDiffWithinAt
            immersion := fun w hw => (hsm w hw).2
            interior_or_boundary := .inr fun w hw => (hbm (hτI w hw)).1 }, ?_, ?_, ?_⟩
  · have e := congrArg F (hi (hτI w hw) (hτI w' hw') h)
    rw [hFτ w (Ioo_subset_Icc_self hw), hFτ w' (Ioo_subset_Icc_self hw')] at e
    exact mul_right_cancel₀ (sub_ne_zero.2 hAB.ne') (add_left_cancel e)
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact mem_image_of_mem γ (hτI w hw)
    · rintro _ ⟨s, hs, rfl⟩
      have h₁ : A < F s := hFs (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hs) hs.1
      have h₂ : F s < B := hFs (Ioo_subset_Icc_self hs) (right_mem_Icc.2 zero_le_one) hs.2
      have hw : (F s - A) / (B - A) ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
      refine ⟨_, hw, congrArg γ (hFs.injOn (hτmem _) (Ioo_subset_Icc_self hs) ?_)⟩
      rw [hFτ _ (Ioo_subset_Icc_self hw)]
      simp only [aff]
      rw [div_mul_cancel₀ _ (sub_ne_zero.2 hAB.ne'), add_sub_cancel]
  · show γ (τ 0) = γ 0
    rw [hτ0]
  · show γ (τ 1) = γ 1
    rw [hτ1]

end Canon.MarkedSurface

end
