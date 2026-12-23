import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.ArcTube
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneArcs
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.LensArcs
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.LensChords
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straightening the chords of the half disc

The chords of a curve system across the half disc are carried by a motion with compact support in
the open half disc onto graphs over the relative height, one for each chord and in the same order at
every height.

## Main results

* `Canon.PlaneCurves.exists_motion_lensGraphs`
-/

noncomputable section

open Complex Set Filter Function Metric
open scoped Topology ContDiff Real Manifold

namespace Canon.PlaneCurves

/-- A function smooth on an open set times one supported in it is smooth. -/
private lemma contDiff_mul_of_tsupport {α g : ℝ → ℝ} {W : Set ℝ} (hW : IsOpen W)
    (hα : ContDiff ℝ ∞ α) (hg : ContDiffOn ℝ ∞ g W) (h : tsupport α ⊆ W) :
    ContDiff ℝ ∞ fun t => α t * g t := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  by_cases ht : t ∈ W
  · exact hα.contDiffAt.mul (hg.contDiffAt (hW.mem_nhds ht))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h' => ht (h h')] with s hs
    simp [hs]

/-- Smooth functions of values in an interval and in a fixed order which follow given germs at `0`
and at `1`. -/
private lemma exists_ordered_blend {n : ℕ} {a b : Fin n → ℝ} {g₀ g₁ : Fin n → ℝ → ℝ}
    {W₀ W₁ : Fin n → Set ℝ} (hW₀ : ∀ i, IsOpen (W₀ i)) (hW₁ : ∀ i, IsOpen (W₁ i))
    (h0W : ∀ i, 0 ∈ W₀ i) (h1W : ∀ i, 1 ∈ W₁ i) (hg₀ : ∀ i, ContDiffOn ℝ ∞ (g₀ i) (W₀ i))
    (hg₁ : ∀ i, ContDiffOn ℝ ∞ (g₁ i) (W₁ i)) (h0 : ∀ i, g₀ i 0 = a i) (h1 : ∀ i, g₁ i 1 = b i)
    (ha : ∀ i, |a i| < 1) (hb : ∀ i, |b i| < 1) (hinj : Injective a)
    (hord : ∀ i j, a i < a j → b i < b j) :
    ∃ (f : Fin n → ℝ → ℝ) (δ : ℝ), 0 < δ ∧ (∀ i, ContDiff ℝ ∞ (f i)) ∧
      (∀ i t, |f i t| ≤ 1 - δ) ∧ (∀ i j, i ≠ j → ∀ t, f i t ≠ f j t) ∧
      (∀ i, f i =ᶠ[𝓝 0] g₀ i) ∧ ∀ i, f i =ᶠ[𝓝 1] g₁ i := by
  have hgood : ∀ (g : Fin n → ℝ → ℝ) (W : Fin n → Set ℝ) (x : ℝ), (∀ i, IsOpen (W i)) →
      (∀ i, x ∈ W i) → (∀ i, ContDiffOn ℝ ∞ (g i) (W i)) → (∀ i, |g i x| < 1) →
      (∀ i j, a i < a j → g i x < g j x) → ∀ᶠ t in 𝓝 x, ∀ i, t ∈ W i ∧ |g i t| < 1 ∧
        ∀ j, a i < a j → g i t < g j t := by
    intro g W x hW hxW hg hx hxlt
    have hc : ∀ i, ContinuousAt (g i) x := fun i =>
      ((hg i).contDiffAt ((hW i).mem_nhds (hxW i))).continuousAt
    refine eventually_all.2 fun i => ((hW i).eventually_mem (hxW i)).and
      (((hc i).abs.eventually_lt_const (hx i)).and (eventually_all.2 fun j => ?_))
    by_cases hij : a i < a j
    · exact ((hc i).eventually_lt (hc j) (hxlt i j hij)).mono fun _ h _ => h
    · exact .of_forall fun _ h => absurd h hij
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.eventually_nhds_iff_ball.1
    (hgood g₀ W₀ 0 hW₀ h0W hg₀ (fun i => by rw [h0]; exact ha i)
      fun i j h => by rw [h0, h0]; exact h)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.1
    (hgood g₁ W₁ 1 hW₁ h1W hg₁ (fun i => by rw [h1]; exact hb i)
      fun i j h => by rw [h1, h1]; exact hord i j h)
  set r := min (min r₀ r₁) (1 / 3)
  have hr : 0 < r := lt_min (lt_min hr₀ hr₁) (by norm_num)
  let α : ContDiffBump (0 : ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let β : ContDiffBump (1 : ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hα : ∀ t : ℝ, α t ≠ 0 → t ∈ ball (0 : ℝ) (r / 2) := fun t ht =>
    α.support_eq.subset ht
  have hβ : ∀ t : ℝ, β t ≠ 0 → t ∈ ball (1 : ℝ) (r / 2) := fun t ht =>
    β.support_eq.subset ht
  have hr13 : r ≤ 1 / 3 := min_le_right _ _
  have hαβ : ∀ t : ℝ, α t ≠ 0 → β t = 0 := fun t ht => by
    by_contra h
    have h₁ := abs_lt.1 (Real.dist_eq t 0 ▸ mem_ball.1 (hα t ht))
    have h₂ := abs_lt.1 (Real.dist_eq t 1 ▸ mem_ball.1 (hβ t h))
    linarith [h₁.2, h₂.1]
  set m : Fin n → ℝ → ℝ := fun i t => a i + (b i - a i) * Real.smoothTransition t
  set f : Fin n → ℝ → ℝ := fun i t =>
    α t * g₀ i t + β t * g₁ i t + (1 - α t - β t) * m i t with hf
  have hsub₀ : ∀ t ∈ ball (0 : ℝ) r, t ∈ ball (0 : ℝ) r₀ :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hsub₁ : ∀ t ∈ ball (1 : ℝ) r, t ∈ ball (1 : ℝ) r₁ :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have hsm : ∀ i, ContDiff ℝ ∞ (f i) := fun i => by
    have hm : ContDiff ℝ ∞ (m i) :=
      contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
    refine ((contDiff_mul_of_tsupport (hW₀ i) α.contDiff (hg₀ i) fun t ht => ?_).add
      (contDiff_mul_of_tsupport (hW₁ i) β.contDiff (hg₁ i) fun t ht => ?_)).add
        (((contDiff_const.sub α.contDiff).sub β.contDiff).mul hm)
    · refine (hball₀ t (hsub₀ t ?_) i).1
      rw [α.tsupport_eq] at ht
      exact closedBall_subset_ball (by show r / 2 < r; linarith) ht
    · refine (hball₁ t (hsub₁ t ?_) i).1
      rw [β.tsupport_eq] at ht
      exact closedBall_subset_ball (by show r / 2 < r; linarith) ht
  -- a convex condition which holds for the three functions holds for the blend
  have hconv : ∀ (i : Fin n) (t : ℝ) (P : ℝ → Prop) (hP : Convex ℝ {x | P x}),
      (α t ≠ 0 → P (g₀ i t)) → (β t ≠ 0 → P (g₁ i t)) → P (m i t) → P (f i t) := by
    intro i t P hP hA hB hM
    by_cases hat : α t = 0
    · by_cases hbt : β t = 0
      · simpa [hf, hat, hbt] using hM
      · have := hP (hB hbt) hM (β.nonneg (x := t)) (sub_nonneg.2 β.le_one) (add_sub_cancel _ _)
        simpa [hf, hat] using this
    · have := hP (hA hat) hM (α.nonneg (x := t)) (sub_nonneg.2 α.le_one) (add_sub_cancel _ _)
      simpa [hf, hαβ t hat] using this
  have hm1 : ∀ i t, |m i t| < 1 := fun i t => by
    have h0' := Real.smoothTransition.nonneg t
    have h1' := Real.smoothTransition.le_one t
    have h := (convex_Ioo (-1 : ℝ) 1) (abs_lt.1 (ha i)) (abs_lt.1 (hb i))
      (sub_nonneg.2 h1') h0' (sub_add_cancel _ _)
    rw [show m i t = (1 - Real.smoothTransition t) • a i + Real.smoothTransition t • b i by
      simp only [m, smul_eq_mul]; ring]
    exact abs_lt.2 h
  have hf1 : ∀ i t, |f i t| < 1 := fun i t => by
    refine hconv i t (fun x => |x| < 1) ?_ (fun h => ?_) (fun h => ?_) (hm1 i t)
    · show Convex ℝ {x : ℝ | |x| < 1}
      simp only [abs_lt]
      exact convex_Ioo _ _
    · exact (hball₀ t (hsub₀ t (ball_subset_ball (by linarith) (hα t h))) i).2.1
    · exact (hball₁ t (hsub₁ t (ball_subset_ball (by linarith) (hβ t h))) i).2.1
  have hlt : ∀ i j, a i < a j → ∀ t, f i t < f j t := by
    intro i j hij t
    have hmlt : m i t < m j t := by
      simp only [m]
      rcases (Real.smoothTransition.le_one t).eq_or_lt with e | e
      · rw [e]; linarith [hord i j hij]
      · nlinarith [hord i j hij, Real.smoothTransition.nonneg t]
    by_cases hat : α t = 0
    · by_cases hbt : β t = 0
      · simpa [hf, hat, hbt] using hmlt
      · have := (hball₁ t (hsub₁ t (ball_subset_ball (by linarith) (hβ t hbt))) i).2.2 j hij
        simp only [hf, hat, zero_mul, zero_add, sub_zero]
        nlinarith [β.nonneg (x := t), β.le_one (x := t), lt_of_le_of_ne β.nonneg (Ne.symm hbt)]
    · have := (hball₀ t (hsub₀ t (ball_subset_ball (by linarith) (hα t hat))) i).2.2 j hij
      simp only [hf, hαβ t hat, zero_mul, add_zero, sub_zero]
      nlinarith [α.nonneg (x := t), α.le_one (x := t), lt_of_le_of_ne α.nonneg (Ne.symm hat)]
  -- outside a compact interval each function is constant
  have hout : ∀ i t, ∃ s ∈ Icc (-1 : ℝ) 2, f i t = f i s := by
    intro i t
    have hzero : ∀ s : ℝ, (s ≤ -1 ∨ 2 ≤ s) → f i s = m i s := fun s hs => by
      have e₀ : α s = 0 := by
        by_contra h
        have := abs_lt.1 (Real.dist_eq s 0 ▸ mem_ball.1 (hα s h))
        rcases hs with h' | h' <;> linarith [this.1, this.2]
      have e₁ : β s = 0 := by
        by_contra h
        have := abs_lt.1 (Real.dist_eq s 1 ▸ mem_ball.1 (hβ s h))
        rcases hs with h' | h' <;> linarith [this.1, this.2]
      simp [hf, e₀, e₁]
    rcases lt_or_ge t (-1) with h | h
    · refine ⟨-1, by norm_num, ?_⟩
      rw [hzero t (.inl h.le), hzero (-1) (.inl le_rfl)]
      simp [m, Real.smoothTransition.zero_of_nonpos (show t ≤ 0 by linarith),
        Real.smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)]
    rcases lt_or_ge 2 t with h' | h'
    · refine ⟨2, by norm_num, ?_⟩
      rw [hzero t (.inr h'.le), hzero 2 (.inr le_rfl)]
      simp [m, Real.smoothTransition.one_of_one_le (show 1 ≤ t by linarith),
        Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num)]
    exact ⟨t, ⟨h, h'⟩, rfl⟩
  have hS : IsCompact (insert (0 : ℝ) (⋃ i, (fun t => |f i t|) '' Icc (-1 : ℝ) 2)) :=
    (isCompact_iUnion fun i => isCompact_Icc.image (hsm i).continuous.abs).insert 0
  obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn (insert_nonempty _ _) continuous_id.continuousOn
  have hx1 : x < 1 := by
    rcases hx with rfl | hx
    · norm_num
    · obtain ⟨i, s, -, rfl⟩ := mem_iUnion.1 hx
      exact hf1 i s
  refine ⟨f, 1 - x, sub_pos.2 hx1, hsm, fun i t => ?_, fun i j hij t => ?_, fun i => ?_,
    fun i => ?_⟩
  · obtain ⟨s, hs, e⟩ := hout i t
    rw [sub_sub_cancel, e]
    exact hmax (.inr (mem_iUnion.2 ⟨i, mem_image_of_mem (fun t => |f i t|) hs⟩))
  · rcases (hinj.ne hij).lt_or_gt with h | h
    exacts [(hlt i j h t).ne, (hlt j i h t).ne']
  · filter_upwards [α.eventuallyEq_one] with t ht
    simp [hf, ht, hαβ t (by simp [ht])]
  · filter_upwards [β.eventuallyEq_one] with t ht
    have : α t = 0 := by_contra fun h => by simp [hαβ t h] at ht
    simp [hf, ht, this]

/-- The path along a graph over the relative height is an arc of the half plane. -/
private lemma isHalfPlaneArc_graph {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h : ∀ t, |f t| < 1) :
    IsHalfPlaneArc (lensPlane ∘ fun t => lensPoint (f t + t * I)) := by
  set γ : ℝ → ℂ := fun t => lensPoint (f t + t * I)
  have hre : ∀ t : ℝ, |((f t : ℂ) + t * I).re| < 1 := fun t => by simpa using h t
  have hcoord : ∀ t, lensCoord (γ t) = f t + t * I := fun t => lensCoord_lensPoint (hre t)
  have him : (fun t => (lensCoord (γ t)).im) = id := funext fun t => by simp [hcoord]
  have hγ : ContDiff ℝ ∞ γ := contDiff_iff_contDiffAt.2 fun t =>
    ContDiffAt.comp (g := lensPoint) t (contDiffAt_lensPoint (by simpa using h t))
      ((ofRealCLM.contDiff.comp hf).add
        (ofRealCLM.contDiff.mul (contDiff_const (c := I)))).contDiffAt
  refine isHalfPlaneArc_lensPlane hγ (fun t _ h' => ?_)
    (fun s _ t _ e => ?_) (fun t _ => by simpa [γ] using h t) (fun t ht => ?_)
    (congrFun him 0) (congrFun him 1) (by rw [him, deriv_id]; exact one_ne_zero)
    (by rw [him, deriv_id]; exact one_ne_zero)
  · have hd : HasDerivAt γ 0 t := h' ▸ (hγ.differentiable (by simp) t).hasDerivAt
    have hc := (((contDiffAt_lensCoord (show |(γ t).re| < 1 by simpa [γ] using h t))
      |>.differentiableAt (n := ∞) (by simp)).hasFDerivAt.comp_hasDerivAt t hd)
    rw [map_zero] at hc
    have h1 := imCLM.hasFDerivAt.comp_hasDerivAt t hc
    rw [map_zero, show imCLM ∘ (lensCoord ∘ γ) = id from him] at h1
    exact one_ne_zero ((hasDerivAt_id t).unique h1)
  · simpa using congrArg Complex.im
      ((hcoord s).symm.trans ((congrArg lensCoord e).trans (hcoord t)))
  · refine (mem_openLens_iff (by simpa [γ] using h t)).2 ?_
    rw [show (lensCoord (γ t)).im = t from congrFun him t]
    exact ht

variable {C : Set ℂ}

/-- **Straight chords**: a motion with compact support in the open half disc carries a curve system
across it to graphs over the relative height. -/
theorem exists_motion_lensGraphs (hC : ∀ x ∈ upperHalfBall, x ∉ C → ∀ᶠ z in 𝓝 x, z ∉ C)
    (hreg : ∀ x ∈ C ∩ upperHalfBall, IsRegularCurveAt C x)
    (hax : ∀ x ∈ C ∩ unitSegment, ∃ (q : ℂ → ℝ) (U : Set ℂ), IsOpen U ∧ x ∈ U ∧
      ContDiffOn ℝ ∞ q U ∧ C ∩ U = U ∩ q ⁻¹' {0} ∧
      Surjective (fderiv ℝ (fun z => (q z, z.im)) x))
    (hsemi : ∀ x ∈ C ∩ upperSemicircle, ∃ (q : ℂ → ℝ) (U : Set ℂ), IsOpen U ∧ x ∈ U ∧
      ContDiffOn ℝ ∞ q U ∧ C ∩ U = U ∩ q ⁻¹' {0} ∧
      Surjective (fderiv ℝ (fun z => (q z, 1 - normSq z)) x))
    (h1 : (1 : ℂ) ∉ C) (h2 : (-1 : ℂ) ∉ C)
    (hC₀ : Sutured.NoTrivialCircle upperHalfBall C)
    (hCB : ¬ Sutured.HasBigon upperHalfBall C unitSegment)
    (hAC : ¬ Sutured.HasBigon upperHalfBall upperSemicircle C) :
    ∃ (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) (K : Set ℂ) (n : ℕ) (f : Fin n → ℝ → ℝ) (δ : ℝ),
      IsCompact K ∧ K ⊆ openLens ∧ (∀ τ, ∀ x ∉ K, T.toFun τ x = x) ∧ 0 < δ ∧
      (∀ i, ContDiff ℝ ∞ (f i)) ∧ (∀ i t, |f i t| ≤ 1 - δ) ∧
      (∀ i j, i ≠ j → ∀ t, f i t ≠ f j t) ∧
      ∀ᶠ z in 𝓝ˢ upperHalfBall,
        (z ∈ T.toFun 1 '' C ↔ |z.re| < 1 ∧ ∃ i, z.re = f i (lensCoord z).im) := by
  classical
  have hCc : IsClosed (C ∩ upperHalfBall) := by
    rw [← isOpen_compl_iff, isOpen_iff_eventually]
    intro x hx
    by_cases hxH : x ∈ upperHalfBall
    · filter_upwards [hC x hxH fun h => hx ⟨h, hxH⟩] with z hz h using hz h.1
    · filter_upwards [isCompact_upperHalfBall.isClosed.isOpen_compl.mem_nhds hxH] with z hz h
      exact hz h.2
  obtain ⟨n, c, hcc, hci, hc0, hc1, hcmid, hdisj, hCeq⟩ :=
    exists_lensChords hCc hreg hax hsemi h1 h2 hC₀ hCB hAC
  have hmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, c i t ∈ C ∩ upperHalfBall := fun i t ht =>
    hCeq.superset (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- no chord touches a corner
  have hre : ∀ z ∈ C ∩ upperHalfBall, |z.re| < 1 := fun z ⟨hzC, hzn, hzi⟩ => by
    rw [mem_closedBall_zero_iff] at hzn
    refine ((abs_re_le_norm z).trans hzn).lt_of_ne fun e => ?_
    have hz0 : z.im = 0 := by
      have hsq := normSq_eq_norm_sq z
      rw [normSq_apply] at hsq
      nlinarith [norm_nonneg z, sq_abs z.re]
    rcases eq_or_eq_neg_of_abs_eq e with h | h
    · exact h1 ((show (1 : ℂ) = z from Complex.ext (by simp [h]) (by simp [hz0])) ▸ hzC)
    · exact h2 ((show (-1 : ℂ) = z from Complex.ext (by simp [h]) (by simp [hz0])) ▸ hzC)
  have hη0 : ∀ i, (lensCoord (c i 0)).im = 0 := fun i => by
    simp [(mem_unitSegment.1 (hc0 i)).1]
  have hη1 : ∀ i, (lensCoord (c i 1)).im = 1 := fun i => by
    have hr := hre _ (hmem i 1 h1I)
    have hI := (mem_upperHalfBall_iff hr).1 (hmem i 1 h1I).2
    refine hI.2.eq_or_lt.resolve_right fun hlt => ?_
    rcases hI.1.eq_or_lt with e | e
    · rw [lensCoord_im, eq_comm, div_eq_zero_iff] at e
      rcases e with e | e
      · have hn := (hc1 i).1
        rw [← abs_re_eq_norm.2 e] at hn
        exact hr.ne hn
      · exact (sqrt_one_sub_sq_pos hr).ne' e
    · exact ((mem_openLens_iff hr).2 ⟨e, hlt⟩).2.ne (hc1 i).1
  -- smooth parameters of the chords
  have hpar : ∀ i, ∃ γ : ℝ → ℂ, ContDiff ℝ ∞ γ ∧ γ 0 = c i 0 ∧ γ 1 = c i 1 ∧
      InjOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = c i '' Icc 0 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝 t, γ s ∈ C := by
    intro i
    have hrg : ∀ t ∈ Icc (0 : ℝ) 1, IsRegularCurveAt C (c i t) := fun t ht => hreg _ (hmem i t ht)
    have hmC : MapsTo (c i) (Icc 0 1) C := fun t ht => (hmem i t ht).1
    obtain ⟨q, hq, hqC, hqd⟩ := exists_arc_definingFunction (hcc i) (hci i) hmC hrg
    obtain ⟨Γ, hΓ, hΓq, hΓ0, hΓ1, hΓi, hΓim, hΓd⟩ :=
      exists_arc_parameter hq (hcc i) (hci i) hmC hqC hqd hrg
    have hI : (fun t : ℝ => 2 * t - 1) '' Icc 0 1 = Icc (-1 : ℝ) 1 := by
      rw [show (fun t : ℝ => 2 * t - 1) = (· + -1) ∘ (2 * ·) from funext fun t => by simp; ring,
        image_comp, image_mul_left_Icc (by norm_num) zero_le_one, image_add_const_Icc]
      norm_num
    refine ⟨fun t => Γ (2 * t - 1), hΓ.comp (by fun_prop), by simpa using hΓ0,
      by norm_num [hΓ1], fun s hs t ht e => ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
    · linarith [hΓi (hI.subset (mem_image_of_mem _ hs)) (hI.subset (mem_image_of_mem _ ht)) e]
    · rw [← hΓim, ← hI, image_image]
    · have hd := ((hΓ.differentiable (by simp) (2 * t - 1)).hasDerivAt.scomp t
        (((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1))
      have := hΓd _ (hI.subset (mem_image_of_mem _ ht))
      rw [show deriv (fun t => Γ (2 * t - 1)) t = _ from hd.deriv]
      exact smul_ne_zero (by norm_num) this
    · obtain ⟨t', ht', he⟩ := hΓim.subset
        (mem_image_of_mem Γ (hI.subset (mem_image_of_mem _ ht)))
      have hlim : Tendsto (fun s => Γ (2 * s - 1)) (𝓝 t) (𝓝 (c i t')) := by
        rw [he]
        exact (hΓ.continuous.comp (by fun_prop)).tendsto t
      filter_upwards [hlim.eventually (hqd t' ht').2] with s hs
      exact hs (hΓq _)
  choose γ hγ hγ0 hγ1 hγi hγim hγd hγC using hpar
  have hγmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, γ i t ∈ C ∩ upperHalfBall := fun i t ht => by
    obtain ⟨s, hs, e⟩ := (hγim i).subset (mem_image_of_mem _ ht)
    exact e ▸ hmem i s hs
  have hγmid : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, γ i t ∈ openLens := fun i t ht => by
    obtain ⟨s, hs, e⟩ := (hγim i).subset (mem_image_of_mem _ (Ioo_subset_Icc_self ht))
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, ← hγ0] at e
      exact absurd (hγi i h0I (Ioo_subset_Icc_self ht) e) ht.1.ne
    rcases hs.2.eq_or_lt with h' | h'
    · rw [h', ← hγ1] at e
      exact absurd (hγi i h1I (Ioo_subset_Icc_self ht) e) ht.2.ne'
    exact e ▸ hcmid i s ⟨h, h'⟩
  -- germs at the ends
  have hnsq : ∀ x : ℂ, DifferentiableAt ℝ (fun w : ℂ => 1 - normSq w) x := fun x =>
    (contDiff_const.sub ((reCLM.contDiff.mul reCLM.contDiff).add
      (imCLM.contDiff.mul imCLM.contDiff)) : ContDiff ℝ ∞ fun w : ℂ => 1 - normSq w).differentiable
        (by simp) x
  have hgerm₀ : ∀ i, ∃ (g : ℝ → ℝ) (W : Set ℝ), IsOpen W ∧ 0 ∈ W ∧ ContDiffOn ℝ ∞ g W ∧
      g 0 = (c i 0).re ∧ ∀ᶠ z in 𝓝 (c i 0), z ∈ C ↔ z.re = g (lensCoord z).im := by
    intro i
    obtain ⟨q, U, hU, hxU, hq, hqC, hs⟩ := hax _ ⟨(hmem i 0 h0I).1, hc0 i⟩
    have hr := hre _ (hmem i 0 h0I)
    have h := exists_graph_lensCoord hr (hmem i 0 h0I).1 ⟨q, U, hU, hxU, hq, hqC,
      surjective_fderiv_prod_lensCoord hr
        ((hq.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
        imCLM.differentiableAt (inv_ne_zero (sqrt_one_sub_sq_pos hr).ne')
        (by rw [fderiv_lensCoord_im_axis hr (mem_unitSegment.1 (hc0 i)).1,
          imCLM.hasFDerivAt.fderiv]) hs⟩
    rwa [hη0 i] at h
  have hgerm₁ : ∀ i, ∃ (g : ℝ → ℝ) (W : Set ℝ), IsOpen W ∧ 1 ∈ W ∧ ContDiffOn ℝ ∞ g W ∧
      g 1 = (c i 1).re ∧ ∀ᶠ z in 𝓝 (c i 1), z ∈ C ↔ z.re = g (lensCoord z).im := by
    intro i
    obtain ⟨q, U, hU, hxU, hq, hqC, hs⟩ := hsemi _ ⟨(hmem i 1 h1I).1, hc1 i⟩
    have hr := hre _ (hmem i 1 h1I)
    have h := exists_graph_lensCoord hr (hmem i 1 h1I).1 ⟨q, U, hU, hxU, hq, hqC,
      surjective_fderiv_prod_lensCoord hr
        ((hq.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)) (hnsq _)
        (neg_ne_zero.2 (inv_ne_zero (mul_ne_zero two_ne_zero
          (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hr)).ne')))
        (fderiv_lensCoord_im_semicircle hr (hη1 i)) hs⟩
    rwa [hη1 i] at h
  choose g₀ W₀ hW₀ h0W hg₀ hg₀0 hg₀C using hgerm₀
  choose g₁ W₁ hW₁ h1W hg₁ hg₁1 hg₁C using hgerm₁
  -- the order of the chords
  have hinj : Injective fun i => (c i 0).re := fun i j e => by
    by_contra hij
    refine disjoint_left.1 (hdisj hij) (mem_image_of_mem _ h0I) ⟨0, h0I, ?_⟩
    exact Complex.ext e.symm (by rw [(mem_unitSegment.1 (hc0 i)).1, (mem_unitSegment.1 (hc0 j)).1])
  have hord : ∀ i j, (c i 0).re < (c j 0).re → (c i 1).re < (c j 1).re := fun i j hij =>
    re_lt_re_of_disjoint (hcc i) (hcc j) (fun t ht => ⟨hre _ (hmem i t ht), (hmem i t ht).2⟩)
      (fun t ht => ⟨hre _ (hmem j t ht), (hmem j t ht).2⟩) (hη0 i) (hη0 j) (hη1 i) (hη1 j)
      (hdisj fun e => hij.ne (by rw [e])) hij
  obtain ⟨f, δ, hδ, hf, hfb, hfne, hf₀, hf₁⟩ := exists_ordered_blend hW₀ hW₁ h0W h1W hg₀ hg₁
    hg₀0 hg₁1 (fun i => hre _ (hmem i 0 h0I)) (fun i => hre _ (hmem i 1 h1I)) hinj hord
  have hf1 : ∀ i t, |f i t| < 1 := fun i t => by linarith [hfb i t]
  set gr : Fin n → ℝ → ℂ := fun i t => lensPoint (f i t + t * I)
  have hgrre : ∀ i t, |(gr i t).re| < 1 := fun i t => by simpa [gr] using hf1 i t
  have hgrc : ∀ i t, lensCoord (gr i t) = f i t + t * I := fun i t =>
    lensCoord_lensPoint (by simpa using hf1 i t)
  have hgr0 : ∀ i, gr i 0 = c i 0 := fun i => by
    have h : lensCoord (gr i 0) = lensCoord (c i 0) :=
      Complex.ext (by simp [hgrc, (hf₀ i).eq_of_nhds, hg₀0, lensCoord_re])
        (by rw [hη0]; simp [hgrc])
    rw [← lensPoint_lensCoord (hgrre i 0), h, lensPoint_lensCoord (hre _ (hmem i 0 h0I))]
  have hgr1 : ∀ i, gr i 1 = c i 1 := fun i => by
    have h : lensCoord (gr i 1) = lensCoord (c i 1) :=
      Complex.ext (by simp [hgrc, (hf₁ i).eq_of_nhds, hg₁1, lensCoord_re])
        (by rw [hη1]; simp [hgrc])
    rw [← lensPoint_lensCoord (hgrre i 1), h, lensPoint_lensCoord (hre _ (hmem i 1 h1I))]
  -- transversal ends
  have htrans : ∀ (i : Fin n) (t : ℝ) (g : ℝ → ℝ), t ∈ Icc (0 : ℝ) 1 →
      DifferentiableAt ℝ g (lensCoord (γ i t)).im →
      (∀ᶠ z in 𝓝 (γ i t), z ∈ C ↔ z.re = g (lensCoord z).im) →
      deriv (fun s => (lensCoord (γ i s)).im) t ≠ 0 := by
    intro i t g ht hg hgC h0
    have hr := hre _ (hγmem i t ht)
    have hρ : HasDerivAt (fun s => lensCoord (γ i s)) (deriv (fun s => lensCoord (γ i s)) t) t :=
      (((contDiffAt_lensCoord hr).comp t (hγ i).contDiffAt).differentiableAt (n := ∞)
        (by simp)).hasDerivAt
    have hI := imCLM.hasFDerivAt.comp_hasDerivAt t hρ
    rw [show deriv (fun s => (lensCoord (γ i s)).im) t = _ from hI.deriv] at h0
    have hRe : HasDerivAt (fun s => (lensCoord (γ i s)).re) 0 t := by
      have hcomp := hg.hasDerivAt.comp t hI
      rw [h0, mul_zero] at hcomp
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hγC i t ht, ((hγ i).continuous.tendsto t).eventually hgC] with s hs hs'
      simpa using hs'.1 hs
    have hd0 : deriv (fun s => lensCoord (γ i s)) t = 0 := Complex.ext
      ((reCLM.hasFDerivAt.comp_hasDerivAt t hρ).unique hRe) (by simpa using h0)
    exact hγd i t ht (deriv_eq_zero_of_lensCoord (hγ i).continuous.continuousAt hr (hd0 ▸ hρ))
  have hu : ∀ i, IsHalfPlaneArc (lensPlane ∘ γ i) := fun i => by
    refine isHalfPlaneArc_lensPlane (hγ i) (hγd i) (hγi i) (fun t ht => hre _ (hγmem i t ht))
      (hγmid i) (by rw [hγ0]; exact hη0 i) (by rw [hγ1]; exact hη1 i)
      (htrans i 0 (g₀ i) h0I ?_ ?_) (htrans i 1 (g₁ i) h1I ?_ ?_)
    · rw [hγ0, hη0]
      exact ((hg₀ i).contDiffAt ((hW₀ i).mem_nhds (h0W i))).differentiableAt (by simp)
    · rw [hγ0]; exact hg₀C i
    · rw [hγ1, hη1]
      exact ((hg₁ i).contDiffAt ((hW₁ i).mem_nhds (h1W i))).differentiableAt (by simp)
    · rw [hγ1]; exact hg₁C i
  have hv : ∀ i, IsHalfPlaneArc (lensPlane ∘ gr i) := fun i => isHalfPlaneArc_graph (hf i) (hf1 i)
  have hIoc : ∀ z, |z.re| < 1 → z ∈ upperHalfBall → (lensCoord z).im ∈ Ioc (-1 : ℝ) 1 :=
    fun z hz hzH => by
      have h := (mem_upperHalfBall_iff hz).1 hzH
      exact ⟨by linarith [h.1], h.2⟩
  have hgrH : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, gr i t ∈ upperHalfBall := fun i t ht =>
    (mem_upperHalfBall_iff (hgrre i t)).2 (by simpa [hgrc] using ht)
  have hPinj : ∀ z w : ℂ, |z.re| < 1 → z ∈ upperHalfBall → |w.re| < 1 → w ∈ upperHalfBall →
      lensPlane z = lensPlane w → z = w := fun z w hz hzH hw hwH e => by
    rw [← lensPlaneInv_lensPlane hz (hIoc z hz hzH), e, lensPlaneInv_lensPlane hw (hIoc w hw hwH)]
  have hdu : Pairwise (Disjoint on fun i => (lensPlane ∘ γ i) '' Icc 0 1) := by
    intro i j hij
    show Disjoint ((lensPlane ∘ γ i) '' _) ((lensPlane ∘ γ j) '' _)
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
    have e' := hPinj _ _ (hre _ (hγmem j t ht)) (hγmem j t ht).2 (hre _ (hγmem i s hs))
      (hγmem i s hs).2 e
    refine disjoint_left.1 (hdisj hij) ((hγim i).subset (mem_image_of_mem _ hs)) ?_
    exact e' ▸ (hγim j).subset (mem_image_of_mem _ ht)
  have hdv : Pairwise (Disjoint on fun i => (lensPlane ∘ gr i) '' Icc 0 1) := by
    intro i j hij
    show Disjoint ((lensPlane ∘ gr i) '' _) ((lensPlane ∘ gr j) '' _)
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e⟩
    have e' := congrArg lensCoord
      (hPinj _ _ (hgrre j t) (hgrH j t ht) (hgrre i s) (hgrH i s hs) e)
    rw [hgrc, hgrc] at e'
    have het : t = s := by simpa using congrArg Complex.im e'
    subst het
    exact hfne j i hij.symm t (by simpa using congrArg Complex.re e')
  -- near its ends each graph runs along the chord
  have hsame : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, (lensCoord (γ i s)).im = t →
      (γ i s).re = f i t → (lensPlane ∘ gr i) t ∈ (lensPlane ∘ γ i) '' Icc 0 1 := by
    intro i s hs t hη hr
    refine ⟨s, hs, ?_⟩
    have e : lensCoord (γ i s) = lensCoord (gr i t) :=
      Complex.ext (by simp [hgrc, hr, lensCoord_re]) (by simp [hgrc, hη, -lensCoord_im])
    show lensPlane (γ i s) = lensPlane (gr i t)
    rw [lensPlane, lensPlane, e]
  have hηc : ∀ i, ContinuousOn (fun s => (lensCoord (γ i s)).im) (Icc 0 1) := fun i s hs =>
    ((continuous_im.continuousAt.comp (contDiffAt_lensCoord (hre _ (hγmem i s hs))).continuousAt)
      |>.comp (hγ i).continuous.continuousAt).continuousWithinAt
  have hfol0 : ∀ i, ∀ᶠ t in 𝓝[≥] (0 : ℝ),
      (lensPlane ∘ gr i) t ∈ (lensPlane ∘ γ i) '' Icc 0 1 := by
    intro i
    have hlim : Tendsto (γ i) (𝓝 0) (𝓝 (c i 0)) := hγ0 i ▸ (hγ i).continuous.tendsto 0
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((hγC i 0 h0I).and (hlim.eventually (hg₀C i)))
    set s₀ := min (ε / 2) (1 / 2)
    have hs0 : 0 < s₀ := lt_min (half_pos hε) (by norm_num)
    have hs1 : s₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hpos : 0 < (lensCoord (γ i s₀)).im :=
      ((mem_openLens_iff (hre _ (hγmem i _ ⟨hs0.le, hs1.le⟩))).1 (hγmid i _ ⟨hs0, hs1⟩)).1
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpos), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hf₀ i)] with t ht ht0 hft
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc hs0.le
      ((hηc i).mono (Icc_subset_Icc_right hs1.le)) (show t ∈ Icc _ _ from
        ⟨by rw [hγ0, hη0]; exact ht0, le_of_lt ht⟩)
    have hsb : s ∈ ball (0 : ℝ) ε := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2, min_le_left (ε / 2) (1 / 2 : ℝ)]
    simp only at e
    refine hsame i s ⟨hs.1, hs.2.trans hs1.le⟩ t e ?_
    rw [(hball s hsb).2.1 (hball s hsb).1, e, hft]
  have hfol1 : ∀ i, ∀ᶠ t in 𝓝[≤] (1 : ℝ),
      (lensPlane ∘ gr i) t ∈ (lensPlane ∘ γ i) '' Icc 0 1 := by
    intro i
    have hlim : Tendsto (γ i) (𝓝 1) (𝓝 (c i 1)) := hγ1 i ▸ (hγ i).continuous.tendsto 1
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((hγC i 1 h1I).and (hlim.eventually (hg₁C i)))
    set s₀ := max (1 - ε / 2) (1 / 2)
    have hs1 : s₀ < 1 := max_lt (by linarith) (by norm_num)
    have hs0 : 0 < s₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hlt : (lensCoord (γ i s₀)).im < 1 :=
      ((mem_openLens_iff (hre _ (hγmem i _ ⟨hs0.le, hs1.le⟩))).1 (hγmid i _ ⟨hs0, hs1⟩)).2
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hf₁ i)] with t ht ht1 hft
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc hs1.le
      ((hηc i).mono (Icc_subset_Icc_left hs0.le)) (show t ∈ Icc _ _ from
        ⟨le_of_lt ht, by rw [hγ1, hη1]; exact ht1⟩)
    have hsb : s ∈ ball (1 : ℝ) ε := by
      rw [mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
      linarith [hs.1, le_max_left (1 - ε / 2) (1 / 2 : ℝ)]
    simp only at e
    refine hsame i s ⟨hs0.le.trans hs.1, hs.2⟩ t e ?_
    rw [(hball s hsb).2.1 (hball s hsb).1, e, hft]
  -- the motion of the half plane, carried back
  obtain ⟨TH, K₀, hK₀, hK₀H, hfixH, himg⟩ := exists_motion_halfPlaneArcs n _ _ hu hv hdu hdv
    (fun i => by simp [hgr0, hγ0]) (fun i => by simp [hgr1, hγ1]) hfol0 hfol1
  have hinvc : ContDiffOn ℝ ∞ lensPlaneInv upperHalfSet := fun u hu =>
    (contDiffAt_lensPlaneInv hu).contDiffWithinAt
  obtain ⟨T, hfix, hT⟩ := exists_motion_conj isOpen_upperHalfSet isOpen_openLens hinvc
    (fun z hz => (contDiffAt_lensPlane (abs_re_lt_one hz)).contDiffWithinAt)
    (fun u hu => (lensPlaneInv_mem hu).1) (fun z hz => im_lensPlane_pos hz)
    (fun u hu => (lensPlaneInv_mem hu).2)
    (fun z hz => lensPlaneInv_lensPlane (abs_re_lt_one hz)
      (hIoc z (abs_re_lt_one hz) (openLens_subset hz))) TH hK₀ hK₀H hfixH
  set K := lensPlaneInv '' K₀
  have hK : IsCompact K := hK₀.image_of_continuousOn (hinvc.continuousOn.mono hK₀H)
  have hKL : K ⊆ openLens := image_subset_iff.2 fun u hu => (lensPlaneInv_mem (hK₀H hu)).1
  have hTinj : Injective (T.toFun 1) := LeftInverse.injective (T.left_inv 1)
  -- the image in the open half disc
  have hTL : ∀ z ∈ openLens, (z ∈ T.toFun 1 '' C ↔ ∃ i, z.re = f i (lensCoord z).im) := by
    intro z hz
    have hzr := abs_re_lt_one hz
    have hzη := (mem_openLens_iff hzr).1 hz
    refine ⟨fun ⟨w, hwC, hwz⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩
    · have hwL : w ∈ openLens := by
        by_contra hw
        rw [hfix 1 w fun h => hw (hKL h)] at hwz
        exact hw (hwz ▸ hz)
      obtain ⟨i, hwi⟩ := mem_iUnion.1 (hCeq.subset ⟨hwC, openLens_subset hwL⟩)
      obtain ⟨s, hs, rfl⟩ := (hγim i).superset hwi
      have hP : lensPlane z = TH.toFun 1 (lensPlane (γ i s)) := by
        have h := hT 1 (lensPlane (γ i s)) (im_lensPlane_pos hwL)
        rw [lensPlaneInv_lensPlane (abs_re_lt_one hwL)
          (hIoc _ (abs_re_lt_one hwL) (openLens_subset hwL)), hwz] at h
        rw [h, (lensPlaneInv_mem (im_toFun_pos hK₀H hfixH 1 (im_lensPlane_pos hwL))).2]
      obtain ⟨t, ht, e⟩ := (himg i).subset
        (mem_image_of_mem (TH.toFun 1) (mem_image_of_mem (lensPlane ∘ γ i) hs))
      have hzt : gr i t = z := hPinj _ _ (hgrre i t) (hgrH i t ht) hzr (openLens_subset hz)
        (e.trans hP.symm)
      exact ⟨i, by rw [← hzt, hgrc]; simp [gr]⟩
    · have hzg : gr i (lensCoord z).im = z := by
        show lensPoint _ = _
        rw [← hi, ← lensCoord_re z, re_add_im, lensPoint_lensCoord hzr]
      obtain ⟨_, ⟨s, hs, rfl⟩, hTs⟩ := (himg i).superset
        (mem_image_of_mem (lensPlane ∘ gr i) (Ioo_subset_Icc_self hzη))
      simp only [comp_apply, hzg] at hTs
      have hpos : 0 < (lensPlane (γ i s)).im := by
        rcases hs.1.eq_or_lt with h | h
        · have h0 : (lensPlane (γ i s)).im = 0 := by rw [← h]; exact (hu i).im_zero
          rw [(eventually_toFun_eq hK₀ hK₀H hfixH 1 h0.le).self_of_nhds] at hTs
          exact absurd h0 (hTs ▸ im_lensPlane_pos hz).ne'
        rcases hs.2.eq_or_lt with h' | h'
        · have h0 : (lensPlane (γ i s)).im = 0 := by rw [h']; exact (hu i).im_one
          rw [(eventually_toFun_eq hK₀ hK₀H hfixH 1 h0.le).self_of_nhds] at hTs
          exact absurd h0 (hTs ▸ im_lensPlane_pos hz).ne'
        · exact im_lensPlane_pos (hγmid i s ⟨h, h'⟩)
      refine ⟨γ i s, (hγmem i s hs).1, ?_⟩
      have h := hT 1 _ hpos
      rw [lensPlaneInv_lensPlane (hre _ (hγmem i s hs))
        (hIoc _ (hre _ (hγmem i s hs)) (hγmem i s hs).2), hTs,
        lensPlaneInv_lensPlane hzr (hIoc _ hzr (openLens_subset hz))] at h
      exact h
  refine ⟨T, K, n, f, δ, hK, hKL, hfix, hδ, hf, hfb, hfne, ?_⟩
  rw [eventually_nhdsSet_iff_forall]
  intro x hx
  by_cases hxL : x ∈ openLens
  · filter_upwards [isOpen_openLens.mem_nhds hxL] with z hz
    rw [hTL z hz]
    exact (and_iff_right (abs_re_lt_one hz)).symm
  -- at the sides the motion stands still
  have hsame' : ∀ᶠ z in 𝓝 x, z ∈ T.toFun 1 '' C ↔ z ∈ C := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hxL (hKL h)] with z hz
    refine ⟨fun ⟨w, hw, e⟩ => ?_, fun h => ⟨z, h, hfix 1 z hz⟩⟩
    rwa [← hTinj (e.trans (hfix 1 z hz).symm)]
  by_cases hxC : x ∈ C
  · have hxr := hre x ⟨hxC, hx⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hCeq.subset ⟨hxC, hx⟩)
    obtain ⟨t, ht, rfl⟩ := hk
    have hend : ∃ (t₀ : ℝ) (g : Fin n → ℝ → ℝ), (∀ i, f i =ᶠ[𝓝 t₀] g i) ∧
        (lensCoord (c k t)).im = t₀ ∧ (c k t).re = g k t₀ ∧
        ∀ᶠ z in 𝓝 (c k t), z ∈ C ↔ z.re = g k (lensCoord z).im := by
      rcases ht.1.eq_or_lt with h | h
      · exact ⟨0, g₀, hf₀, h ▸ hη0 k, h ▸ (hg₀0 k).symm, h ▸ hg₀C k⟩
      rcases ht.2.eq_or_lt with h' | h'
      · exact ⟨1, g₁, hf₁, h'.symm ▸ hη1 k, h'.symm ▸ (hg₁1 k).symm, h'.symm ▸ hg₁C k⟩
      exact absurd (hcmid k t ⟨h, h'⟩) hxL
    obtain ⟨t₀, g, hfg, hηx, hxg, hgC⟩ := hend
    have hcont : ContinuousAt (fun z => (lensCoord z).im) (c k t) :=
      continuous_im.continuousAt.comp (contDiffAt_lensCoord hxr).continuousAt
    have hne : ∀ᶠ z in 𝓝 (c k t), ∀ i, i ≠ k → z.re ≠ f i (lensCoord z).im := by
      refine eventually_all.2 fun i => ?_
      by_cases hik : i = k
      · exact .of_forall fun z h => absurd hik h
      have h0 : (c k t).re - f i (lensCoord (c k t)).im ≠ 0 := by
        rw [sub_ne_zero, hxg, ← (hfg k).eq_of_nhds, hηx]
        exact hfne k i (Ne.symm hik) t₀
      filter_upwards [(continuous_re.continuousAt.sub
        ((hf i).continuous.continuousAt.comp hcont)).eventually_ne h0] with z hz _
      exact sub_ne_zero.1 hz
    have hfk : ∀ᶠ z in 𝓝 (c k t), f k (lensCoord z).im = g k (lensCoord z).im :=
      hcont.tendsto.eventually (hηx.symm ▸ hfg k)
    filter_upwards [hsame', hgC, hne, hfk,
      continuous_re.abs.continuousAt.eventually_lt_const hxr] with z h1' h2' h3 h4 h5
    rw [h1', h2']
    refine ⟨fun h => ⟨h5, k, h.trans h4.symm⟩, fun ⟨_, i, hi⟩ => ?_⟩
    by_cases hik : i = k
    · subst hik
      exact hi.trans h4
    · exact absurd hi (h3 i hik)
  · have hno : ∀ᶠ z in 𝓝 x, ¬(|z.re| < 1 ∧ ∃ i, z.re = f i (lensCoord z).im) := by
      have habs : |x.re| ≤ 1 := (abs_re_le_norm x).trans (mem_closedBall_zero_iff.1 hx.1)
      rcases habs.lt_or_eq with hxr | hxr
      · have hcont : ContinuousAt (fun z => (lensCoord z).im) x :=
          continuous_im.continuousAt.comp (contDiffAt_lensCoord hxr).continuousAt
        have h0 : ∀ i, x.re - f i (lensCoord x).im ≠ 0 := fun i => by
          rw [sub_ne_zero]
          intro e
          have hxg : gr i (lensCoord x).im = x := by
            show lensPoint _ = _
            rw [← e, ← lensCoord_re x, re_add_im, lensPoint_lensCoord hxr]
          have hI := (mem_upperHalfBall_iff hxr).1 hx
          rcases hI.1.eq_or_lt with h | h
          · rw [← h, hgr0] at hxg
            exact hxC (hxg ▸ (hmem i 0 h0I).1)
          rcases hI.2.eq_or_lt with h' | h'
          · rw [h', hgr1] at hxg
            exact hxC (hxg ▸ (hmem i 1 h1I).1)
          exact hxL ((mem_openLens_iff hxr).2 ⟨h, h'⟩)
        filter_upwards [eventually_all.2 fun i => (continuous_re.continuousAt.sub
          ((hf i).continuous.continuousAt.comp hcont)).eventually_ne (h0 i)] with z hz ⟨_, i, hi⟩
        exact hz i (sub_eq_zero.2 hi)
      · filter_upwards [continuous_re.abs.continuousAt.eventually_const_lt
          (show 1 - δ < |x.re| by rw [hxr]; linarith)] with z hz ⟨_, i, hi⟩
        rw [hi] at hz
        exact (hfb i _).not_gt hz
    filter_upwards [hsame', hC x hx hxC, hno] with z h1' h2' h3
    rw [h1']
    exact iff_of_false h2' h3

end Canon.PlaneCurves

end
