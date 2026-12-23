import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BranchAvoidance
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Existence

/-!
# Cuts through given points

A splitting is kept when its field is made linear near the critical points, and then the orbits
which miss the level of the cut are finitely many, so the points crossed by the cut are dense.
Through each of them passes a cut of the same field which near the point is a level of the
function itself: the time of crossing is changed along the orbits near the one of the point, and
the two functions, which then have the same signs, are blended.

## Main results

* `IsSplitting.exists_dense_crossed`: the crossed points are dense for some field with the same cut;
* `IsSplitting.exists_eq_sub_nhds`: the cut which is a level of the function near a crossed point.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} {h k : M → ℝ}

namespace IsFlowCut

/-- A cut moved by the flow is a cut. -/
theorem comp_flow (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) (c : ℝ) :
    IsFlowCut X fun x => h (φ c x) where
  contMDiff := hh.contMDiff.comp (hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  pos x hx := by
    have hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun y => h (φ c y) :=
      hh.contMDiff.comp (hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
    have e : (fun s => h (φ c (φ s x))) = fun s => h (φ s (φ c x)) := funext fun s => by
      rw [← hφ.map_add, ← hφ.map_add, add_comm]
    have h1 := hφ.hasDerivAt_comp (hh.contMDiff.mdifferentiable (by simp)) (φ c x) 0
    rw [hφ.map_zero] at h1
    rw [← e] at h1
    rw [hφ.differential_eq_of_hasDerivAt hs h1]
    exact hh.pos _ hx

/-- Over the crossed orbits the cut has the sign of the time since the crossing. -/
theorem pos_iff (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x : M} (hx : x ∈ crossed φ h) :
    0 < h x ↔ 0 < crossTime φ h x := by
  have hz := apply_crossTime hx
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · rcases lt_trichotomy (crossTime φ h x) 0 with hl | he | hg
    · have := hh.pos_of_lt hφ (s := 0) (t := -crossTime φ h x) (x := x)
        (by rw [hφ.map_zero]; exact hp.le) (by linarith)
      linarith
    · rw [he, neg_zero, hφ.map_zero] at hz
      linarith
    · exact hg
  · simpa [hφ.map_zero] using
      hh.pos_of_lt hφ (x := x) (s := -crossTime φ h x) (t := 0) hz.ge (by linarith)

/-- A crossed point is on the level exactly when the time since the crossing vanishes. -/
theorem eq_zero_iff (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x : M} (hx : x ∈ crossed φ h) :
    h x = 0 ↔ crossTime φ h x = 0 := by
  refine ⟨fun h0 => hh.crossTime_eq hφ (by rwa [neg_zero, hφ.map_zero]), fun h0 => ?_⟩
  simpa [h0, hφ.map_zero] using apply_crossTime hx

end IsFlowCut

variable [T2Space M] [CompactSpace M]

/-- A cut is changed along the orbits near one of its points so as to have the signs of another
cut through the point near it. -/
theorem IsFlowCut.exists_retimed (hh : IsFlowCut X h) (hk : IsFlowCut X k)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hφ : IsFlowOf φ X) {p : M} (hp : h p = 0) (hp' : k p = 0) :
    ∃ h', IsFlowCut X h' ∧ (∀ q, X q = 0 → h' q = h q) ∧
      ∀ᶠ x in 𝓝 p, (0 < h' x ↔ 0 < k x) ∧ (h' x = 0 ↔ k x = 0) := by
  set D := IsFlowCut.crossed φ h
  set T₀ := IsFlowCut.crossTime φ h
  set T₁ := IsFlowCut.crossTime φ k
  have hpD : p ∈ D := ⟨0, by rwa [hφ.map_zero]⟩
  have hpE : p ∈ IsFlowCut.crossed φ k := ⟨0, by rwa [hφ.map_zero]⟩
  have hT₀ : T₀ p = 0 := (hh.eq_zero_iff hφ hpD).1 hp
  have hT₁ : T₁ p = 0 := (hk.eq_zero_iff hφ hpE).1 hp'
  have hDo : IsOpen D := isOpen_iff_mem_nhds.2 fun x hx => (hh.contMDiffAt_crossTime hφ hx).1
  let θ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hθc : HasCompactSupport (θ : ℝ → ℝ) := θ.hasCompactSupport
  obtain ⟨B, hB⟩ := hθc.deriv.exists_bound_of_continuous
    ((θ.contDiff (n := 1)).continuous_deriv le_rfl)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  -- a neighbourhood of `p` in which the second crossing time is small
  have hsmall : ∀ᶠ y in 𝓝 p, y ∈ D ∧ y ∈ IsFlowCut.crossed φ k ∧ |T₁ y| < 1 / (B + 1) := by
    have h2 := (hk.contMDiffAt_crossTime hφ hpE).2.continuousAt.abs
    filter_upwards [hDo.mem_nhds hpD, (hk.contMDiffAt_crossTime hφ hpE).1,
      h2.eventually (eventually_lt_nhds (show |T₁ p| < 1 / (B + 1) by
        rw [hT₁, abs_zero]; positivity))] with y a b c using ⟨a, b, c⟩
  obtain ⟨N, hN, hNo, hpN⟩ := eventually_nhds_iff.1 hsmall
  obtain ⟨η, hη0, hη1, hη01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 n)
    (n := (⊤ : ℕ∞)) hNo.isClosed_compl (isClosed_singleton (x := p))
    (disjoint_singleton_right.2 fun h' => h' hpN)
  have hηN : tsupport (η : M → ℝ) ⊆ N := fun y hy => by
    by_contra hyN
    exact (notMem_tsupport_iff_eventuallyEq.2
      (eventually_nhdsSet_iff_forall.1 hη0 y hyN)) hy
  set w : M → ℝ := fun y => η y * -T₁ y
  have hws : tsupport w ⊆ N := (tsupport_mul_subset_left).trans hηN
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w := contMDiff_of_tsupport fun y hy =>
    η.contMDiff.contMDiffAt.mul (hk.contMDiffAt_crossTime hφ (hN y (hws hy)).2.1).2.neg
  have hwb : ∀ y, |w y| ≤ 1 / (B + 1) := fun y => by
    by_cases hy : w y = 0
    · rw [hy, abs_zero]; positivity
    · have hyN := hN y (hws (subset_tsupport _ hy))
      simp only [w, abs_mul, abs_neg]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans hyN.2.2.le
      exact abs_le.2 ⟨by linarith [(hη01 y).1], (hη01 y).2⟩
  set foot : M → M := fun x => φ (-T₀ x) x
  classical
  set g : M → ℝ := fun x => if x ∈ D then w (foot x) * θ (T₀ x) else 0
  have hgD : ∀ x ∈ D, ∀ s, g (φ s x) = w (foot x) * θ (T₀ x + s) := fun x hx s => by
    have hc := hh.crossTime_flow hφ hx s
    simp only [g, D, hc.1, if_true, foot, T₀, hc.2]
    rw [← hφ.map_add,
      show -(IsFlowCut.crossTime φ h x + s) + s = -IsFlowCut.crossTime φ h x by ring]
  have hinv : ∀ x, x ∉ D → ∀ s, φ s x ∉ D := fun x hx s hs => hx <| by
    have := (hh.crossTime_flow hφ hs (-s)).1
    rwa [hφ.neg_apply] at this
  set K : Set M := (fun q : ℝ × M => φ q.1 q.2) '' (Icc (-2) 2 ×ˢ tsupport w)
  have hK : IsClosed K := ((isCompact_Icc.prod (isClosed_tsupport _).isCompact).image
    hφ.continuous).isClosed
  have hKD : K ⊆ D := by
    rintro _ ⟨⟨s, y⟩, ⟨-, hy⟩, rfl⟩
    exact (hh.crossTime_flow hφ (hN y (hws hy)).1 s).1
  have hgK : ∀ x ∉ K, g x = 0 := fun x hx => by
    by_contra hne
    by_cases hxD : x ∈ D
    · simp only [g, hxD, if_true] at hne
      refine hx ⟨(T₀ x, foot x), ⟨?_, subset_tsupport _ (left_ne_zero_of_mul hne)⟩,
        hφ.apply_neg _ _⟩
      have h2 : T₀ x ∈ support (θ : ℝ → ℝ) := right_ne_zero_of_mul hne
      rw [θ.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at h2
      exact ⟨(abs_lt.1 h2).1.le, (abs_lt.1 h2).2.le⟩
    · simp [g, hxD] at hne
  have hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g := fun x => by
    by_cases hxD : x ∈ D
    · refine ContMDiffAt.congr_of_eventuallyEq ?_
        (show g =ᶠ[𝓝 x] fun y => w (foot y) * θ (T₀ y) by
          filter_upwards [hDo.mem_nhds hxD] with y hy using if_pos hy)
      have hT := (hh.contMDiffAt_crossTime hφ hxD).2
      exact (hw.contMDiffAt.comp x (hφ.contMDiff.contMDiffAt.comp x
        (hT.neg.prodMk contMDiffAt_id))).mul ((θ.contDiff.contMDiff).contMDiffAt.comp x hT)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun h' => hxD (hKD h')] with y hy using hgK y hy
  have hgd : ∀ x, ∃ d, HasDerivAt (fun s => g (φ s x)) d 0 ∧ d < 1 := fun x => by
    by_cases hxD : x ∈ D
    · refine ⟨w (foot x) * deriv θ (T₀ x), ?_, ?_⟩
      · simp only [hgD x hxD]
        have h1 : HasDerivAt (θ : ℝ → ℝ) (deriv θ (T₀ x)) (T₀ x + 0) := by
          rw [add_zero]
          exact ((θ.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
        exact (h1.comp_const_add (T₀ x) 0).const_mul _
      · refine lt_of_le_of_lt (le_abs_self _) ?_
        rw [abs_mul]
        calc |w (foot x)| * |deriv θ (T₀ x)| ≤ 1 / (B + 1) * B :=
              mul_le_mul (hwb _) (hB _) (abs_nonneg _) (by positivity)
          _ < 1 := by rw [div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
    · refine ⟨0, ?_, one_pos⟩
      have e : (fun s => g (φ s x)) = fun _ => 0 :=
        funext fun s => if_neg (hinv x hxD s)
      rw [e]
      exact hasDerivAt_const 0 0
  set h' : M → ℝ := fun x => h (φ (-g x) x)
  have hh' : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h' :=
    hh.contMDiff.comp (hφ.contMDiff.comp (hg.neg.prodMk contMDiff_id))
  refine ⟨h', ⟨hh', fun x hx => ?_⟩, fun q hq => ?_, ?_⟩
  · obtain ⟨d, hd, hd1⟩ := hgd x
    have h1 := hφ.hasDerivAt_comp (hh.contMDiff.mdifferentiable (by simp)) x (-g x)
    have h2 : HasDerivAt (fun s => -g (φ s x) + s) (-d + 1) 0 := hd.neg.add (hasDerivAt_id' 0)
    have h3 := h1.comp_of_eq (0 : ℝ) h2 (by simp [hφ.map_zero])
    have e : (fun s => h' (φ s x)) = (fun s => h (φ s x)) ∘ fun s => -g (φ s x) + s :=
      funext fun s => by simp only [h', comp_apply, hφ.map_add]
    rw [← e] at h3
    rw [hφ.differential_eq_of_hasDerivAt hh' h3]
    exact mul_pos (hh.pos _ hx) (by linarith)
  · show h (φ (-g q) q) = h q
    rw [hφ.eq_self_of_field_eq_zero hX hq]
  · have hfoot : ContinuousAt foot p :=
      ((hφ.contMDiff.contMDiffAt.comp p ((hh.contMDiffAt_crossTime hφ hpD).2.neg.prodMk
        contMDiffAt_id))).continuousAt
    have hη : ∀ᶠ x in 𝓝 p, η (foot x) = 1 :=
      hfoot.eventually (by
        simpa [foot, hT₀, hφ.map_zero] using eventually_nhdsSet_iff_forall.1 hη1 p rfl)
    have hT : ∀ᶠ x in 𝓝 p, |T₀ x| < 1 :=
      (hh.contMDiffAt_crossTime hφ hpD).2.continuousAt.abs.eventually
      (eventually_lt_nhds (show |T₀ p| < 1 by rw [hT₀, abs_zero]; exact one_pos))
    filter_upwards [hη, hT, hDo.mem_nhds hpD, (hk.contMDiffAt_crossTime hφ hpE).1]
      with x hx1 hx2 hxD hxE
    have hT₁x : T₁ (foot x) = T₁ x + -T₀ x := (hk.crossTime_flow hφ hxE _).2
    have hgx : g x = T₀ x - T₁ x := by
      simp only [g, hxD, if_true, w, hx1, hT₁x,
        θ.one_of_mem_closedBall (x := T₀ x) (by simpa using hx2.le)]
      ring
    obtain ⟨hy, hyT⟩ := hh.crossTime_flow hφ hxD (-g x)
    rw [hh.pos_iff hφ hy, hh.eq_zero_iff hφ hy, hk.pos_iff hφ hxE, hk.eq_zero_iff hφ hxE, hyT, hgx]
    simp [T₀, T₁]

/-- Two cuts of the same signs near a point are blended to a cut which is the second one near the
point. -/
theorem IsFlowCut.exists_blend (hh : IsFlowCut X h) (hk : IsFlowCut X k) (hφ : IsFlowOf φ X)
    {p : M} (hp : ∀ᶠ x in 𝓝 p, (0 < h x ↔ 0 < k x) ∧ (h x = 0 ↔ k x = 0) ∧ X x ≠ 0) :
    ∃ h', IsFlowCut X h' ∧ (∀ q, X q = 0 → h' q = h q) ∧ h' =ᶠ[𝓝 p] k := by
  obtain ⟨N, hN, hNo, hpN⟩ := eventually_nhds_iff.1 hp
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 n)
    (n := (⊤ : ℕ∞)) hNo.isClosed_compl (isClosed_singleton (x := p))
    (disjoint_singleton_right.2 fun h' => h' hpN)
  have hout : ∀ x ∉ N, (fun y => χ y * k y + (1 - χ y) * h y) =ᶠ[𝓝 x] h := fun x hx => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hχ0 x hx] with y hy
    simp [hy]
  have hsm : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => χ x * k x + (1 - χ x) * h x :=
    (χ.contMDiff.mul hk.contMDiff).add ((contMDiff_const.sub χ.contMDiff).mul hh.contMDiff)
  refine ⟨_, ⟨hsm, fun x hx => ?_⟩, fun q hq => ?_, ?_⟩
  · by_cases hxN : x ∈ N
    · obtain ⟨hsign, hzero, -⟩ := hN x hxN
      obtain ⟨hc0, hc1⟩ := hχI x
      have hh0 : h x = 0 := by
        rcases lt_trichotomy (h x) 0 with hlt | he | hgt
        · have hkx : k x < 0 := by
            rcases lt_trichotomy (k x) 0 with h1 | h1 | h1
            · exact h1
            · exact absurd (hzero.2 h1) hlt.ne
            · exact absurd (hsign.2 h1) hlt.not_gt
          rcases hc0.eq_or_lt with h1 | h1
          · rw [← h1] at hx; linarith
          · nlinarith [mul_neg_of_pos_of_neg h1 hkx]
        · exact he
        · have hkx := hsign.1 hgt
          rcases hc0.eq_or_lt with h1 | h1
          · rw [← h1] at hx; linarith
          · nlinarith [mul_pos h1 hkx]
      have hk0 := hzero.1 hh0
      have d1 := hφ.hasDerivAt_comp (χ.contMDiff.mdifferentiable (by simp)) x 0
      have d2 := hφ.hasDerivAt_comp (hk.contMDiff.mdifferentiable (by simp)) x 0
      have d3 := hφ.hasDerivAt_comp (hh.contMDiff.mdifferentiable (by simp)) x 0
      rw [hφ.map_zero] at d1 d2 d3
      have d := (d1.fun_mul d2).fun_add ((d1.const_sub 1).fun_mul d3)
      rw [hφ.differential_eq_of_hasDerivAt hsm d, hφ.map_zero, hh0, hk0]
      simp only [mul_zero, zero_add]
      have p1 := hh.pos x hh0
      have p2 := hk.pos x hk0
      rcases hc0.eq_or_lt with h1 | h1
      · simp [← h1, p1]
      · have := mul_pos h1 p2
        nlinarith [mul_nonneg (sub_nonneg.2 hc1) p1.le]
    · have he := hout x hxN
      have h0 : h x = 0 := he.eq_of_nhds.symm.trans hx
      rw [show differential (𝓡 n) 𝓘(ℝ, ℝ) (fun y => χ y * k y + (1 - χ y) * h y) x =
        differential (𝓡 n) 𝓘(ℝ, ℝ) h x from he.mfderiv_eq]
      exact hh.pos x h0
  · exact (hout q fun hqN => (hN q hqN).2.2 hq).eq_of_nhds
  · filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 p rfl] with y hy
    simp [hy]

omit [CompactSpace M] in
/-- A crossed orbit is not at rest. -/
theorem IsFlowCut.field_ne_zero (hh : IsFlowCut X h)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hφ : IsFlowOf φ X) {x : M} (hx : x ∈ IsFlowCut.crossed φ h) : X x ≠ 0 := fun h0 => by
  obtain ⟨t, ht⟩ := hx
  rw [hφ.eq_self_of_field_eq_zero hX h0] at ht
  exact hh.ne_zero_of_field_eq_zero h0 ht

/-- Near a point which is not critical the difference with the value there is a cut. -/
theorem IsPseudoGradient.exists_isFlowCut_eq_sub {f : M → ℝ} (hX : IsPseudoGradient f X)
    (hf : IsMorseFunction (𝓡 n) f) {p : M} (hp : ¬IsCriticalPoint (𝓡 n) f p) :
    ∃ k, IsFlowCut X k ∧ k =ᶠ[𝓝 p] fun x => f x - f p := by
  have hC := hf.finite_setOf_isCriticalPoint
  obtain ⟨Z, hZp, hZc, hZsub⟩ := exists_mem_nhds_isClosed_subset
    (hC.isClosed.isOpen_compl.mem_nhds hp)
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 n)
    (n := (⊤ : ℕ∞)) (isOpen_interior (s := Z)).isClosed_compl (isClosed_singleton (x := p))
    (disjoint_singleton_right.2 fun h' => h' (mem_interior_iff_mem_nhds.2 hZp))
  have hcont {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) :=
    continuous_differential_apply hX.contMDiff_field hu
  have h1 : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ x ∈ Z, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (X x) -
      c * differential (𝓡 n) 𝓘(ℝ, ℝ) χ x (X x) :=
    hZc.isCompact.eventually_forall_of_forall_eventually fun x hx =>
      ((((hcont hf.1).comp continuous_snd).sub (continuous_fst.mul
        ((hcont χ.contMDiff).comp continuous_snd))).tendsto ((0 : ℝ), x)).eventually
        (eventually_gt_nhds (by simpa using hX.pos x (hZsub hx)))
  have h2 : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ q ∈ {q | IsCriticalPoint (𝓡 n) f q}, f q - f p + c ≠ 0 :=
    (eventually_all_finite hC).2 fun q _ => by
      rcases eq_or_ne (f q - f p) 0 with h0 | h0
      · filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
        rw [h0, zero_add]; exact hc.ne'
      · exact ((continuous_const.add continuous_id).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          |>.eventually (eventually_ne_nhds (by simpa using h0))
  obtain ⟨c, hc1, hc2⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and h2).exists
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX.contMDiff_field
  have hout : ∀ x ∉ Z, χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := fun x hx =>
    eventually_nhdsSet_iff_forall.1 hχ0 x fun h' => hx (interior_subset h')
  have hsm : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => f x - f p + c * (1 - χ x) :=
    (hf.1.sub contMDiff_const).add (contMDiff_const.mul (contMDiff_const.sub χ.contMDiff))
  refine ⟨_, ⟨hsm, fun x hx => ?_⟩, ?_⟩
  · have d1 := hφ.hasDerivAt_comp (hf.1.mdifferentiable (by simp)) x 0
    have d2 := hφ.hasDerivAt_comp (χ.contMDiff.mdifferentiable (by simp)) x 0
    rw [hφ.map_zero] at d1 d2
    rw [hφ.differential_eq_of_hasDerivAt hsm
      ((d1.sub_const (f p)).fun_add ((d2.const_sub 1).const_mul c))]
    by_cases hxZ : x ∈ Z
    · linarith [hc1 x hxZ]
    · have hd : differential (𝓡 n) 𝓘(ℝ, ℝ) χ x (X x) = 0 := by
        rw [show differential (𝓡 n) 𝓘(ℝ, ℝ) χ x = differential (𝓡 n) 𝓘(ℝ, ℝ) (fun _ => (0 : ℝ)) x
          from (hout x hxZ).mfderiv_eq]
        simp [differential, mfderiv_const]
        rfl
      rw [hd, neg_zero, mul_zero, add_zero]
      refine hX.pos x fun hcr => hc2 x hcr ?_
      simpa [(hout x hxZ).eq_of_nhds] using hx
  · filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 p rfl] with y hy
    simp [hy]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {f h : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → M → M}

/-- A splitting has another cut of the same field, movable to it, which near a given crossed point
is the function less its value there. -/
theorem IsSplitting.exists_eq_sub_nhds (hs : IsSplitting f X h) (hf : IsMorseFunction (𝓡 3) f)
    (hφ : IsFlowOf φ X) {p : M} (hp : p ∈ IsFlowCut.crossed φ h) :
    ∃ h', IsSplitting f X h' ∧ IsFlowMovable 3 {x | h x < 0} {x | h' x < 0} ∧
      h' =ᶠ[𝓝 p] fun x => f x - f p := by
  have hX := hs.pseudoGradient
  have hpc : ¬IsCriticalPoint (𝓡 3) f p := fun hc =>
    hs.cut.field_ne_zero hX.contMDiff_field hφ hp (hX.eq_zero p hc)
  obtain ⟨k, hk, hkf⟩ := hX.exists_isFlowCut_eq_sub hf hpc
  have h1 := hs.cut.comp_flow hφ (-IsFlowCut.crossTime φ h p)
  have hkp : k p = 0 := hkf.eq_of_nhds.trans (sub_self _)
  obtain ⟨h₂, h2, hq2, hev⟩ := h1.exists_retimed hk hX.contMDiff_field hφ
    (IsFlowCut.apply_crossTime hp) hkp
  have hpk : p ∈ IsFlowCut.crossed φ k := ⟨0, by rwa [hφ.map_zero]⟩
  obtain ⟨h', h3, hq3, he⟩ := h2.exists_blend hk hφ (p := p) <| by
    filter_upwards [hev, (hk.contMDiffAt_crossTime hφ hpk).1] with x a b using
      ⟨a.1, a.2, hk.field_ne_zero hX.contMDiff_field hφ b⟩
  have hq : ∀ q, IsCriticalPoint (𝓡 3) f q → h' q = h q := fun q hc => by
    rw [hq3 q (hX.eq_zero q hc), hq2 q (hX.eq_zero q hc),
      hφ.eq_self_of_field_eq_zero hX.contMDiff_field (hX.eq_zero q hc)]
  exact ⟨h', ⟨hX, h3, fun q hc => by rw [hq q hc, hs.neg_iff q hc]⟩,
    hX.isFlowMovable hf hs.cut h3 fun q hc => by rw [hq q hc], he.trans hkf⟩

/-- For some field with the same cut the crossed points are dense. -/
theorem IsSplitting.exists_dense_crossed (hs : IsSplitting f X h)
    (hf : IsMorseFunction (𝓡 3) f) :
    ∃ Z ψ, IsSplitting f Z h ∧ IsFlowOf ψ Z ∧ Dense (IsFlowCut.crossed ψ h) := by
  set C := {q // IsCriticalPoint (𝓡 3) f q}
  have : Finite C := hf.finite_setOf_isCriticalPoint.to_subtype
  obtain ⟨i, e, he, hdis, hL⟩ := hf.exists_normalCharts
    (isClosed_eq hs.cut.contMDiff.continuous continuous_const) fun q hq =>
      hs.cut.ne_zero_of_field_eq_zero (hs.pseudoGradient.eq_zero q hq)
  choose K hK hKc hKs using fun q : C =>
    exists_mem_nhds_isClosed_subset ((e q).open_source.mem_nhds (he q).2.1.mem_source)
  obtain ⟨Z, hZ, hZL, hlin⟩ := hs.pseudoGradient.exists_isLinearChart hf (fun q => (he q).2.1)
    hdis hKc hKs (fun q => mem_interior_iff_mem_nhds.2 (hK q)) hL
  have hcut : IsFlowCut Z h := ⟨hs.cut.contMDiff, fun x hx => by
    rw [hZL hx]; exact hs.cut.pos x hx⟩
  have hsZ : IsSplitting f Z h := ⟨hZ, hcut, hs.neg_iff⟩
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hZ.contMDiff_field
  refine ⟨Z, ψ, hsZ, hψ, ?_⟩
  choose r hr0 hr using fun q : C => exists_coordBox_subset
    (((e q).restr (interior (K q))).open_target.mem_nhds
      ((hlin q).map_center ▸ ((e q).restr (interior (K q))).map_source (hlin q).mem_source))
  let pt : C × Bool → M := fun j => ((e j.1).restr (interior (K j.1))).symm
    (((bif j.2 then 1 else -1) * r j.1) • EuclideanSpace.single
      (if i j.1 ≤ 1 then 0 else 2) 1)
  let γ : C × Bool ⊕ C → ℝ → M :=
    Sum.elim (fun j t => ψ t (pt j)) fun q _ => q.1
  have hγ : ∀ j, ∀ t ∈ (univ : Set ℝ), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) 1 (γ j) t := by
    rintro (j | q) t -
    · exact ((hψ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).of_le (by simp)).contMDiffAt
    · exact contMDiffAt_const
  rw [← compl_compl (IsFlowCut.crossed ψ h), ← interior_eq_empty_iff_dense_compl]
  refine interior_eq_empty_of_subset_curves (I := 𝓡 3) (s := fun _ => univ) (γ := γ) (by simp) hγ
    fun x hx => ?_
  have hLy := hZ.isLyapunovFlow hf hψ
  obtain ⟨a, ha0, hal'⟩ := hLy.reverse.exists_tendsto x
  obtain ⟨b, hb0, hbl⟩ := hLy.exists_tendsto x
  have ha := hZ.eq_zero_iff.1 ha0
  have hb := hZ.eq_zero_iff.1 hb0
  have hal : Tendsto (fun t => ψ t x) atBot (𝓝 a) := by
    simpa [comp_def] using hal'.comp tendsto_neg_atBot_atTop
  by_cases hxc : IsCriticalPoint (𝓡 3) f x
  · exact mem_iUnion.2 ⟨.inr ⟨x, hxc⟩, 0, trivial, rfl⟩
  have key : ∀ (q : C) (d : ℝ), (d = 1 ∨ d = -1) →
      (∀ l : Fin 3, l ≠ (if i q ≤ 1 then 0 else 2) → morseSign (i q) l = d) →
      Tendsto (fun t => ψ (d * t) x) atTop (𝓝 q.1) → x ∈ ⋃ j, γ j '' univ := by
    intro q d hd hl hlim
    obtain ⟨t, σ, hσ, ht⟩ := (hlin q).exists_flow_eq_axis hψ hZ.contMDiff_field hd (hr0 q) (hr q)
      hl (fun h' : x = q.1 => hxc (h' ▸ q.2)) hlim
    refine mem_iUnion.2 ⟨.inl (q, decide (σ = 1)), -t, trivial, ?_⟩
    show ψ (-t) (pt _) = x
    rw [← hψ.neg_apply t x, ht]
    rcases hσ with rfl | rfl
    · simp [pt]
    · norm_num [pt]
  by_cases hlb : IsLowCritical f b
  · have hi : i ⟨b, hb⟩ ≤ 1 := by
      obtain ⟨hi3, -, A, hA⟩ := he ⟨b, hb⟩
      exact (isLowCritical_iff_le_one hb hi3 hA).1 hlb
    refine key ⟨b, hb⟩ 1 (.inl rfl) (fun l hl => ?_) (by simpa using hbl)
    rw [if_pos hi] at hl
    exact if_neg (by have := Fin.val_ne_of_ne hl; simp at this; omega)
  by_cases hla : IsLowCritical f a
  · refine absurd ((hcut.mem_crossed_iff hψ (hZ.eq_zero a ha) (hZ.eq_zero b hb) hal hbl).2
      ⟨(hs.neg_iff a ha).2 hla, ?_⟩) hx
    exact (hcut.ne_zero_of_field_eq_zero (hZ.eq_zero b hb)).lt_or_gt.resolve_left
      fun hn => hlb ((hs.neg_iff b hb).1 hn)
  · have hi : ¬i ⟨a, ha⟩ ≤ 1 := fun hi => by
      obtain ⟨hi3, -, A, hA⟩ := he ⟨a, ha⟩
      exact hla ((isLowCritical_iff_le_one ha hi3 hA).2 hi)
    refine key ⟨a, ha⟩ (-1) (.inr rfl) (fun l hl => ?_) ?_
    · rw [if_neg hi] at hl
      exact if_pos (by have := Fin.val_ne_of_ne hl; simp at this; omega)
    · exact (hal.comp tendsto_neg_atTop_atBot).congr fun t => by simp

end Canon
