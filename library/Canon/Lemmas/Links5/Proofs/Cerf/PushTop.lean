/-
The upper arc of a circle about a core is pushed down to the core.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.FramedArc
import Canon.Lemmas.Links5.Proofs.Cerf.MeridianPlane
import Canon.Lemmas.Links5.Proofs.Cerf.TurnArc

/-!
# Pushing an arc down to the puncture

An arc of a core which runs over the upper part of the circle of radius `20` in the meridian plane
of another core is pushed down to the graph of `slideGraph`, which passes close above the puncture.

## Main definitions

* `Links5.Cerf.topGraph`: the graph to which the arc is pushed.
* `Links5.Cerf.pushArc`: the arc on the way.

## Main results

* `Links5.Cerf.exists_areIsotopicTubes_of_top`.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

/-- The function which is `slideGraph` for `|x| ≤ 13` and the upper half of the circle of radius
`20` for `|x|` near `14`. -/
def topGraph (x : ℝ) : ℝ :=
  slideGraph x + Real.smoothTransition ((x ^ 2 - 169) / 24) * (√(400 - x ^ 2) - slideGraph x)

theorem topGraph_of_abs_le {x : ℝ} (hx : |x| ≤ 13) : topGraph x = slideGraph x := by
  rw [topGraph, Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x, abs_nonneg x]),
    zero_mul, add_zero]

/-- The arc on the way from the circle of radius `20` to the graph. -/
def pushArc (v x : ℝ) : ℂ := ⟨x, (1 - v) * √(400 - x ^ 2) + v * topGraph x⟩

theorem pushArc_of_gt {v x : ℝ} (hx : 139 / 10 < |x|) : pushArc v x = pushArc 0 x := by
  have h : 1 ≤ (x ^ 2 - 169) / 24 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [sq_abs x]
  simp only [pushArc, topGraph, Real.smoothTransition.one_of_one_le h]
  congr 1
  ring

theorem pushArc_mem {v x : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hx : x ∈ Ioo (-14 : ℝ) 14) :
    9 / 5 < ‖pushArc v x‖ ∧ ‖pushArc v x‖ ≤ 20 ∧
      (‖pushArc v x‖ = 20 → pushArc v x = pushArc 0 x) := by
  have hR : √(400 - x ^ 2) ^ 2 = 400 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
  have hR' : 14 < √(400 - x ^ 2) := Real.lt_sqrt_of_sq_lt (by nlinarith [hx.1, hx.2])
  have hs0 := Real.smoothTransition.nonneg ((9 - x ^ 2) / 5)
  have hs1 := Real.smoothTransition.le_one ((9 - x ^ 2) / 5)
  have h0 := Real.smoothTransition.nonneg ((x ^ 2 - 169) / 24)
  have h1 := Real.smoothTransition.le_one ((x ^ 2 - 169) / 24)
  have hg : slideGraph x ∈ Icc (-3 : ℝ) 3 := ⟨by unfold slideGraph; linarith,
    by unfold slideGraph; linarith⟩
  have hG : topGraph x ∈ Icc (-3 : ℝ) √(400 - x ^ 2) := by
    unfold topGraph
    constructor <;> nlinarith [hg.1, hg.2]
  set r := √(400 - x ^ 2)
  set y := (1 - v) * r + v * topGraph x
  have hy : -3 ≤ y ∧ y ≤ r := by
    constructor <;> nlinarith [hv.1, hv.2, hG.1, hG.2]
  have hn : ‖pushArc v x‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [pushArc]
    ring
  have hn0 := norm_nonneg (pushArc v x)
  refine ⟨?_, ?_, fun h => ?_⟩
  · have h2 : 4 ≤ x ^ 2 + y ^ 2 := by
      rcases le_or_gt |x| 2 with h | h
      · have h3 : topGraph x = 3 := by
          rw [topGraph_of_abs_le (by linarith), slideGraph, Real.smoothTransition.one_of_one_le]
          · norm_num
          · rw [le_div_iff₀ (by norm_num)]
            nlinarith [sq_abs x, abs_nonneg x]
        have : 3 ≤ y := by
          simp only [y, h3]
          nlinarith [hv.1, hv.2]
        nlinarith [sq_nonneg x]
      · nlinarith [sq_abs x, sq_nonneg y]
    nlinarith
  · nlinarith
  · rw [h] at hn
    have h2 : y = r := by nlinarith
    simp only [pushArc]
    congr 1
    show y = (1 - 0) * r + 0 * topGraph x
    rw [h2]
    ring

theorem contDiffOn_pushArc : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => pushArc q.1 q.2)
    (univ ×ˢ Ioo (-14) 14) := by
  have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 := contDiff_snd
  have hr : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => √(400 - q.2 ^ 2)) (univ ×ˢ Ioo (-14) 14) :=
    (contDiff_const.sub (hx.pow 2)).contDiffOn.sqrt fun q hq => by
      have := hq.2
      nlinarith [this.1, this.2]
  have hs : ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun q => Real.smoothTransition (f q) :=
    fun f hf => Real.smoothTransition.contDiff.comp hf
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => slideGraph q.2 := contDiff_const.add
    (contDiff_const.mul (hs _ ((contDiff_const.sub (hx.pow 2)).div_const _)))
  exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn (hx.contDiffOn.prodMk
    (((contDiff_const.sub contDiff_fst).contDiffOn.mul hr).add (contDiff_fst.contDiffOn.mul
      (hg.contDiffOn.add ((hs _ (((hx.pow 2).sub contDiff_const).div_const _)).contDiffOn.mul
        (hr.sub hg.contDiffOn))))))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ} {m : ℕ}

/-- **The upper arc of a circle about a core is pushed down to the core.** -/
theorem exists_areIsotopicTubes_of_top (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {U : Fin m → ℝ × ℂ → M}
    (hU : IsTubeSystem {x | h x = 0} U) (i : Fin m) {W : ℝ × ℂ → M}
    (hW : IsTubeSystem {x | h x = 0} fun _ : Fin 1 => W) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    -- the core `i` runs over the upper arc
    {a b : ℝ} (hab : a < b) (hba : b < a + 2 * π) {x : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x (Ioo a b))
    (hx' : ∀ t ∈ Ioo a b, 0 < deriv x t) (hxi : x '' Ioo a b = Ioo (-14) 14)
    (hi : ∀ t ∈ Ioo a b,
      U i (t, 0) = meridianMap W (ε * (π / 2)) ε 1 1 (⟨x t, √(400 - x t ^ 2)⟩, 0) ∧
      IsFramed (U i) t (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) (meridianMap W (ε * (π / 2)) ε 1 1)
        (⟨x t, √(400 - x t ^ 2)⟩, 0) (Complex.I, (0 : ℝ))))
    -- nothing else is in the plane
    (hrest : ∀ t, ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < 20 →
      U i (t, 0) ≠ meridianMap W (ε * (π / 2)) ε 1 1 (z, 0))
    (hoff : ∀ k, k ≠ i → ∀ t, ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ≤ 20 →
      U k (t, 0) ≠ meridianMap W (ε * (π / 2)) ε 1 1 (z, 0)) :
    ∃ U' : Fin m → ℝ × ℂ → M, AreIsotopicTubes {x | h x = 0} U U' ∧
      (∀ k, k ≠ i → ∀ t, U' k =ᶠ[𝓝 (t, 0)] U k) ∧
      (∀ t ∈ Icc b (a + 2 * π), U' i =ᶠ[𝓝 (t, 0)] U i) ∧
      ∀ t ∈ Ioo a b,
        U' i (t, 0) = meridianMap W (ε * (π / 2)) ε 1 1 (⟨x t, topGraph (x t)⟩, 0) ∧
        IsFramed (U' i) t (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) (meridianMap W (ε * (π / 2)) ε 1 1)
          (⟨x t, topGraph (x t)⟩, 0) (Complex.I, (0 : ℝ))) := by
  set Ξ := meridianMap W (ε * (π / 2)) ε 1 1
  have hxI : ∀ t ∈ Ioo a b, x t ∈ Ioo (-14 : ℝ) 14 := fun t ht => hxi ▸ mem_image_of_mem x ht
  have hxm : StrictMonoOn x (Ioo a b) := strictMonoOn_of_deriv_pos (convex_Ioo a b) hx.continuousOn
    (by simpa using hx')
  have h0 : ∀ t, pushArc 0 (x t) = ⟨x t, √(400 - x t ^ 2)⟩ := fun t => by simp [pushArc]
  have h1 : ∀ t, pushArc 1 (x t) = ⟨x t, topGraph (x t)⟩ := fun t => by simp [pushArc]
  -- the ends stand
  obtain ⟨δ, hδ, hend⟩ : ∃ δ > 0, ∀ t ∈ Ioo a b, t < a + δ ∨ b - δ < t → 139 / 10 < |x t| := by
    obtain ⟨l, hl, el⟩ : -(139 / 10 : ℝ) ∈ x '' Ioo a b := hxi ▸ ⟨by norm_num, by norm_num⟩
    obtain ⟨r, hr, er⟩ : (139 / 10 : ℝ) ∈ x '' Ioo a b := hxi ▸ ⟨by norm_num, by norm_num⟩
    refine ⟨min (l - a) (b - r), lt_min (sub_pos.2 hl.1) (sub_pos.2 hr.2), fun t ht h => ?_⟩
    rcases h with h | h
    · have h2 := hxm ht hl (by linarith [min_le_left (l - a) (b - r)])
      exact lt_abs.2 (.inr (by linarith))
    · have h2 := hxm hr ht (by linarith [min_le_right (l - a) (b - r)])
      exact lt_abs.2 (.inl (by linarith))
  have hc : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (pushArc q.1 (x q.2), (0 : ℝ))) (univ ×ˢ Ioo a b) :=
    (contDiffOn_pushArc.comp (contDiffOn_fst.prodMk (hx.comp contDiffOn_snd fun q hq => hq.2))
      fun q hq => ⟨mem_univ _, hxI _ hq.2⟩).prodMk contDiffOn_const
  have key := exists_areIsotopicTubes_of_arc (β := Ξ) hh hreg hU i isOpen_arcRegion
    (contMDiffOn_meridianMap hW hε) (injOn_meridianMap hW hε)
    (fun q => injective_mfderiv_meridianMap hW hε) (fun q _ => hW.mem 0 _) hab hba.le
    (c := fun v t => (pushArc v (x t), 0)) (f := fun _ _ => (Complex.I, 0)) hc contDiffOn_const
    (fun v hv t ht => ⟨(pushArc_mem hv (hxI t ht)).1, by simp⟩) (fun v _ t ht t' ht' e => ?_)
    (fun v hv t ht => ?_) hδ
    (fun v _ t ht h => ⟨congrArg (·, (0 : ℝ)) (pushArc_of_gt (hend t ht h)), rfl⟩)
    (fun t ht => by rw [h0]; exact hi t ht) (fun v hv t ht s hs e => ?_)
    fun v hv t ht k hk s e => ?_
  · obtain ⟨U', h2, h3, h4, h5⟩ := key
    exact ⟨U', h2, h3, h4, fun t ht => h1 t ▸ h5 t ht⟩
  · exact hxm.injOn ht ht' (congrArg (fun q : ℂ × ℝ => q.1.re) e)
  · have hd : HasDerivAt (fun t => (pushArc v (x t), (0 : ℝ)))
        (deriv (fun t => (pushArc v (x t), (0 : ℝ))) t) t :=
      ((hc.comp (f := fun t => (v, t)) (by fun_prop) fun t ht => ⟨mem_univ _, ht⟩).contDiffAt
        (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp) |>.hasDerivAt
    have hr : HasDerivAt x _ t := (Complex.reCLM.comp
      (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt.comp_hasDerivAt t hd
    refine LinearIndependent.pair_iff.2 fun r s e => ?_
    have h2 : r * deriv x t = 0 := by
      rw [hr.deriv]
      simpa using congrArg (fun q : ℂ × ℝ => q.1.re) e
    have h3 : r = 0 := (mul_eq_zero.1 h2).resolve_right (hx' t ht).ne'
    rw [h3, zero_smul, zero_add] at e
    exact ⟨h3, (smul_eq_zero.1 e).resolve_right (by simp)⟩
  · obtain ⟨h2, h3, h4⟩ := pushArc_mem hv (hxI t ht)
    rcases h3.lt_or_eq with h | h
    · exact hrest s _ (by linarith) h e.symm
    · obtain ⟨k, hk⟩ := (hU.injective i i t s 0 0 (by
        rw [(hi t ht).1, ← h0, ← h4 h]
        exact e)).2.2
      have h5 := eq_of_sub_eq_period hk (abs_lt.2 ⟨by linarith [hs.2, ht.1], by
        linarith [hs.1, ht.2, Real.two_pi_pos]⟩)
      linarith [hs.1, ht.2]
  · obtain ⟨h2, h3, -⟩ := pushArc_mem hv (hxI t ht)
    exact hoff k hk s _ (by linarith) h3 e.symm

end Links5.Cerf
