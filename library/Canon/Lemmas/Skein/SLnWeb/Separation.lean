/-
The half-edges at a vertex of a web drawn apart, so that they leave in different directions.
-/
import Canon.Lemmas.Skein.SLnWeb.PlanarGerm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Half-edges drawn apart

Framed curves in `ℂ × ℝ` which start at the origin with the vertical framing and do not meet again,
but may start in the same direction and even touch each other to infinite order, are moved near the
origin, without meeting, until they start in different directions seen from above.

Near the origin they are `s ↦ s • Q s`, where `s` is the distance from the vertical axis.  In the
family `s • Q (s + u)` they do not meet, as the points `Q s` are different for every `s > 0`, and
for `u > 0` they start in different directions of space.

## Main results

* `Skein.exists_spread`: the curves `Q` drawn out and turned.
* `Skein.exists_separation`: the framed curves drawn apart.
-/

open Filter Set
open scoped ContDiff Real Topology

namespace Skein

/-- **Curves drawn out and turned.**  Let the curves `Q x` lie on the cylinder of radius `1` about
the vertical axis and have different points at every small time `s > 0`.  They are joined, by a
family of curves with the same properties that does not change them from the time `2 * ρ` on, to
curves which start at points that are different seen from above: first `Q x s` becomes
`Q x (s + ρ)` near the time `0`, and then the curves are turned a little about the axis. -/
theorem exists_spread {X : Type*} [Finite X] {Q : X → ℝ → ℂ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hQ : ∀ x, ContDiff ℝ ∞ (Q x)) (h1 : ∀ x, ∀ s ∈ Icc 0 (3 * ρ), ‖(Q x s).1‖ = 1)
    (hne : ∀ x y, x ≠ y → ∀ s ∈ Ioc 0 (3 * ρ), Q x s ≠ Q y s) :
    ∃ W : X → ℝ → ℝ → ℂ × ℝ, (∀ x, ContDiff ℝ ∞ fun p : ℝ × ℝ => W x p.1 p.2) ∧
      (∀ x s, W x 0 s = Q x s) ∧ (∀ x u s, 2 * ρ ≤ s → W x u s = Q x s) ∧
      (∀ x u, ∀ s ∈ Icc 0 (2 * ρ), ‖(W x u s).1‖ = 1 ∧ ∃ s' ∈ Icc 0 (3 * ρ),
        ‖W x u s‖ = ‖Q x s'‖) ∧
      (∀ x y, x ≠ y → ∀ u, ∀ s ∈ Ioc 0 (2 * ρ), W x u s ≠ W y u s) ∧
      ∀ x y, x ≠ y → (W x 1 0).1 ≠ (W y 1 0).1 := by
  obtain ⟨k, hk⟩ := exists_injective_nat X
  -- the turn by the angle `a * k x`
  let T : X → ℝ → ℝ → ℂ × ℝ := fun x a s => (Complex.exp ((a * k x : ℝ) * Complex.I) * (Q x s).1,
    (Q x s).2)
  have hT : ∀ x, ContDiff ℝ ∞ fun p : ℝ × ℝ => T x p.1 p.2 := fun x => by
    have h2 := (hQ x).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ))
    exact ((((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const)).mul
      contDiff_const).cexp).mul h2.fst).prodMk h2.snd
  have hT0 : ∀ x s, T x 0 s = Q x s := fun x s => by simp [T]
  have hTn : ∀ x a s, ‖(T x a s).1‖ = ‖(Q x s).1‖ ∧ ‖T x a s‖ = ‖Q x s‖ := fun x a s => by
    have h2 : ‖(T x a s).1‖ = ‖(Q x s).1‖ := by
      show ‖_ * _‖ = _
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact ⟨h2, by rw [Prod.norm_def, Prod.norm_def, h2]⟩
  -- small turns keep the curves apart
  obtain ⟨ε, hε, hε0⟩ : ∃ ε, (∀ x y, x ≠ y → (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc ρ (3 * ρ),
      T x (p.1 * ε) p.2 ≠ T y (p.1 * ε) p.2) ∧ (T x ε ρ).1 ≠ (T y ε ρ).1) ∧ 0 < ε := by
    have hρ3 : ρ ∈ Icc 0 (3 * ρ) := ⟨hρ.le, by linarith⟩
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x y, x ≠ y → (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc ρ (3 * ρ),
        T x (p.1 * ε) p.2 ≠ T y (p.1 * ε) p.2) ∧ (T x ε ρ).1 ≠ (T y ε ρ).1 := by
      refine eventually_all.2 fun x => eventually_all.2 fun y =>
        eventually_imp_distrib_left.2 fun hxy => Eventually.and ?_ ?_
      · refine Eventually.filter_mono nhdsWithin_le_nhds
          ((isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p hp => ?_)
        have hc : ∀ z, Continuous fun q : ℝ × ℝ × ℝ => T z (q.2.1 * q.1) q.2.2 := fun z =>
          (hT z).continuous.comp (f := fun q : ℝ × ℝ × ℝ => (q.2.1 * q.1, q.2.2)) (by fun_prop)
        refine ((hc x).continuousAt.ne_iff_eventually_ne (hc y).continuousAt).1 ?_
        simpa [hT0] using hne x y hxy p.2 ⟨hρ.trans_le hp.2.1, hp.2.2⟩
      · by_cases h : (Q x ρ).1 = (Q y ρ).1
        · have hπ : ∀ z, ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * k z ∈ Ioo (-π) π := fun z =>
            Eventually.filter_mono nhdsWithin_le_nhds
              (((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul _)).eventually_mem
                (Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos))
          filter_upwards [hπ x, hπ y, self_mem_nhdsWithin] with ε hx hy hε heq
          have hζ : (Q y ρ).1 ≠ 0 := norm_ne_zero_iff.1 (by rw [h1 y ρ hρ3]; exact one_ne_zero)
          change Complex.exp _ * (Q x ρ).1 = Complex.exp _ * (Q y ρ).1 at heq
          rw [h] at heq
          have h2 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (by simpa using hx.1)
            (by simpa using hx.2.le) (by simpa using hy.1) (by simpa using hy.2.le)
            (mul_right_cancel₀ hζ heq)
          have h3 := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h2)
          exact hxy (hk (Nat.cast_injective (mul_left_cancel₀ (ne_of_gt hε) h3)))
        · have hc : ∀ z, Continuous fun a : ℝ => (T z a ρ).1 := fun z =>
            ((hT z).continuous.comp (f := fun a : ℝ => (a, ρ)) (by fun_prop)).fst
          refine Eventually.filter_mono nhdsWithin_le_nhds
            (((hc x).continuousAt.ne_iff_eventually_ne (hc y).continuousAt).1 ?_)
          rwa [hT0, hT0]
    exact (hev.and self_mem_nhdsWithin).exists
  -- the cut-off, and the curves drawn out and turned one after the other
  let χ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (s / ρ - 1)
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hχ01 : ∀ s, χ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hχ1 : ∀ s ≤ ρ, χ s = 1 := fun s hs => by
    show 1 - _ = _
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((div_le_one hρ).2 hs)), sub_zero]
  have hχ0 : ∀ s, 2 * ρ ≤ s → χ s = 0 := fun s hs => by
    show 1 - _ = _
    rw [Real.smoothTransition.one_of_one_le (by linarith [(le_div_iff₀ hρ).2 hs]), sub_self]
  let A : ℝ → ℝ := fun u => Real.smoothTransition (2 * u)
  let B : ℝ → ℝ := fun u => Real.smoothTransition (2 * u - 1)
  let τ : ℝ → ℝ → ℝ := fun u s => s + A u * (ρ * χ s)
  have hτ : ∀ u, ∀ s ∈ Icc 0 (2 * ρ), τ u s ∈ Icc s (3 * ρ) := fun u s hs => by
    have h2 : 0 ≤ A u * (ρ * χ s) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (mul_nonneg hρ.le (hχ01 s).1)
    have h3 : A u * (ρ * χ s) ≤ ρ := (mul_le_of_le_one_left (mul_nonneg hρ.le (hχ01 s).1)
      (Real.smoothTransition.le_one _)).trans (mul_le_of_le_one_right hρ.le (hχ01 s).2)
    exact ⟨le_add_of_nonneg_right h2, by linarith [hs.2]⟩
  refine ⟨fun x u s => T x (B u * χ s * ε) (τ u s), fun x => ?_, fun x s => ?_, fun x u s hs => ?_,
    fun x u s hs => ⟨?_, τ u s, ⟨hs.1.trans (hτ u s hs).1, (hτ u s hs).2⟩, (hTn x _ _).2⟩,
    fun x y hxy u s hs => ?_, fun x y hxy => ?_⟩
  · have hA : ContDiff ℝ ∞ A := Real.smoothTransition.contDiff.comp (by fun_prop)
    have hB : ContDiff ℝ ∞ B := Real.smoothTransition.contDiff.comp (by fun_prop)
    exact (hT x).comp (f := fun p : ℝ × ℝ => (B p.1 * χ p.2 * ε, τ p.1 p.2)) (by fun_prop)
  · have hA0 : A 0 = 0 := Real.smoothTransition.zero_of_nonpos (by simp)
    have hB0 : B 0 = 0 := Real.smoothTransition.zero_of_nonpos (by simp)
    simp [τ, hA0, hB0, hT0]
  · simp [τ, hχ0 s hs, hT0]
  · rw [(hTn x _ _).1, h1 x _ ⟨hs.1.trans (hτ u s hs).1, (hτ u s hs).2⟩]
  · have hs' := hτ u s ⟨hs.1.le, hs.2⟩
    rcases le_or_gt (2 * u - 1) 0 with hu | hu
    · have hB0 : B u = 0 := Real.smoothTransition.zero_of_nonpos hu
      simpa [hB0, hT0] using hne x y hxy _ ⟨hs.1.trans_le hs'.1, hs'.2⟩
    · have hA1 : A u = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      refine (hε x y hxy).1 (B u * χ s, τ u s) ⟨⟨mul_nonneg (Real.smoothTransition.nonneg _)
        (hχ01 s).1, mul_le_one₀ (Real.smoothTransition.le_one _) (hχ01 s).1 (hχ01 s).2⟩, ?_, hs'.2⟩
      rcases le_or_gt s ρ with h2 | h2
      · show ρ ≤ s + A u * (ρ * χ s)
        rw [hA1, hχ1 s h2]
        linarith [hs.1]
      · exact h2.le.trans hs'.1
  · have hA1 : A 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hB1 : B 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simpa [τ, hA1, hB1, hχ1 0 hρ.le] using (hε x y hxy).2

/-- A tangent vector of `ℂ × ℝ` and the vertical one are linearly independent when the first is
not vertical. -/
theorem linearIndependent_vertical {v : ℂ × ℝ} :
    LinearIndependent ℝ ![v, (0, 1)] ↔ v.1 ≠ 0 := by
  rw [LinearIndependent.pair_iff]
  refine ⟨fun h h1 => ?_, fun h a b hab => ?_⟩
  · exact one_ne_zero (h 1 (-v.2) (Prod.ext (by simp [h1]) (by simp))).1
  · have h1 : a • v.1 = 0 := by simpa using congrArg Prod.fst hab
    have h2 : a = 0 := (smul_eq_zero.1 h1).resolve_right h
    exact ⟨h2, by simpa [h2] using congrArg Prod.snd hab⟩

/-- The norm of a curve changes at most as fast as the curve moves. -/
theorem abs_deriv_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {z : ℝ → V}
    {R : ℝ → ℝ} {s : Set ℝ} {t : ℝ} {z' : V} {R' : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hz : HasDerivWithinAt z z' s t) (hR : HasDerivWithinAt R R' s t) (ht : t ∈ s)
    (h : ∀ t ∈ s, ‖z t‖ = R t) : |R'| ≤ ‖z'‖ := by
  have := accPt_principal_iff_nhdsWithin.1 (uniqueDiffWithinAt_iff_accPt.1 hs)
  refine le_of_tendsto_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.1 hR).abs
    (hasDerivWithinAt_iff_tendsto_slope.1 hz).norm ?_
  filter_upwards [self_mem_nhdsWithin] with t' ht'
  rw [slope_def_module, slope_def_module, norm_smul, ← Real.norm_eq_abs, norm_smul, ← h t ht,
    ← h t' ht'.1]
  gcongr
  exact abs_norm_sub_norm_le _ _

/-- Linearly independent vectors, one of them vertical, stay so when they are moved a little and the
second is turned back to the vertical one. -/
theorem eventually_linearIndependent_vertical {ι : Type*} {l : Filter ι} {v F : ι → ℂ × ℝ}
    {v₀ : ℂ × ℝ} (hv : Tendsto v l (𝓝 v₀)) (hF : Tendsto F l (𝓝 (0, 1))) (h : v₀.1 ≠ 0) :
    ∀ᶠ t in l, ∀ a ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![v t, (1 - a) • F t + a • ((0, 1) : ℂ × ℝ)] := by
  have hc : Continuous fun p : (ℂ × ℝ) × ℂ × ℝ => ![p.1, p.2] := by fun_prop
  have hopen : IsOpen {f : Fin 2 → ℂ × ℝ | LinearIndependent ℝ f} :=
    isOpen_setOfPred_linearIndependent
  have h1 : ∀ᶠ f in 𝓝 ![v₀, (0, 1)], LinearIndependent ℝ f :=
    hopen.eventually_mem (linearIndependent_vertical.2 h)
  obtain ⟨η, hη, hsub⟩ :=
    Metric.eventually_nhds_iff_ball.1 ((hc.tendsto (v₀, (0, 1))).eventually h1)
  filter_upwards [hv.eventually_mem (Metric.ball_mem_nhds _ hη),
    hF.eventually_mem (Metric.ball_mem_nhds _ hη)] with t h2 h3 a ha
  refine hsub (v t, (1 - a) • F t + a • ((0, 1) : ℂ × ℝ)) ?_
  rw [← ball_prod_same]
  exact ⟨h2, convex_ball _ _ h3 (Metric.mem_ball_self hη) (sub_nonneg.2 ha.2) ha.1 (by ring)⟩

/-- **Framed curves drawn apart.**  Let framed curves in `ℂ × ℝ` start at the origin with the
vertical framing, and let them be embedded and disjoint otherwise; they may start in the same
direction, and touch each other there.  In any neighbourhood of the origin they can be moved, as
framed curves with the same properties, until they start in different directions seen from above. -/
theorem exists_separation {X : Type*} [Finite X] {γ F : X → ℝ → ℂ × ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hγ : ∀ x, ContDiffOn ℝ ∞ (γ x) (Icc 0 δ)) (hF : ∀ x, ContinuousOn (F x) (Icc 0 δ))
    (h0 : ∀ x, γ x 0 = 0) (hF0 : ∀ x, F x 0 = (0, 1))
    (hlin : ∀ x, ∀ t ∈ Icc 0 δ, LinearIndependent ℝ ![derivWithin (γ x) (Icc 0 δ) t, F x t])
    (hinj : ∀ x y, ∀ t ∈ Icc 0 δ, ∀ t' ∈ Icc 0 δ, γ x t = γ y t' →
      (x = y ∧ t = t') ∨ (t = 0 ∧ t' = 0)) {r : ℝ} (hr : 0 < r) :
    ∃ (Γ Φ : X → ℝ → ℝ → ℂ × ℝ) (ε : ℝ), 0 < ε ∧ ε < δ ∧
      (∀ x, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Γ x q.1 q.2) (univ ×ˢ Icc 0 δ)) ∧
      (∀ x, ContinuousOn (fun q : ℝ × ℝ => Φ x q.1 q.2) (univ ×ˢ Icc 0 δ)) ∧
      (∀ x, ∀ t ∈ Icc 0 δ, Γ x 0 t = γ x t ∧ Φ x 0 t = F x t) ∧
      (∀ x u, ∀ t ∈ Icc ε δ, Γ x u t = γ x t ∧ Φ x u t = F x t) ∧
      (∀ x u, Γ x u 0 = 0 ∧ Φ x u 0 = (0, 1)) ∧
      (∀ x u, ∀ t ∈ Icc 0 ε, Γ x u t ∈ Metric.ball 0 r) ∧
      (∀ x u, ∀ t ∈ Icc 0 δ, LinearIndependent ℝ ![derivWithin (Γ x u) (Icc 0 δ) t, Φ x u t]) ∧
      (∀ u x y, ∀ t ∈ Icc 0 δ, ∀ t' ∈ Icc 0 δ, Γ x u t = Γ y u t' →
        (x = y ∧ t = t') ∨ (t = 0 ∧ t' = 0)) ∧
      ∀ x y, x ≠ y → ∀ a : ℝ, 0 < a →
        (derivWithin (Γ y 1) (Icc 0 δ) 0).1 ≠ a • (derivWithin (Γ x 1) (Icc 0 δ) 0).1 := by
  have h00 : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ.le⟩
  have hv : ∀ x, (derivWithin (γ x) (Icc 0 δ) 0).1 ≠ 0 := fun x =>
    linearIndependent_vertical.1 (hF0 x ▸ hlin x 0 h00)
  choose R Q b hb hbδ hR hQ hR0 hRpos hRd hRQ hQ1 using fun x =>
    exists_planarGerm hδ (hγ x) (h0 x) (hv x)
  have hmono : ∀ x, StrictMonoOn (R x) (Icc 0 (b x)) := fun x =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hR x).continuous.continuousOn fun t ht =>
      hRd x t (interior_subset ht)
  -- near the origin the framings may be turned to the vertical one
  obtain ⟨ε, hε, hεδ, hnear⟩ : ∃ ε, 0 < ε ∧ ε < δ ∧ ∀ x, ∀ t ∈ Icc 0 ε, t ≤ b x ∧
      γ x t ∈ Metric.ball 0 r ∧ ∀ a ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
        ![derivWithin (γ x) (Icc 0 δ) t, (1 - a) • F x t + a • ((0, 1) : ℂ × ℝ)] := by
    have hev : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ x, t ≤ b x ∧ γ x t ∈ Metric.ball 0 r ∧
        ∀ a ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
          ![derivWithin (γ x) (Icc 0 δ) t, (1 - a) • F x t + a • ((0, 1) : ℂ × ℝ)] := by
      refine eventually_all.2 fun x => ?_
      have hd := ((hγ x).continuousOn_derivWithin (uniqueDiffOn_Icc hδ) (by simp)) 0 h00
      have hF' := hF x 0 h00
      have hγ' := (hγ x).continuousOn 0 h00
      rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE hδ] at hd hF' hγ'
      rw [h0] at hγ'
      rw [hF0] at hF'
      have hb' : ∀ᶠ t in 𝓝[≥] (0 : ℝ), t ≤ b x := nhdsWithin_le_nhds (Iic_mem_nhds (hb x))
      exact hb'.and ((hγ'.eventually_mem (Metric.ball_mem_nhds _ hr)).and
          (eventually_linearIndependent_vertical hd hF' (hv x)))
    obtain ⟨ε, hε, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hev
    exact ⟨min ε (δ / 2), lt_min hε (half_pos hδ), (min_le_right _ _).trans_lt (half_lt_self hδ),
      fun x t ht => hsub ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ x⟩
  obtain ⟨c, hc, hcε⟩ : ∃ c, 0 < c ∧ 2 * c = ε := ⟨ε / 2, half_pos hε, by ring⟩
  have hcb : ∀ x, Icc 0 c ⊆ Icc 0 (b x) := fun x =>
    Icc_subset_Icc_right ((hnear x c ⟨hc.le, by linarith⟩).1)
  -- the scale of the motion
  obtain ⟨ρ, hρR, hρ⟩ : ∃ ρ, (∀ x, (∀ t ∈ Icc c δ, 3 * ρ < R x t) ∧ ∀ s ∈ Icc 0 (3 * ρ),
      2 * ρ * ‖Q x s‖ < r ∧ ∀ y, ∀ t ∈ Icc c δ, 2 * ρ * ‖Q x s‖ < ‖γ y t‖) ∧ 0 < ρ := by
    have hm : ∀ y, ∃ m, 0 < m ∧ ∀ t ∈ Icc c δ, m ≤ ‖γ y t‖ := fun y =>
      isCompact_Icc.exists_forall_le' ((hγ y).continuousOn.mono (Icc_subset_Icc_left hc.le)).norm
        fun t ht => norm_pos_iff.2 fun h' => by
          have h1 := hinj y y t ⟨hc.le.trans ht.1, ht.2⟩ 0 h00 (h'.trans (h0 y).symm)
          exact (hc.trans_le ht.1).ne' (h1.elim And.right And.left)
    choose m hm hmγ using hm
    have hev : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ x, (∀ t ∈ Icc c δ, 3 * ρ < R x t) ∧
        ∀ y, ∀ w ∈ Icc (0 : ℝ) 3, 2 * ρ * ‖Q x (ρ * w)‖ < min r (m y) := by
      refine eventually_all.2 fun x => Eventually.and
        (isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_)
        (eventually_all.2 fun y =>
          isCompact_Icc.eventually_forall_of_forall_eventually fun w hw => ?_)
      · have h1 : Continuous fun z : ℝ × ℝ => 3 * z.1 := by fun_prop
        exact h1.continuousAt.eventually_lt ((hR x).continuous.comp continuous_snd).continuousAt
          (by simpa using hRpos x t (hc.trans_le ht.1))
      · have h1 : Continuous fun z : ℝ × ℝ => 2 * z.1 * ‖Q x (z.1 * z.2)‖ := by
          have := (hQ x).continuous
          fun_prop
        exact h1.continuousAt.eventually_lt continuousAt_const (by simpa using ⟨hr, hm y⟩)
    obtain ⟨ρ, h1, hρ⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    have hρ' : 0 < ρ := hρ
    have h2 : ∀ x y, ∀ s ∈ Icc 0 (3 * ρ), 2 * ρ * ‖Q x s‖ < min r (m y) := fun x y s hs => by
      have h3 := (h1 x).2 y (s / ρ) ⟨div_nonneg hs.1 hρ'.le, (div_le_iff₀ hρ').2 hs.2⟩
      rwa [mul_div_cancel₀ _ hρ'.ne'] at h3
    exact ⟨ρ, fun x => ⟨(h1 x).1, fun s hs => ⟨(h2 x x s hs).trans_le (min_le_left _ _),
      fun y t ht => (h2 x y s hs).trans_le ((min_le_right _ _).trans (hmγ y t ht))⟩⟩, hρ⟩
  -- the curves near the origin, by their distance from the vertical axis
  have hRc : ∀ x, 3 * ρ < R x c := fun x => (hρR x).1 c ⟨le_rfl, by linarith⟩
  have hRcb : ∀ x, R x c ≤ R x (b x) := fun x =>
    (hmono x).monotoneOn (hcb x ⟨hc.le, le_rfl⟩) ⟨(hb x).le, le_rfl⟩ (hcb x ⟨hc.le, le_rfl⟩).2
  have hRmem : ∀ x, ∀ t ∈ Icc 0 c, R x t ∈ Icc 0 (R x (b x)) := fun x t ht =>
    ⟨(hR0 x).symm.le.trans ((hmono x).monotoneOn ⟨le_rfl, (hb x).le⟩ (hcb x ht) ht.1),
      (hmono x).monotoneOn (hcb x ht) ⟨(hb x).le, le_rfl⟩ (hcb x ht).2⟩
  have hQne : ∀ x y, x ≠ y → ∀ s ∈ Ioc 0 (3 * ρ), Q x s ≠ Q y s := fun x y hxy s hs heq => by
    have hex : ∀ z, ∃ t ∈ Icc 0 c, R z t = s := fun z =>
      intermediate_value_Icc hc.le (hR z).continuous.continuousOn
        ⟨(hR0 z).trans_le hs.1.le, hs.2.trans (hRc z).le⟩
    obtain ⟨t, ht, h1⟩ := hex x
    obtain ⟨t', ht', h2⟩ := hex y
    have hsub : Icc 0 c ⊆ Icc 0 δ := Icc_subset_Icc_right (by linarith)
    rcases hinj x y t (hsub ht) t' (hsub ht') (by
      rw [hRQ x t (hcb x ht), hRQ y t' (hcb y ht'), h1, h2, heq]) with h3 | h3
    · exact hxy h3.1
    · rw [h3.1, hR0] at h1
      exact hs.1.ne h1
  obtain ⟨W, hW, hW0, hWfar, hWn, hWne, hW1⟩ := exists_spread hρ hQ
    (fun x s hs => hQ1 x s ⟨hs.1, hs.2.trans ((hRc x).le.trans (hRcb x))⟩) hQne
  -- the motion: first the framings are turned, then the curves are drawn apart
  let A : ℝ → ℝ := fun u => Real.smoothTransition (2 * u)
  let B : ℝ → ℝ := fun u => Real.smoothTransition (2 * u - 1)
  let ψ : ℝ → ℝ := fun t => 1 - Real.smoothTransition (t / c - 1)
  have hψ1 : ∀ t ≤ c, ψ t = 1 := fun t ht => by
    show 1 - _ = _
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((div_le_one hc).2 ht)), sub_zero]
  have hψ0 : ∀ t, ε ≤ t → ψ t = 0 := fun t ht => by
    show 1 - _ = _
    rw [Real.smoothTransition.one_of_one_le (by linarith [(le_div_iff₀ hc).2 (hcε.trans_le ht)]),
      sub_self]
  let Γ : X → ℝ → ℝ → ℂ × ℝ := fun x u t => γ x t + R x t • (W x (B u) (R x t) - Q x (R x t))
  let Φ : X → ℝ → ℝ → ℂ × ℝ := fun x u t =>
    (1 - A u * ψ t) • F x t + (A u * ψ t) • ((0, 1) : ℂ × ℝ)
  have hΓnear : ∀ x u, ∀ t ∈ Icc 0 c, Γ x u t = R x t • W x (B u) (R x t) := fun x u t ht => by
    show γ x t + _ = _
    rw [hRQ x t (hcb x ht), smul_sub, add_sub_cancel]
  have hΓfar : ∀ x u t, 2 * ρ ≤ R x t → Γ x u t = γ x t := fun x u t ht => by
    simp [Γ, hWfar x _ _ ht]
  have hWnorm : ∀ x u, ∀ t ∈ Icc 0 c, ‖(W x u (R x t)).1‖ = 1 := fun x u t ht => by
    rcases le_or_gt (R x t) (2 * ρ) with h1 | h1
    · exact (hWn x u _ ⟨(hRmem x t ht).1, h1⟩).1
    · rw [hWfar x u _ h1.le, hQ1 x _ (hRmem x t ht)]
  have hΓn : ∀ x u, ∀ t ∈ Icc 0 c, ‖(Γ x u t).1‖ = R x t := fun x u t ht => by
    rw [hΓnear x u t ht, Prod.smul_fst, norm_smul, hWnorm x _ t ht, mul_one,
      Real.norm_of_nonneg (hRmem x t ht).1]
  have hΓsmall : ∀ x u, ∀ t ∈ Icc 0 c, R x t ≤ 2 * ρ → ∃ s ∈ Icc 0 (3 * ρ),
      ‖Γ x u t‖ ≤ 2 * ρ * ‖Q x s‖ := fun x u t ht h1 => by
    obtain ⟨s, hs, h2⟩ := (hWn x (B u) _ ⟨(hRmem x t ht).1, h1⟩).2
    refine ⟨s, hs, ?_⟩
    rw [hΓnear x u t ht, norm_smul, h2, Real.norm_of_nonneg (hRmem x t ht).1]
    gcongr
  have hΦfar : ∀ x u t, ε ≤ t → Φ x u t = F x t := fun x u t ht => by
    show (1 - A u * ψ t) • F x t + (A u * ψ t) • ((0, 1) : ℂ × ℝ) = F x t
    rw [hψ0 t ht, mul_zero, sub_zero, one_smul, zero_smul, add_zero]
  have hΦ : ∀ x u, ∀ t ∈ Icc 0 δ,
      LinearIndependent ℝ ![derivWithin (γ x) (Icc 0 δ) t, Φ x u t] := fun x u t ht => by
    rcases le_or_gt t ε with h1 | h1
    · exact (hnear x t ⟨ht.1, h1⟩).2.2 (A u * ψ t)
        ⟨mul_nonneg (Real.smoothTransition.nonneg _)
            (sub_nonneg.2 (Real.smoothTransition.le_one _)),
          mul_le_one₀ (Real.smoothTransition.le_one _)
            (sub_nonneg.2 (Real.smoothTransition.le_one _))
            (sub_le_self _ (Real.smoothTransition.nonneg _))⟩
    · rw [hΦfar x u t h1.le]
      exact hlin x t ht
  -- where the curves move
  have hcase : ∀ x, ∀ t ∈ Icc 0 δ, 2 * ρ < R x t ∨ R x t ≤ 2 * ρ ∧ t ∈ Ico 0 c := fun x t ht => by
    rcases lt_or_ge (2 * ρ) (R x t) with h1 | h1
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ht.1, lt_of_not_ge fun h2 => ?_⟩
      linarith [(hρR x).1 t ⟨h2, ht.2⟩]
  have hΓs : ∀ x, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Γ x q.1 q.2) (univ ×ˢ Icc 0 δ) := fun x => by
    have hB : ContDiff ℝ ∞ B := Real.smoothTransition.contDiff.comp (by fun_prop)
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => W x (B q.1) (R x q.2) :=
      (hW x).comp ((hB.comp contDiff_fst).prodMk ((hR x).comp contDiff_snd))
    exact ((hγ x).comp contDiff_snd.contDiffOn fun q hq => hq.2).add
      (((hR x).comp contDiff_snd).smul (h1.sub ((hQ x).comp ((hR x).comp contDiff_snd)))).contDiffOn
  refine ⟨Γ, Φ, ε, hε, hεδ, hΓs, fun x => ?_, fun x t ht => ⟨?_, ?_⟩, fun x u t ht =>
    ⟨hΓfar x u t (by linarith [(hρR x).1 t ⟨by linarith [ht.1], ht.2⟩]), hΦfar x u t ht.1⟩,
    fun x u => ⟨?_, ?_⟩, fun x u t ht => ?_, fun x u t ht => ?_, fun u x y t ht t' ht' heq => ?_,
    fun x y hxy a ha heq => ?_⟩
  · have hA : Continuous fun q : ℝ × ℝ => A q.1 * ψ q.2 := by
      have h1 : Continuous A := Real.smoothTransition.continuous.comp (by fun_prop)
      have h2 : Continuous ψ := continuous_const.sub
        (Real.smoothTransition.continuous.comp (by fun_prop))
      fun_prop
    exact ((continuous_const.sub hA).continuousOn.smul
      ((hF x).comp continuousOn_snd fun q hq => hq.2)).add (hA.smul continuous_const).continuousOn
  · have hB0 : B 0 = 0 := Real.smoothTransition.zero_of_nonpos (by simp)
    simp [Γ, hB0, hW0]
  · have hA0 : A 0 = 0 := Real.smoothTransition.zero_of_nonpos (by simp)
    show (1 - A 0 * ψ t) • F x t + (A 0 * ψ t) • ((0, 1) : ℂ × ℝ) = F x t
    rw [hA0, zero_mul, sub_zero, one_smul, zero_smul, add_zero]
  · simp [Γ, h0, hR0]
  · show (1 - A u * ψ 0) • F x 0 + (A u * ψ 0) • ((0, 1) : ℂ × ℝ) = (0, 1)
    rw [hF0, ← add_smul, sub_add_cancel, one_smul]
  · rcases hcase x t ⟨ht.1, ht.2.trans hεδ.le⟩ with h1 | ⟨h1, h2⟩
    · rw [hΓfar x u t h1.le]
      exact (hnear x t ht).2.1
    · obtain ⟨s, hs, h3⟩ := hΓsmall x u t (Ico_subset_Icc_self h2) h1
      exact mem_ball_zero_iff.2 (h3.trans_lt ((hρR x).2 s hs).1)
  · rcases hcase x t ht with h1 | ⟨h1, h2⟩
    · have hev : Γ x u =ᶠ[𝓝[Icc 0 δ] t] γ x := by
        refine nhdsWithin_le_nhds ?_
        filter_upwards [(hR x).continuous.continuousAt.eventually_const_lt h1] with t' h3
        exact hΓfar x u t' h3.le
      rw [hev.derivWithin_eq (hΓfar x u t h1.le)]
      exact hΦ x u t ht
    · rcases le_or_gt (2 * u - 1) 0 with hu | hu
      · have hB0 : B u = 0 := Real.smoothTransition.zero_of_nonpos hu
        have h3 : Γ x u = γ x := funext fun t => by simp [Γ, hB0, hW0]
        rw [h3]
        exact hΦ x u t ht
      · have hA1 : A u = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        have h3 : Φ x u t = (0, 1) := by
          show (1 - A u * ψ t) • F x t + (A u * ψ t) • ((0, 1) : ℂ × ℝ) = (0, 1)
          rw [hA1, hψ1 t h2.2.le, mul_one, sub_self, zero_smul, one_smul, zero_add]
        have h4 : HasDerivWithinAt (Γ x u) (derivWithin (Γ x u) (Icc 0 δ) t) (Icc 0 δ) t :=
          ((hΓs x).comp (contDiff_const.prodMk contDiff_id).contDiffOn
            (fun t ht => ⟨mem_univ u, ht⟩) |>.differentiableOn (by simp) t ht).hasDerivWithinAt
        have h5 := abs_deriv_norm_le (z := fun t => (Γ x u t).1) (R := R x) (s := Icc 0 c)
          (uniqueDiffOn_Icc hc t (Ico_subset_Icc_self h2))
          (((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h4).mono
            (Icc_subset_Icc_right (by linarith)))
          ((hR x).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
          (Ico_subset_Icc_self h2) (hΓn x u)
        rw [h3, linearIndependent_vertical, ← norm_pos_iff]
        exact (abs_pos.2 (hRd x t (hcb x (Ico_subset_Icc_self h2))).ne').trans_le h5
  · have hmix : ∀ x y, ∀ t ∈ Icc 0 δ, ∀ t' ∈ Icc c δ, Γ x u t = Γ y u t' →
        (x = y ∧ t = t') ∨ (t = 0 ∧ t' = 0) := fun x y t ht t' ht' heq => by
      rw [hΓfar y u t' (by linarith [(hρR y).1 t' ht'])] at heq
      rcases hcase x t ht with h1 | ⟨h1, h2⟩
      · rw [hΓfar x u t h1.le] at heq
        exact hinj x y t ht t' ⟨hc.le.trans ht'.1, ht'.2⟩ heq
      · obtain ⟨s, hs, h3⟩ := hΓsmall x u t (Ico_subset_Icc_self h2) h1
        exact absurd (heq ▸ h3) (not_le.2 (((hρR x).2 s hs).2 y t' ht'))
    rcases le_total c t' with h1 | h1
    · exact hmix x y t ht t' ⟨h1, ht'.2⟩ heq
    rcases le_total c t with h2 | h2
    · exact (hmix y x t' ht' t ⟨h2, ht.2⟩ heq.symm).imp (fun h => ⟨h.1.symm, h.2.symm⟩) And.symm
    have h3 : R x t = R y t' := by
      rw [← hΓn x u t ⟨ht.1, h2⟩, heq, hΓn y u t' ⟨ht'.1, h1⟩]
    by_cases hxy : x = y
    · subst hxy
      exact Or.inl ⟨rfl, (hmono x).injOn (hcb x ⟨ht.1, h2⟩) (hcb x ⟨ht'.1, h1⟩) h3⟩
    rcases ht.1.eq_or_lt with h4 | h4
    · rw [← h4, hR0] at h3
      exact Or.inr ⟨h4.symm, ht'.1.eq_or_lt.elim Eq.symm fun h5 => absurd h3 (hRpos y t' h5).ne⟩
    · rcases le_or_gt (R x t) (2 * ρ) with h5 | h5
      · rw [hΓnear x u t ⟨ht.1, h2⟩, hΓnear y u t' ⟨ht'.1, h1⟩, ← h3] at heq
        exact absurd (smul_right_injective _ (hRpos x t h4).ne' heq)
          (hWne x y hxy (B u) (R x t) ⟨hRpos x t h4, h5⟩)
      · rw [hΓfar x u t h5.le, hΓfar y u t' (h3 ▸ h5.le)] at heq
        exact hinj x y t ht t' ht' heq
  · have hB1 : B 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hd : ∀ x, (derivWithin (Γ x 1) (Icc 0 δ) 0).1 = deriv (R x) 0 • (W x 1 0).1 := fun x => by
      have h1 : DifferentiableAt ℝ (fun t => W x 1 (R x t)) 0 :=
        ((hW x).comp (contDiff_const.prodMk (hR x))).differentiable (by simp) 0
      have h2 := ((hR x).differentiable (by simp) 0).hasDerivAt.smul h1.hasDerivAt
      rw [hR0, zero_smul, zero_add] at h2
      have h3 : Γ x 1 =ᶠ[𝓝[Icc 0 δ] 0] fun t => R x t • W x 1 (R x t) := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hc)] with t ht h4
        rw [hΓnear x 1 t ⟨ht.1, h4⟩, hB1]
      rw [(h2.hasDerivWithinAt.congr_of_eventuallyEq h3 (h3.self_of_nhdsWithin h00)).derivWithin
        (uniqueDiffOn_Icc hδ 0 h00)]
      rfl
    have hn : ∀ x, ‖(W x 1 0).1‖ = 1 := fun x => by
      simpa [hR0] using hWnorm x 1 0 ⟨le_rfl, hc.le⟩
    have hp : ∀ x, 0 < deriv (R x) 0 := fun x => hRd x 0 ⟨le_rfl, (hb x).le⟩
    rw [hd, hd, smul_smul] at heq
    have h1 := congrArg norm heq
    rw [norm_smul, norm_smul, hn, hn, mul_one, mul_one, Real.norm_of_nonneg (hp y).le,
      Real.norm_of_nonneg (mul_pos ha (hp x)).le] at h1
    rw [h1] at heq
    exact hW1 x y hxy (smul_right_injective ℂ (mul_pos ha (hp x)).ne' heq).symm

end Skein
