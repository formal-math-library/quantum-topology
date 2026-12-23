/-
A smooth isotopy of a vector space, cut off outside a compact set.
-/
import Canon.Lemmas.HandleCalculus.Gamma4.SignFlow
import Canon.Lemmas.Manifold.SupportedFamily
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Isotopies with compact support

The velocity of a smooth isotopy of a vector space, multiplied by a smooth function that is `1` on
the track of a compact set, is the velocity of an isotopy with compact support. Both agree on the
compact set, and the points that the first one fixes at all times stay fixed.

## Main results

* `Manifold.exists_isSupportedFamily_eqOn`
-/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A smooth isotopy, cut off outside a compact set.** -/
theorem exists_isSupportedFamily_eqOn {h k : ℝ × E → E} (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k)
    (hinv : ∀ s p, k (s, h (s, p)) = p ∧ h (s, k (s, p)) = p) (h0 : ∀ p, h (0, p) = p) {K : Set E}
    (hK : IsCompact K) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily univ Θ ∧ (∀ p ∈ K, Θ 1 p = h (1, p)) ∧
      ∀ p, (∀ s, h (s, p) = p) → ∀ s, Θ s p = p := by
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  let g : ℝ × E → E := fun q => h (Real.smoothTransition q.1, q.2)
  have hg : ContDiff ℝ ∞ g := hh.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)
  let V : ℝ × E → E := fun q => fderiv ℝ g q (1, 0)
  have hV : ContDiff ℝ ∞ V := (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hVd : ∀ s p, HasDerivAt (fun u => g (u, p)) (V (s, p)) s := fun s p =>
    ((hg.differentiable (by simp)) (s, p)).hasFDerivAt.comp_hasDerivAt (f := fun u => (u, p)) s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s p))
  -- the velocity of the isotopy at the point that it has reached
  let v : ℝ × E → E := fun q => V (q.1, k (Real.smoothTransition q.1, q.2))
  have hv : ContDiff ℝ ∞ v := hV.comp
    (contDiff_fst.prodMk (hk.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd)))
  have hv0 : ∀ q : ℝ × E, q.1 ∉ Icc (0 : ℝ) 1 → v q = 0 := fun q hq => by
    have hc : ∀ᶠ u in 𝓝 q.1, Real.smoothTransition u = Real.smoothTransition q.1 := by
      rcases lt_or_ge q.1 0 with h1 | h1
      · filter_upwards [Iio_mem_nhds h1] with u hu
        rw [Real.smoothTransition.zero_of_nonpos (le_of_lt hu),
          Real.smoothTransition.zero_of_nonpos h1.le]
      · have h2 : 1 < q.1 := lt_of_not_ge fun h2 => hq ⟨h1, h2⟩
        filter_upwards [Ioi_mem_nhds h2] with u hu
        rw [Real.smoothTransition.one_of_one_le (le_of_lt hu),
          Real.smoothTransition.one_of_one_le h2.le]
    let x := k (Real.smoothTransition q.1, q.2)
    refine (hVd q.1 x).unique ((hasDerivAt_const q.1 (g (q.1, x))).congr_of_eventuallyEq ?_)
    filter_upwards [hc] with u hu
    simp only [g, hu]
  -- the track of the compact set lies in a ball
  obtain ⟨R, hR0, hR⟩ : ∃ R > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, h (s, p) ∈ closedBall (0 : E) R := by
    obtain ⟨R, hR⟩ := ((isCompact_Icc.prod hK).image hh.continuous).isBounded.subset_closedBall 0
    exact ⟨max R 1, by positivity, fun s hs p hp =>
      closedBall_subset_closedBall (le_max_left _ _) (hR ⟨(s, p), ⟨hs, hp⟩, rfl⟩)⟩
  let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hR0, by linarith⟩
  let w : ℝ × E → E := fun q => χ q.2 • v q
  have hw : ContDiff ℝ ∞ w := (χ.contDiff.comp contDiff_snd).smul hv
  have hχ0 : ∀ p ∉ closedBall (0 : E) (R + 1), χ p = 0 := fun p hp =>
    χ.zero_of_le_dist (le_of_lt (not_le.1 hp))
  have hwc : HasCompactSupport w := by
    refine HasCompactSupport.intro (isCompact_Icc.prod (isCompact_closedBall (0 : E) (R + 1)))
      (K := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) (R + 1)) fun q hq => ?_
    rw [mem_prod, not_and_or] at hq
    rcases hq with hq | hq
    · simp only [w, hv0 q hq, smul_zero]
    · simp only [w, hχ0 _ hq, zero_smul]
  obtain ⟨Θ, Θ', hΘ, hΘ', h1, h2, hΘ0, hΘd, -, hfix, -⟩ :=
    HandleCalculus.Gamma4.exists_isotopy_keeping_sign hw hwc
  refine ⟨Θ, ⟨hΘ, hΘ0, ⟨Θ', hΘ', fun t x => ⟨h1 t x, h2 t x⟩⟩, closedBall 0 (R + 1),
    isCompact_closedBall _ _, subset_univ _, fun t x hx => hfix x (fun s => ?_) t⟩,
    fun p hp => ?_, fun p hp => hfix p fun s => ?_⟩
  · simp only [w, hχ0 _ hx, zero_smul]
  · obtain ⟨κ, hκ⟩ := hw.lipschitzWith_of_hasCompactSupport hwc (by simp)
    have hsol : ∀ u, HasDerivAt (fun u => g (u, p)) (w (u, g (u, p))) u := fun u => by
      have e1 : χ (g (u, p)) = 1 := χ.one_of_mem_closedBall
        (hR _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩ p hp)
      have e2 : k (Real.smoothTransition u, g (u, p)) = p := (hinv _ p).1
      have e3 : w (u, g (u, p)) = V (u, p) := by simp only [w, v, e1, e2, one_smul]
      exact e3 ▸ hVd u p
    have h := ODE_solution_unique_univ (v := fun t x => w (t, x)) (s := fun _ => univ) (t₀ := 0)
      (K := κ) (fun t => (LipschitzWith.of_dist_le_mul fun a b => by
        simpa [Prod.dist_eq] using hκ.dist_le_mul (t, a) (t, b)).lipschitzOnWith)
      (fun t => ⟨hΘd t p, mem_univ _⟩) (fun t => ⟨hsol t, mem_univ _⟩)
      (by simp [g, hΘ0, h0])
    simpa [g] using congrFun h 1
  · have e : k (Real.smoothTransition s, p) = p := by
      simpa only [hp] using (hinv (Real.smoothTransition s) p).1
    have hc : (fun u => g (u, p)) = fun _ => p := funext fun u => hp _
    have h3 := hVd s p
    rw [hc] at h3
    simp only [w, v, e, h3.unique (hasDerivAt_const s p), smul_zero]

end Manifold
