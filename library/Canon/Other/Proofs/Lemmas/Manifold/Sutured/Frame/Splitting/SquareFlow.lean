import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ChartFlow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The flow that raises a half disc

A compactly supported field along the imaginary axis of the coordinates `(w, t)`, of speed `ρ t`
on the strip `|re w| ≤ 1`, `0 ≤ im w ≤ 2`, where `ρ 0 = 1` and `ρ` vanishes off `|t| < 1`. Its
flow never lowers `im w`; in time two it is the translation by `2 ρ t` on the bottom of the strip
and what it carries into the strip under that height comes from below the axis.

## Main results

* `Canon.Sutured.exists_squareFlow`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A bump with values in `[0, 1]`, one at `0`, zero off `(-1, 1)`, with no critical points where
it is `1 / 2`. -/
private theorem exists_bump : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ ρ 0 = 1 ∧
    (∀ t, ρ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t, 1 ≤ |t| → ρ t = 0) ∧
    ∀ t, ρ t = 1 / 2 → deriv ρ t ≠ 0 := by
  set c := expNegInvGlue 1
  have hc : 0 < c := expNegInvGlue.pos_of_pos one_pos
  refine ⟨fun t => expNegInvGlue (1 - t ^ 2) / c,
    (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))).div_const c,
    by simp [c], fun t => ⟨div_nonneg (expNegInvGlue.nonneg _) hc.le, ?_⟩,
    fun t ht => ?_, fun t ht => ?_⟩
  · exact (div_le_one hc).2 (expNegInvGlue.monotone (by nlinarith [sq_nonneg t]))
  · simp only
    rw [expNegInvGlue.zero_of_nonpos, zero_div]
    have : (1 : ℝ) ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
    linarith
  · simp only at ht
    have hpos : 0 < 1 - t ^ 2 := by
      by_contra! h
      rw [expNegInvGlue.zero_of_nonpos h, zero_div] at ht
      norm_num at ht
    have ht0 : t ≠ 0 := fun h => by
      subst h
      simp [c] at ht
    have hd : HasDerivAt expNegInvGlue (Real.exp (-(1 - t ^ 2)⁻¹) * ((1 - t ^ 2) ^ 2)⁻¹)
        (1 - t ^ 2) := by
      refine ((hasDerivAt_inv hpos.ne').neg.exp.congr_deriv (by simp)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hpos] with s hs
      exact if_neg (not_le.2 hs)
    have h' := (hd.comp t ((hasDerivAt_pow 2 t).const_sub 1)).div_const c
    simp only [Function.comp_def] at h'
    rw [h'.deriv]
    simp [hc.ne', hpos.ne', ht0, Real.exp_ne_zero]

/-- **The flow that raises a half disc.** -/
theorem exists_squareFlow {S : Set (ℂ × ℝ)} (hS : IsOpen S)
    (hB : {p : ℂ × ℝ | |p.1.re| ≤ 1 ∧ p.1.im ∈ Icc 0 2 ∧ |p.2| ≤ 1} ⊆ S) :
    ∃ (ρ : ℝ → ℝ) (g : ℝ → ℂ × ℝ → ℂ × ℝ) (K : Set (ℂ × ℝ)),
      ContDiff ℝ ∞ ρ ∧ ρ 0 = 1 ∧ (∀ t, ρ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t, 1 ≤ |t| → ρ t = 0) ∧
      (∀ t, ρ t = 1 / 2 → deriv ρ t ≠ 0) ∧
      IsCompact K ∧ K ⊆ S ∧ ContDiff ℝ ∞ (fun q : ℝ × (ℂ × ℝ) => g q.1 q.2) ∧
      (∀ p, g 0 p = p) ∧ (∀ s r p, g (s + r) p = g s (g r p)) ∧ (∀ s, ∀ p ∉ K, g s p = p) ∧
      (∀ s p, (g s p).1.re = p.1.re ∧ (g s p).2 = p.2) ∧
      (∀ p, Monotone fun s => (g s p).1.im) ∧
      (∀ q : ℂ × ℝ, |q.1.re| ≤ 1 → q.1.im ∈ Icc 0 2 →
        (2 * ρ q.2 ≤ q.1.im → g (-2) q = (q.1 - (2 * ρ q.2 : ℝ) • Complex.I, q.2)) ∧
        (q.1.im < 2 * ρ q.2 → (g (-2) q).1.im < 0)) ∧
      ∀ p : ℂ × ℝ, |p.1.re| ≤ 1 → p.1.im = 0 →
        ∀ᶠ q in 𝓝 p, g 2 q = (q.1 + (2 * ρ q.2 : ℝ) • Complex.I, q.2) := by
  obtain ⟨ρ, hρs, hρ0, hρI, hρout, hρd⟩ := exists_bump
  set B : Set (ℂ × ℝ) := {p | |p.1.re| ≤ 1 ∧ p.1.im ∈ Icc 0 2 ∧ |p.2| ≤ 1}
  have hBc : IsCompact B := by
    have hB' : B = (fun r : ℝ × ℝ × ℝ => ((r.1 : ℂ) + (r.2.1 : ℂ) * Complex.I, r.2.2)) ''
        (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1) := by
      refine Subset.antisymm (fun p ⟨h1, h2, h3⟩ => ⟨(p.1.re, p.1.im, p.2),
        ⟨abs_le.1 h1, h2, abs_le.1 h3⟩, Prod.ext (Complex.re_add_im p.1) rfl⟩) ?_
      rintro _ ⟨⟨x, y, t⟩, ⟨hx, hy, ht⟩, rfl⟩
      exact ⟨by simpa using abs_le.2 hx, by simpa using hy, abs_le.2 ht⟩
    exact hB' ▸ (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image (by fun_prop)
  obtain ⟨K, hK, hBK, hKS⟩ := exists_compact_between hBc hS hB
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, ℂ × ℝ)) (n := ⊤) hBc.isClosed hBK
  set X : ℂ × ℝ → ℂ × ℝ := fun p => ((χ p * ρ p.2) • Complex.I, 0)
  have hX : ContDiff ℝ ∞ X :=
    (((contMDiff_iff_contDiff.1 χ.contMDiff).mul (hρs.comp contDiff_snd)).smul
      contDiff_const).prodMk contDiff_const
  have hXK : ∀ p ∉ K, X p = 0 := fun p hp => by simp [X, hχ0 p hp]
  have hXc : HasCompactSupport X := HasCompactSupport.intro hK hXK
  have hsupp : tsupport X ⊆ K :=
    closure_minimal (fun p hp => by_contra fun h => hp (hXK p h)) hK.isClosed
  obtain ⟨g, hg, hg0, hadd, hgd, hgfix, huniq⟩ := exists_fieldFlow hX hXc
  have hu : ∀ p s, HasDerivAt (fun r => (g r p).1.re) 0 s := fun p s => by
    exact ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt.comp_hasDerivAt s
      (hgd p s)).congr_deriv (by simp [X])
  have ht : ∀ p s, HasDerivAt (fun r => (g r p).2) 0 s := fun p s => by
    exact ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt s
      (hgd p s)).congr_deriv (by simp [X])
  have hv : ∀ p s, HasDerivAt (fun r => (g r p).1.im) (χ (g s p) * ρ (g s p).2) s := fun p s => by
    exact ((Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt.comp_hasDerivAt s
      (hgd p s)).congr_deriv (by simp [X])
  have hkeep : ∀ s p, (g s p).1.re = p.1.re ∧ (g s p).2 = p.2 := fun s p => by
    refine ⟨?_, ?_⟩
    · simpa [hg0] using is_const_of_deriv_eq_zero (fun r => (hu p r).differentiableAt)
        (fun r => (hu p r).deriv) s 0
    · simpa [hg0] using is_const_of_deriv_eq_zero (fun r => (ht p r).differentiableAt)
        (fun r => (ht p r).deriv) s 0
  have hmono : ∀ p, Monotone fun s => (g s p).1.im := fun p =>
    monotone_of_hasDerivAt_nonneg (hv p) fun s => mul_nonneg (hχI _).1 (hρI _).1
  have hstill : ∀ p : ℂ × ℝ, ρ p.2 = 0 → ∀ s, g s p = p := fun p hp s => by
    have hkill : ∀ r, 0 ≤ r → g r p = p := fun r hr => huniq (fun _ => p) r hr fun u _ =>
      (hasDerivAt_const u p).congr_deriv (by simp [X, hp, Prod.mk_zero_zero])
    rcases le_total 0 s with h | h
    · exact hkill s h
    · conv_lhs => rw [← hkill (-s) (neg_nonneg.2 h)]
      rw [← hadd, add_neg_cancel, hg0]
  -- the translation
  have htrans : ∀ (p : ℂ × ℝ) (T : ℝ), 0 ≤ T →
      (∀ s ∈ Icc (0 : ℝ) T, χ (p.1 + (s * ρ p.2 : ℝ) • Complex.I, p.2) = 1 ∨ ρ p.2 = 0) →
      g T p = (p.1 + (T * ρ p.2 : ℝ) • Complex.I, p.2) := fun p T hT h => by
    have h' := huniq (fun s => (p.1 + (s * ρ p.2 : ℝ) • Complex.I, p.2)) T hT fun s hs => by
      refine ((((hasDerivAt_id s).mul_const (ρ p.2)).smul_const Complex.I).const_add p.1
        |>.prodMk (hasDerivAt_const s p.2)).congr_deriv (Prod.ext ?_ rfl)
      rcases h s hs with h1 | h1 <;> simp only [X, h1, one_mul, mul_zero]
    simpa using h'
  have hone : ∀ q : ℂ × ℝ, q ∈ B → χ q = 1 := fun q hq => hχ1.self_of_nhdsSet q hq
  have hback : ∀ q : ℂ × ℝ, |q.1.re| ≤ 1 → q.1.im ∈ Icc 0 2 → ∀ T, 0 ≤ T →
      T * ρ q.2 ≤ q.1.im → g (-T) q = (q.1 - (T * ρ q.2 : ℝ) • Complex.I, q.2) := by
    intro q hq1 hq2 T hT hle
    have h := htrans (q.1 - (T * ρ q.2 : ℝ) • Complex.I, q.2) T hT fun s hs => by
      rcases le_or_gt |q.2| 1 with hq3 | hq3
      · refine .inl (hone _ ⟨by simpa using hq1, ?_, hq3⟩)
        have := mul_le_mul_of_nonneg_right hs.2 (hρI q.2).1
        have := mul_nonneg hs.1 (hρI q.2).1
        simp only [Complex.add_im, Complex.sub_im, Complex.smul_im, Complex.I_im, smul_eq_mul,
          mul_one]
        exact ⟨by linarith, by linarith [hq2.2]⟩
      · exact .inr (hρout _ hq3.le)
    simp only [sub_add_cancel] at h
    have hz := hadd (-T) T (q.1 - (T * ρ q.2 : ℝ) • Complex.I, q.2)
    rw [h, neg_add_cancel, hg0] at hz
    exact hz.symm
  refine ⟨ρ, fun s => g s, K, hρs, hρ0, hρI, hρout, hρd, hK, hKS, hg, hg0, hadd,
    fun s p hp => hgfix s p fun h => hp (hsupp h), hkeep, hmono,
    fun q hq1 hq2 => ⟨hback q hq1 hq2 2 zero_le_two, fun hlt => ?_⟩, fun p hp1 hp2 => ?_⟩
  · have hρpos : 0 < ρ q.2 := by linarith [hq2.1]
    set s₀ := q.1.im / ρ q.2
    have hs₀ : 0 ≤ s₀ := div_nonneg hq2.1 hρpos.le
    have hs₀2 : s₀ < 2 := (div_lt_iff₀ hρpos).2 hlt
    have hmul : s₀ * ρ q.2 = q.1.im := div_mul_cancel₀ _ hρpos.ne'
    have hmid := hback q hq1 hq2 s₀ hs₀ hmul.le
    rw [hmul] at hmid
    set m : ℂ × ℝ := (q.1 - (q.1.im : ℝ) • Complex.I, q.2)
    have hm : m.1.im = 0 := by simp [m]
    have hmB : m ∈ B := by
      refine ⟨by simpa [m] using hq1, by simp [hm], not_lt.1 fun h => ?_⟩
      exact hρpos.ne' (hρout q.2 h.le)
    have hd : HasDerivAt (fun r => (g r m).1.im) (ρ q.2) 0 :=
      (hv m 0).congr_deriv (by rw [hg0, hone m hmB, one_mul])
    obtain ⟨r, hr, hr'⟩ : ∃ r, -(2 - s₀) < r ∧ r < 0 ∧ (g r m).1.im < 0 := by
      have h1 : ∀ᶠ r in 𝓝[<] (0 : ℝ), 0 < slope (fun r => (g r m).1.im) 0 r :=
        ((hasDerivAt_iff_tendsto_slope_left_right.1 hd).1).eventually_const_lt hρpos
      obtain ⟨r, hr, hr0, hr1⟩ := (h1.and (eventually_mem_nhdsWithin.and
        (nhdsWithin_le_nhds (Ioi_mem_nhds (show -(2 - s₀) < (0 : ℝ) by linarith))))).exists
      refine ⟨r, hr1, hr0, ?_⟩
      rw [slope_def_field, hg0, hm] at hr
      rcases div_pos_iff.1 hr with ⟨-, h⟩ | ⟨h, -⟩
      · linarith [show r < 0 from hr0]
      · simpa using h
    show (g (-2) q).1.im < 0
    rw [show (-2 : ℝ) = -(2 - s₀) + -s₀ by ring, hadd, hmid]
    exact (hmono m hr.le).trans_lt hr'.2
  · rcases lt_or_ge 1 |p.2| with h | h
    · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        ((isOpen_lt continuous_const continuous_abs).mem_nhds h)] with q hq
      have h0 := hρout q.2 (le_of_lt hq)
      simp [hstill q h0, h0]
    · have hev : ∀ᶠ q in 𝓝 p, ∀ s ∈ Icc (0 : ℝ) 2,
          χ (q.1 + (s * ρ q.2 : ℝ) • Complex.I, q.2) = 1 := by
        refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
        have hmem : (p.1 + (s * ρ p.2 : ℝ) • Complex.I, p.2) ∈ B := by
          refine ⟨by simpa using hp1, ?_, h⟩
          have := mul_le_mul hs.2 (hρI p.2).2 (hρI p.2).1 (zero_le_two (α := ℝ))
          have := mul_nonneg hs.1 (hρI p.2).1
          simp only [Complex.add_im, Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one, hp2]
          exact ⟨by linarith, by linarith⟩
        have hc : Continuous fun z : (ℂ × ℝ) × ℝ =>
            ((z.1.1 + (z.2 * ρ z.1.2 : ℝ) • Complex.I, z.1.2) : ℂ × ℝ) := by
          have := hρs.continuous
          fun_prop
        exact (hc.tendsto (p, s)).eventually (eventually_nhdsSet_iff_forall.1 hχ1 _ hmem)
      filter_upwards [hev] with q hq
      exact htrans q 2 zero_le_two fun s hs => .inl (hq s hs)

end Canon.Sutured

end
