/-
The zero levels of a family of heights of the strip carried along one another.
-/
import Canon.Lemmas.Analysis.BoundedFlow
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition.Component
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Levels in a family of heights

A smooth periodic family of heights of the strip has a regular zero level throughout.  A field of
space tangent to the edges and over the parameter carries the zero level of each height to those of
the others, equivariantly in the periods and fixing the points at which the family is constant.  So
the ends of an arc move continuously along their edges and stay joined, and all points of an arc
move into the arc between them.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsLevelFlow`

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_isLevelFlow`
* `Manifold3.SeifertIsotopy.Thin.IsLevelFlow.exists_arc`
* `Manifold3.SeifertIsotopy.Thin.exists_transport`
-/

open Set Function Filter Topology Metric LipschitzFlow SmoothFlow
open scoped ContDiff NNReal

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- A quantity growing at a rate proportional to itself is a positive multiple of where it
started. -/
theorem exists_pos_eq_mul {f k : ℝ → ℝ} (hk : Continuous k)
    (hf : ∀ t, HasDerivAt f (k t * f t) t) (t : ℝ) : ∃ c, 0 < c ∧ f t = c * f 0 := by
  set P : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, k r
  have hP : ∀ s, HasDerivAt P (k s) s := fun s => (hk.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hd : ∀ s, HasDerivAt (fun r => f r * Real.exp (-P r)) 0 s := fun s => by
    refine ((hf s).mul (hP s).neg.exp).congr_deriv ?_
    ring
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simp only [P, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at h
  refine ⟨Real.exp (P t), Real.exp_pos _, ?_⟩
  rw [← h, Real.exp_neg]
  field_simp
  rfl

/-- `T (s, r, ·)` carries the zero level of the family `F` at the parameter `s` in the strip to
that at `r`. It keeps the edges, composes, commutes with the periods and fixes the points at which
the family does not change. -/
structure IsLevelFlow (F : ℝ × (ℝ × ℝ) → ℝ) (T : C(ℝ × ℝ × (ℝ × ℝ), ℝ × ℝ)) : Prop where
  refl : ∀ s z, T (s, s, z) = z
  mem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, ∀ z : ℝ × ℝ, |z.1| ≤ 1 → F (s, z) = 0 →
    |(T (s, r, z)).1| ≤ 1 ∧ F (r, T (s, r, z)) = 0
  edge : ∀ s r (z : ℝ × ℝ), |z.1| = 1 → (T (s, r, z)).1 = z.1
  comp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, ∀ q (z : ℝ × ℝ), |z.1| ≤ 1 →
    T (r, q, T (s, r, z)) = T (s, q, z)
  add_int : ∀ s r z (k : ℤ), T (s, r, z + (0, (k : ℝ))) = T (s, r, z) + (0, (k : ℝ))
  fixed : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, ∀ z : ℝ × ℝ, |z.1| ≤ 1 →
    (∀ u ∈ Icc (0 : ℝ) 1, fderiv ℝ F (u, z) (1, 0) = 0) → T (s, r, z) = z

/-- **Regular levels of a family flow into one another.** -/
theorem exists_isLevelFlow {F : ℝ × (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hper : ∀ s z, F (s, z + (0, 1)) = F (s, z))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, IsRegularLevel (fun z => F (s, z)) 0) :
    ∃ T, IsLevelFlow F T := by
  have hFd : ∀ q, HasFDerivAt F (fderiv ℝ F q) q := fun q =>
    (hF.differentiable (by simp) q).hasFDerivAt
  set Fs : ℝ × (ℝ × ℝ) → ℝ := fun q => fderiv ℝ F q (1, 0)
  set Fx : ℝ × (ℝ × ℝ) → ℝ := fun q => fderiv ℝ F q (0, (1, 0))
  set Fy : ℝ × (ℝ × ℝ) → ℝ := fun q => fderiv ℝ F q (0, (0, 1))
  set fac : ℝ × (ℝ × ℝ) → ℝ := fun q => 1 - q.2.1 ^ 2
  have hFslice : ∀ (q : ℝ × (ℝ × ℝ)) v, fderiv ℝ (fun z => F (q.1, z)) q.2 v
      = fderiv ℝ F q (0, v) := fun q v => by
    rw [show fderiv ℝ (fun z => F (q.1, z)) q.2 = _ from
      ((hFd q).comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).fderiv]
    rfl
  have hFv : ∀ q (s x y : ℝ), fderiv ℝ F q (s, (x, y)) = s * Fs q + x * Fx q + y * Fy q := by
    intro q s x y
    rw [show ((s, (x, y)) : ℝ × (ℝ × ℝ)) = s • ((1 : ℝ), (0 : ℝ × ℝ)) +
      x • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) + y • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) by simp]
    simp only [map_add, map_smul, smul_eq_mul, Fs, Fx, Fy]
  set den : ℝ × (ℝ × ℝ) → ℝ := fun q => (fac q * Fx q) ^ 2 + Fy q ^ 2
  have hd' := hF.fderiv_right (m := ∞) (by simp)
  have hs : ContDiff ℝ ∞ Fs := hd'.clm_apply contDiff_const
  have hx : ContDiff ℝ ∞ Fx := hd'.clm_apply contDiff_const
  have hy : ContDiff ℝ ∞ Fy := hd'.clm_apply contDiff_const
  have hfac : ContDiff ℝ ∞ fac := contDiff_const.sub (contDiff_snd.fst.pow 2)
  have hden : ContDiff ℝ ∞ den := ((hfac.mul hx).pow 2).add (hy.pow 2)
  -- the level is uniformly regular
  set B : Set (ℝ × (ℝ × ℝ)) := Icc (0 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hB : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hpos : ∀ q : ℝ × (ℝ × ℝ), q.1 ∈ Icc (0 : ℝ) 1 → |q.2.1| ≤ 1 → F q = 0 → 0 < den q := by
    intro q hq hx' h0
    refine lt_of_le_of_ne (by positivity) fun hd => ?_
    have h1 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hd.symm
    rw [pow_eq_zero_iff two_ne_zero, pow_eq_zero_iff two_ne_zero, mul_eq_zero] at h1
    obtain ⟨h1, h2⟩ := h1
    rcases eq_or_lt_of_le hx' with he | he
    · exact (hreg _ hq).edge q.2 he h0 ((hFslice q _).trans h2)
    · refine (hreg _ hq).regular q.2 hx' h0 (ContinuousLinearMap.ext fun v => ?_)
      rw [fderiv_apply_prod, hFslice, hFslice]
      have hfac0 : fac q ≠ 0 := ne_of_gt (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 he))
      simp [show fderiv ℝ F q (0, (1, 0)) = 0 from h1.resolve_left hfac0,
        show fderiv ℝ F q (0, (0, 1)) = 0 from h2]
  -- all the coefficients are periodic
  have hper' : ∀ (k : ℤ) (q : ℝ × (ℝ × ℝ)), F (q + (0, (0, (k : ℝ)))) = F q := fun k q => by
    have h : Periodic (fun z => F (q.1, z)) ((0, 1) : ℝ × ℝ) := hper q.1
    calc F (q + (0, (0, (k : ℝ)))) = F (q.1, q.2 + (0, (k : ℝ))) :=
          congrArg F (Prod.ext (add_zero _) rfl)
      _ = F q := by simpa using h.zsmul k q.2
  have hFp : ∀ (k : ℤ) (q : ℝ × (ℝ × ℝ)),
      fderiv ℝ F (q + (0, (0, (k : ℝ)))) = fderiv ℝ F q := fun k q => by
    rw [← fderiv_comp_add_right (f := F) ((0 : ℝ), ((0 : ℝ), (k : ℝ))), funext (hper' k)]
  obtain ⟨κ, hκ, hκB⟩ : ∃ κ > 0, ∀ q ∈ B, F q = 0 → κ < den q := by
    obtain ⟨m, hm, hmB⟩ := (hB.inter_right (isClosed_eq hF.continuous continuous_const)
      (t := {q | F q = 0})).exists_forall_le' hden.continuous.continuousOn (a := 0)
      fun q hq => hpos q hq.1.1 (abs_le.2 hq.1.2.1) hq.2
    exact ⟨m / 2, half_pos hm, fun q hq h0 => (half_lt_self hm).trans_le (hmB q ⟨hq, h0⟩)⟩
  have huniform : ∀ q : ℝ × (ℝ × ℝ), q.1 ∈ Icc (0 : ℝ) 1 → |q.2.1| ≤ 1 → F q = 0 → κ < den q := by
    intro q hq hx' h0
    set q' := q + ((0 : ℝ), ((0 : ℝ), ((-⌊q.2.2⌋ : ℤ) : ℝ))) with hq'
    have h2 : den q' = den q := by
      simp only [den, fac, Fx, Fy, q', hFp, Prod.snd_add, Prod.fst_add, add_zero]
    refine (hκB q' ⟨by simpa [q'] using hq, ⟨by simpa [q'] using abs_le.1 hx', ?_⟩⟩
      ((hper' _ q).trans h0)).trans_le h2.le
    simp only [q', Prod.snd_add, Int.cast_neg, mem_Icc]
    constructor <;> linarith [Int.floor_le q.2.2, Int.lt_floor_add_one q.2.2]
  -- the field
  set D : ℝ × (ℝ × ℝ) → ℝ := fun q => den q + (1 - Real.smoothTransition (den q / κ))
  have hD : ∀ q, 0 < D q := fun q => by
    have h0 : 0 ≤ den q := by positivity
    rcases h0.eq_or_lt with h | h
    · simp [D, ← h, Real.smoothTransition.zero_of_nonpos]
    · linarith [Real.smoothTransition.le_one (den q / κ), show D q = den q + _ from rfl]
  have hDs : ContDiff ℝ ∞ D := hden.add (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (hden.div_const κ)))
  set N : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q => (-Fs q / D q) • (fac q ^ 2 * Fx q, Fy q)
  have hN : ContDiff ℝ ∞ N := (hs.neg.div hDs fun q => (hD q).ne').smul
    (((hfac.pow 2).mul hx).prodMk hy)
  have hann : ∀ q, κ < den q → fderiv ℝ F q (1, N q) = 0 := fun q hq => by
    have h1 : D q = den q := by
      simp [D, Real.smoothTransition.one_of_one_le ((one_le_div hκ).2 hq.le)]
    have h0 : den q ≠ 0 := (hκ.trans hq).ne'
    simp only [N, Prod.smul_mk, smul_eq_mul, hFv, h1]
    rw [one_mul]
    field_simp
    simp only [den]
    ring
  have hNp : ∀ (k : ℤ) q, N (q + (0, (0, (k : ℝ)))) = N q := fun k q => by
    simp only [N, D, den, fac, Fs, Fx, Fy, hFp, Prod.snd_add, Prod.fst_add, add_zero]
  -- the field, cut off in the parameter and across the strip
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨3, 4, by norm_num, by norm_num⟩
  set V : ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun q => b (q.1, q.2.1) • ((1 : ℝ), N q)
  have hV : ContDiff ℝ ∞ V :=
    (b.contDiff.comp (contDiff_fst.prodMk contDiff_snd.fst)).smul (contDiff_const.prodMk hN)
  have hVp : ∀ (k : ℤ) q, V (q + (0, (0, (k : ℝ)))) = V q := fun k q => by
    simp only [V, hNp, Prod.fst_add, Prod.snd_add, add_zero]
  have hVd : ∀ (k : ℤ) q, fderiv ℝ V (q + (0, (0, (k : ℝ)))) = fderiv ℝ V q := fun k q => by
    rw [← fderiv_comp_add_right (f := V) ((0 : ℝ), ((0 : ℝ), (k : ℝ))), funext (hVp k)]
  set Q : Set (ℝ × (ℝ × ℝ)) := Icc (-5 : ℝ) 5 ×ˢ (Icc (-5 : ℝ) 5 ×ˢ Icc (0 : ℝ) 1)
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hout : ∀ q : ℝ × (ℝ × ℝ), 4 < ‖(q.1, q.2.1)‖ → V =ᶠ[𝓝 q] 0 := fun q hq => by
    have hc : Continuous fun r : ℝ × (ℝ × ℝ) => ‖(r.1, r.2.1)‖ :=
      (continuous_fst.prodMk continuous_snd.fst).norm
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hq] with r hr
    have h0 : b (r.1, r.2.1) = 0 := b.zero_of_le_dist (by
      rw [dist_zero_right]
      exact le_of_lt hr)
    simp [V, h0]
  have hred : ∀ q : ℝ × (ℝ × ℝ), (V q = 0 ∧ fderiv ℝ V q = 0) ∨
      ∃ q' ∈ Q, V q' = V q ∧ fderiv ℝ V q' = fderiv ℝ V q := fun q => by
    by_cases hq : ‖(q.1, q.2.1)‖ ≤ 4
    · refine Or.inr ⟨_, ?_, hVp (-⌊q.2.2⌋) q, hVd _ q⟩
      rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le] at hq
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
      refine ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩, ?_⟩
      simp only [Prod.snd_add, Int.cast_neg, mem_Icc]
      constructor <;> linarith [Int.floor_le q.2.2, Int.lt_floor_add_one q.2.2]
    · exact Or.inl ⟨(hout q (not_le.1 hq)).self_of_nhds, by
        rw [(hout q (not_le.1 hq)).fderiv_eq]
        exact fderiv_const_apply 0⟩
  obtain ⟨C₀, hC₀⟩ := hQ.exists_bound_of_continuousOn hV.continuous.continuousOn
  obtain ⟨K₀, hK₀⟩ := hQ.exists_bound_of_continuousOn
    (hV.continuous_fderiv (by simp)).continuousOn
  have hKlip : LipschitzWith K₀.toNNReal V :=
    lipschitzWith_of_nnnorm_fderiv_le (hV.differentiable (by simp)) fun q => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      rcases hred q with ⟨-, h⟩ | ⟨q', hq', -, h⟩
      · rw [h, norm_zero]
        exact NNReal.coe_nonneg _
      · exact h ▸ (hK₀ q' hq').trans (Real.le_coe_toNNReal K₀)
  have hCb : ∀ q, ‖V q‖ ≤ C₀.toNNReal := fun q => by
    rcases hred q with ⟨h, -⟩ | ⟨q', hq', h, -⟩
    · simp [h]
    · exact h ▸ (hC₀ q' hq').trans (Real.le_coe_toNNReal C₀)
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘadd⟩ := exists_contDiff_flow_of_bounded hV hKlip hCb
  set γ : ℝ × (ℝ × ℝ) → ℝ → ℝ × (ℝ × ℝ) := fun q τ => Θ τ q
  have hγd : ∀ q τ, HasDerivAt (γ q) (V (γ q τ)) τ := fun q τ => hΘd τ q
  have hγc : ∀ q, Continuous (γ q) := fun q =>
    continuous_iff_continuousAt.2 fun τ => (hγd q τ).continuousAt
  -- the strip and the edges are preserved
  have hkeep : ∀ z τ, ∃ c, 0 < c ∧ fac (γ z τ) = c * fac z := by
    intro z τ
    have hd : ∀ r, HasDerivAt (fun r => fac (γ z r))
        ((-2 * (γ z r).2.1 * (b ((γ z r).1, (γ z r).2.1) * (-Fs (γ z r) / D (γ z r))) * fac (γ z r) * Fx (γ z r)) *
          fac (γ z r)) r := fun r => by
      have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt r (hγd z r))
      refine ((h1.pow 2).const_sub 1).congr_deriv ?_
      simp only [V, N, Prod.smul_mk, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
        smul_eq_mul, comp_apply]
      ring
    obtain ⟨c, hc, he⟩ := exists_pos_eq_mul ((((((continuous_const.mul (hγc z).snd.fst).mul
      ((b.continuous.comp ((hγc z).fst.prodMk (hγc z).snd.fst)).mul (((hs.continuous.comp (hγc z)).neg).div
        (hDs.continuous.comp (hγc z)) fun r => (hD _).ne'))).mul
        (hfac.continuous.comp (hγc z))).mul (hx.continuous.comp (hγc z))))) hd τ
    exact ⟨c, hc, by simpa [γ, hΘ0] using he⟩
  have hin : ∀ z : ℝ × (ℝ × ℝ), |z.2.1| ≤ 1 → ∀ τ, |(γ z τ).2.1| ≤ 1 := fun z hz τ => by
    obtain ⟨c, hc, he⟩ := hkeep z τ
    rw [← sq_le_one_iff_abs_le_one]
    have : 0 ≤ fac (γ z τ) :=
      he ▸ mul_nonneg hc.le (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 hz))
    simp only [fac] at this
    linarith
  have hedge : ∀ z : ℝ × (ℝ × ℝ), |z.2.1| = 1 → ∀ τ, (γ z τ).2.1 = z.2.1 := fun z hz τ => by
    have hz2 : z.2.1 ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hz)
    have hsq : ∀ r, (γ z r).2.1 ^ 2 = 1 := fun r => by
      obtain ⟨c, -, he⟩ := hkeep z r
      simp only [fac, hz2, sub_self, mul_zero] at he
      linarith
    by_contra hne
    have hopp : (γ z τ).2.1 = -z.2.1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((hsq τ).trans hz2.symm) with h | h
      exacts [absurd h hne, h]
    have h0 : (0 : ℝ) ∈ uIcc (γ z 0).2.1 (γ z τ).2.1 := by
      rw [show γ z 0 = z from hΘ0 z, hopp, mem_uIcc]
      rcases (abs_eq zero_le_one).1 hz with h | h <;> simp [h]
    obtain ⟨r, -, hr⟩ := intermediate_value_uIcc (f := fun r => (γ z r).2.1)
      (hγc z).snd.fst.continuousOn h0
    simpa [show (γ z r).2.1 = 0 from hr] using hsq r
  -- the parameter runs with time
  have hfst : ∀ (q : ℝ × (ℝ × ℝ)), q.1 ∈ Icc (0 : ℝ) 1 → |q.2.1| ≤ 1 → ∀ τ ∈ Icc (-1 : ℝ) 1,
      (γ q τ).1 = q.1 + τ := by
    intro q hq hx τ hτ
    have hd : ∀ r, HasDerivAt (fun r => (γ q r).1) (b ((γ q r).1, (γ q r).2.1)) r := fun r => by
      have := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt r (hγd q r)
      simpa [V, Function.comp_def] using this
    have h0 : (γ q 0).1 = q.1 := by simp [γ, hΘ0]
    have hb1 : ∀ r ∈ Icc (-1 : ℝ) 1, b ((γ q r).1, (γ q r).2.1) = 1 := fun r hr => by
      refine b.one_of_mem_closedBall ?_
      have hm := (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r => (γ q r).1) (C := 1) (fun r _ => (hd r).hasDerivWithinAt)
        (fun r _ => by rw [Real.norm_of_nonneg b.nonneg]; exact b.le_one)
        (mem_univ 0) (mem_univ r)
      rw [h0, one_mul, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_le] at hm
      have hr1 : |r| ≤ 1 := abs_le.2 hr
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      refine ⟨abs_le.2 ⟨?_, ?_⟩, (hin q hx r).trans (by norm_num)⟩
      · linarith [hq.1, hm.1]
      · linarith [hq.2, hm.2]
    have := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => (γ q r).1 - r) (C := 0)
      (fun r hr => (((hd r).sub (hasDerivAt_id r)).congr_deriv
        (by rw [hb1 r hr, sub_self])).hasDerivWithinAt)
      (fun r _ => by simp) (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) hτ
    simp only [zero_mul, norm_le_zero_iff, h0, sub_zero, sub_eq_zero] at this
    linarith
  -- the level is carried along
  have hlevel : ∀ (q : ℝ × (ℝ × ℝ)), q.1 ∈ Icc (0 : ℝ) 1 → |q.2.1| ≤ 1 → F q = 0 →
      ∀ τ ∈ Icc (-q.1) (1 - q.1), F (γ q τ) = 0 := by
    intro q hq hx h0 τ hτ
    set J := Icc (-q.1) (1 - q.1)
    set A : Set J := {r | F (γ q r) = 0}
    have hc : Continuous fun r : J => F (γ q r) :=
      hF.continuous.comp ((hγc q).comp continuous_subtype_val)
    have hopen : IsOpen A := isOpen_iff_eventually.2 fun x hxA => by
      have hx1 : (γ q x).1 ∈ Icc (0 : ℝ) 1 := by
        rw [hfst q hq hx x ⟨by linarith [x.2.1, hq.2], by linarith [x.2.2, hq.1]⟩]
        exact ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
      obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
        ((hden.continuous.comp (hγc q)).continuousAt.eventually
          (lt_mem_nhds (huniform _ hx1 (hin q hx x) hxA)))
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (ball_mem_nhds (x : ℝ) hη)] with r hr
      have := (convex_ball (x : ℝ) η).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r => F (γ q r)) (C := 0) (fun u hu => by
          refine (((hFd _).comp_hasDerivAt u (hγd q u)).congr_deriv
            (show _ = (0 : ℝ) from ?_)).hasDerivWithinAt
          simp only [V, map_smul, smul_eq_mul]
          rw [hann _ (hball hu), mul_zero])
        (fun u _ => by simp) (mem_ball_self hη) hr
      simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
      exact this.trans hxA
    have : PreconnectedSpace J := Subtype.preconnectedSpace isPreconnected_Icc
    have hA : A = univ := IsClopen.eq_univ ⟨isClosed_eq hc continuous_const, hopen⟩
      ⟨⟨0, by linarith [hq.1], by linarith [hq.2]⟩, show F (γ q 0) = 0 by simp [γ, hΘ0, h0]⟩
    exact (hA.ge (mem_univ (⟨τ, hτ⟩ : J)) :)
  -- the translates and the constant solutions
  have hsol : ∀ q, IsSol (fun _ => V) (γ q) := hγd
  have hshift : ∀ q τ (k : ℤ), γ (q + (0, (0, (k : ℝ)))) τ = γ q τ + (0, (0, (k : ℝ))) :=
      fun q τ k => by
    have h : IsSol (fun _ => V) fun r => γ q r + (0, (0, (k : ℝ))) := fun r => by
      simpa only [hVp] using (hγd q r).add_const _
    exact congrFun ((hsol _).eq_of_eq (fun _ => hKlip) h (s := 0) (by simp [γ, hΘ0])) τ
  have hstill : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → (∀ u ∈ Icc (0 : ℝ) 1, fderiv ℝ F (u, z) (1, 0) = 0) →
      ∀ τ ∈ Icc (0 : ℝ) 1, γ (0, z) τ = (τ, z) := fun z hz hu => by
    refine ODE_solution_unique (v := fun _ => V) (K := K₀.toNNReal) (fun _ => hKlip)
      (hγc _).continuousOn (fun r _ => (hγd _ r).hasDerivWithinAt)
      (continuous_id.prodMk continuous_const).continuousOn (fun r hr => ?_) (by simp [γ, hΘ0])
    refine (((hasDerivAt_id r).prodMk (hasDerivAt_const r z)).congr_deriv ?_).hasDerivWithinAt
    have hb : b (r, z.1) = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      exact ⟨abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩, by linarith⟩)
    have hs : Fs (r, z) = 0 := hu r (Ico_subset_Icc_self hr)
    simp [V, N, hb, hs, Prod.mk_zero_zero]
  -- the flow
  let T : C(ℝ × ℝ × (ℝ × ℝ), ℝ × ℝ) := ⟨fun q => (Θ (q.2.1 - q.1) (q.1, q.2.2)).2,
    (hΘ.continuous.comp ((continuous_snd.fst.sub continuous_fst).prodMk
      (continuous_fst.prodMk continuous_snd.snd))).snd⟩
  have hmove : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, ∀ z : ℝ × ℝ, |z.1| ≤ 1 →
      γ (s, z) (r - s) = (r, T (s, r, z)) := fun s hs r hr z hz =>
    Prod.ext ((hfst (s, z) hs hz _ ⟨by linarith [hs.2, hr.1], by linarith [hs.1, hr.2]⟩).trans
      (add_sub_cancel s r)) rfl
  refine ⟨T, fun s z => show (Θ (s - s) (s, z)).2 = z by rw [sub_self, hΘ0],
    fun s hs r hr z hz h0 => ⟨hin (s, z) hz _, ?_⟩, fun s r z hz => hedge (s, z) hz _,
    fun s hs r hr q z hz => ?_,
    fun s r z k => ?_, fun s hs r hr z hz hu => ?_⟩
  · rw [← hmove s hs r hr z hz]
    exact hlevel (s, z) hs hz h0 _ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · show (Θ (q - r) (r, T (s, r, z))).2 = (Θ (q - s) (s, z)).2
    rw [← hmove s hs r hr z hz, ← hΘadd]
    congr 2
    ring
  · have := congrArg Prod.snd (hshift (s, z) (r - s) k)
    simpa [γ, T] using this
  · have h1 : γ (s, z) (r - s) = γ (0, z) r := by
      rw [← hstill z hz hu s hs]
      simp only [γ, ← hΘadd, sub_add_cancel]
    rw [hmove s hs r hr z hz, hstill z hz hu r hr] at h1
    exact congrArg Prod.snd h1

namespace IsLevelFlow

variable {F : ℝ × (ℝ × ℝ) → ℝ} {T : C(ℝ × ℝ × (ℝ × ℝ), ℝ × ℝ)}

/-- **An arc is carried into the arc between the images of its ends.** -/
theorem exists_arc (hT : IsLevelFlow F T) {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (0 : ℝ) 1) (hreg : IsRegularLevel (fun z => F (r, z)) 0) {w : ℝ → ℝ × ℝ}
    (hw : IsBandArc (fun z => F (s, z)) 0 w) :
    ∃ w', IsBandArc (fun z => F (r, z)) 0 w' ∧ w' (-1) = T (s, r, w (-1)) ∧
      w' 1 = T (s, r, w 1) ∧ ∀ y ∈ Icc (-1 : ℝ) 1, T (s, r, w y) ∈ w' '' Icc (-1) 1 := by
  set S := (fun y => T (s, r, w y)) '' Icc (-1 : ℝ) 1
  have hS : IsPreconnected S := isPreconnected_Icc.image _ (T.continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk hw.smooth.continuous))).continuousOn
  have hsub : ∀ z ∈ S, |z.1| ≤ 1 ∧ F (r, z) = 0 := by
    rintro _ ⟨y, hy, rfl⟩
    exact hT.mem s hs r hr _ (hw.abs_fst_le hy) (hw.level y hy)
  have h1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have h2 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hne : T (s, r, w (-1)) ≠ T (s, r, w 1) := fun he => by
    have h := congrArg (fun z => T (r, s, z)) he
    simp only [hT.comp s hs r hr _ _ (hw.abs_fst_le h1), hT.comp s hs r hr _ _ (hw.abs_fst_le h2),
      hT.refl] at h
    have := (hw.injOn (-1) h1 1 h2 0 (by simpa [Prod.mk_zero_zero] using h)).1
    norm_num at this
  obtain ⟨w', hw', ha, hb⟩ := exists_isBandArc_of_isPreconnected hreg hS hsub
    (mem_image_of_mem _ h1) (mem_image_of_mem _ h2) (by rw [hT.edge _ _ _ hw.start]; exact hw.start)
    (by rw [hT.edge _ _ _ hw.finish]; exact hw.finish) hne
  exact ⟨w', hw', ha, hb, fun y hy => hw'.subset_image hreg hS hsub
    ⟨_, mem_image_of_mem _ h1, -1, h1, ha⟩ (mem_image_of_mem _ hy)⟩

end IsLevelFlow

/-- **An arc of a level persists in a family of regular levels.** -/
theorem exists_transport {F : ℝ × (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hper : ∀ s z, F (s, z + (0, 1)) = F (s, z))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, IsRegularLevel (fun z => F (s, z)) 0) {w : ℝ → ℝ × ℝ}
    (hw : IsBandArc (fun z => F (0, z)) 0 w) :
    ∃ α β : ℝ → ℝ, Continuous α ∧ Continuous β ∧ α 0 = (w (-1)).2 ∧ β 0 = (w 1).2 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ w', IsBandArc (fun z => F (s, z)) 0 w' ∧
        w' (-1) = ((w (-1)).1, α s) ∧ w' 1 = ((w 1).1, β s) := by
  obtain ⟨T, hT⟩ := exists_isLevelFlow hF hper hreg
  refine ⟨fun s => (T (0, s, w (-1))).2, fun s => (T (0, s, w 1)).2, by fun_prop, by fun_prop,
    by simp [hT.refl], by simp [hT.refl], fun s hs => ?_⟩
  obtain ⟨w', hw', h1, h2, -⟩ := hT.exists_arc (left_mem_Icc.2 zero_le_one) hs (hreg s hs) hw
  exact ⟨w', hw', h1.trans (Prod.ext (hT.edge _ _ _ hw.start) rfl),
    h2.trans (Prod.ext (hT.edge _ _ _ hw.finish) rfl)⟩

end Manifold3.SeifertIsotopy.Thin
