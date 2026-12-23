import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Push

/-!
# Crossings of the fibres made flat

A curve which crosses the fibres at the two vertices of a circle band is moved along the fibres
until it follows the circle next to them.

## Main results

* `Canon.Necklace.IsCircleBand.exists_reaches_flat`: the flattened curve.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {n : ℕ} {N : Necklace F n}

/-- A curve crossing the fibres at turn zero and one half is carried along the fibres to one which
follows the circle there, keeping the turns of its points, by an isotopy fixing any set of points
of the other circles which avoids a fibre crossed off the circle. -/
theorem IsCircleBand.exists_reaches_flat {e : ℝ × ℝ → F} {i : ZMod n} (he : N.IsCircleBand e i)
    {P : Set F} (hP : P ⊆ ⋃ k ∈ ({i}ᶜ : Set (ZMod n)), N.core k)
    {γ : SimpleClosedCurve (𝓡 2) F} {τ : Bool → ℝ} {c : Bool → ℝ → ℝ × ℝ}
    (hc : ∀ b, ContinuousAt (c b) (τ b)) (hev : ∀ b, ∀ᶠ s in 𝓝 (τ b), γ s = e (c b s))
    (h1 : ∀ b, (c b (τ b)).1 = bif b then 1 / 2 else 0)
    (hd : ∀ b, deriv (fun s => (c b s).1) (τ b) ≠ 0)
    (hfix : ∀ b, (c b (τ b)).2 ≠ 0 → ∀ y, e (bif b then 1 / 2 else 0, y) ∉ P) :
    ∃ δ : SimpleClosedCurve (𝓡 2) F, Reaches P γ δ ∧
      (∀ b, δ (τ b) = e (bif b then 1 / 2 else 0, 0)) ∧
      (∀ b, ∀ᶠ s in 𝓝 (τ b), δ s ∈ range fun x => e (x, 0)) ∧
      ∀ s a b, γ s ∈ e '' (Ioo a b ×ˢ univ) → δ s ∈ e '' (Ioo a b ×ˢ univ) := by
  have hband := he.isAnnularBand
  set half : Bool → ℝ := fun b => bif b then 1 / 2 else 0
  -- the curve as a graph at each fibre
  have hgerm : ∀ b, ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ p (half b) = (c b (τ b)).2 ∧
      ∀ᶠ s in 𝓝 (τ b), p (c b s).1 = (c b s).2 := fun b => by
    obtain ⟨W, hW, htW, hcW, -⟩ :=
      hband.exists_contDiffOn_coord γ.contMDiff_toFun (hc b) (hev b)
    obtain ⟨r, V, hV, htV, hr, hrt, hrl, -⟩ := exists_contDiffOn_inverse_germ hW hcW.fst htW (hd b)
    obtain ⟨p, hp, hpr⟩ := exists_contDiff_germ (f := fun x => (c b (r x)).2)
      (hr.continuousOn.isOpen_inter_preimage hV hW)
      (hcW.snd.comp (hr.mono inter_subset_left) fun x hx => hx.2)
      (c := (c b (τ b)).1) ⟨htV, show r (c b (τ b)).1 ∈ W by rw [hrt]; exact htW⟩
    refine ⟨p, hp, ?_, ?_⟩
    · show p (bif b then 1 / 2 else 0) = _
      rw [← h1 b, hpr.self_of_nhds]
      exact congrArg (fun s => (c b s).2) hrt
    · filter_upwards [hrl, (hc b).fst.eventually hpr] with s hs hs'
      rw [hs', hs]
  choose p hp hpv hpc using hgerm
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  have hA : ∀ b, ∃ A : ℝ → ℝ, ContDiff ℝ ∞ A ∧ Periodic A 1 ∧
      (∀ x, |x - half b| < 1 / 2 → A x = χ (x - half b) * p b (x - half b + half b)) ∧
      ∀ x, A x ≠ 0 → ∃ m : ℤ, |x - m - half b| < 1 / 8 ∧
        A x = χ (x - m - half b) * p b (x - m - half b + half b) := fun b =>
    exists_periodic_of_support (f := fun r => χ r * p b (r + half b))
      (χ.contDiff.mul ((hp b).comp (contDiff_id.add contDiff_const))) (by norm_num)
      (fun r hr => by
        simp [χ.zero_of_le_dist (x := r) (by rwa [Real.dist_eq, sub_zero])]) (half b)
  choose A hAs hAp hAv hAsupp using hA
  set h : ℝ → ℝ := fun x => A false x + A true x with hh
  have hhs : ContDiff ℝ ∞ h := (hAs false).add (hAs true)
  have hhp : Periodic h 1 := fun x => by simp [hh, hAp false x, hAp true x]
  have hoth : ∀ b x, |x - half b| < 1 / 8 → A (!b) x = 0 := fun b x hx => by
    by_contra hne
    obtain ⟨m, hm, -⟩ := hAsupp (!b) x hne
    obtain ⟨l1, l2⟩ := abs_lt.1 hx
    obtain ⟨l3, l4⟩ := abs_lt.1 hm
    cases b <;> simp only [half, Bool.not_false, Bool.not_true, cond_true, cond_false]
      at l1 l2 l3 l4
    · have u1 : (m : ℝ) < 0 := by linarith
      have u2 : (-1 : ℝ) < m := by linarith
      norm_cast at u1 u2
      omega
    · have u1 : (m : ℝ) < 1 := by linarith
      have u2 : (0 : ℝ) < m := by linarith
      norm_cast at u1 u2
      omega
  have hnear : ∀ b x, |x - half b| ≤ 1 / 16 → h x = p b x := fun b x hx => by
    have e1 : A b x = p b x := by
      rw [hAv b x (hx.trans_lt (by norm_num)), χ.one_of_mem_closedBall (by
        rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero]), one_mul, sub_add_cancel]
    have e2 := hoth b x (hx.trans_lt (by norm_num))
    cases b <;> simp only [hh, Bool.not_false, Bool.not_true] at e1 e2 ⊢ <;> simp [e1, e2]
  obtain ⟨H, hH⟩ := exists_bound_of_periodic hhs.continuous hhp
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  let β₀ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβs : ContDiff ℝ ∞ β₀ := β₀.contDiff
  obtain ⟨C, hC⟩ := (hβs.continuous_deriv (by simp)).bounded_above_of_compact_support
    β₀.hasCompactSupport.deriv
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set R : ℝ := H * C + |(c false (τ false)).2| + |(c true (τ true)).2| + 1 with hR
  have hR0 : 0 < R := by positivity
  set w : ℝ × ℝ → ℝ := fun q => -h q.1 * β₀ (q.2 / R) with hw
  obtain ⟨g, hge, -, hgP⟩ := hband.exists_isotopy_displace (w := w)
    ((hhs.comp contDiff_fst).neg.mul (hβs.comp (contDiff_snd.div_const R)))
    (fun q => by simp [hw, hhp q.1]) (r := 2 * R) (fun q hq => by
      simp [hw, β₀.zero_of_le_dist (x := q.2 / R) (by
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hR0, le_div_iff₀ hR0]
        exact hq)]) (0, 1) fun q => by
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => β₀ (q.2 / R))
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv β₀ (q.2 / R) * (1 / R))).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      HasFDerivAt.comp (g := fun y : ℝ => β₀ (y / R)) q
        (HasDerivAt.hasFDerivAt (show HasDerivAt (fun y : ℝ => β₀ (y / R)) _ q.2 from
          HasDerivAt.comp (h₂ := β₀) (h := fun y : ℝ => y / R) q.2
            (hβs.differentiable (by simp) (q.2 / R)).hasDerivAt
            ((hasDerivAt_id q.2).div_const R))) hasFDerivAt_snd
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => -h q.1)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-deriv h q.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
      HasFDerivAt.comp (g := fun x : ℝ => -h x) q
        (hhs.differentiable (by simp) q.1).hasDerivAt.neg.hasFDerivAt hasFDerivAt_fst
    rw [show w = (fun q : ℝ × ℝ => -h q.1) * fun q => β₀ (q.2 / R) from rfl, (h1.mul h2).fderiv]
    have hb : |h q.1 * (deriv β₀ (q.2 / R) * (1 / R))| < 1 := by
      rw [abs_mul, abs_mul, abs_of_pos (show 0 < 1 / R by positivity)]
      calc |h q.1| * (|deriv β₀ (q.2 / R)| * (1 / R)) ≤ H * (C * (1 / R)) :=
            mul_le_mul (hH _) (mul_le_mul_of_nonneg_right (hC _) (by positivity)) (by positivity)
              hH0
        _ < 1 := by
          rw [← mul_assoc, mul_one_div, div_lt_one hR0, hR]
          linarith [abs_nonneg (c false (τ false)).2, abs_nonneg (c true (τ true)).2]
    simpa using show 0 < 1 + -(h q.1 * (deriv β₀ (q.2 / R) * (1 / R))) by
      linarith [(abs_lt.1 hb).2]
  have hiso : IsSmoothlyIsotopicToId (𝓡 2) P g := hgP P fun q hq => by
    by_contra hne
    have hh0 : h q.1 ≠ 0 := neg_ne_zero.1 (left_ne_zero_of_mul hne)
    obtain ⟨k, hk, hkm⟩ := mem_iUnion₂.1 (hP hq)
    have hs := he.sin_eq_zero_of_mem_core (x := q.1) (y := q.2) hkm hk
    obtain ⟨b, m, hm⟩ : ∃ b, ∃ m : ℤ, q.1 = half b + m := by
      obtain ⟨m, hm | hm⟩ := sin_two_pi_mul_eq_zero_iff.1 hs
      exacts [⟨false, m, by simpa [half] using hm⟩, ⟨true, m, hm⟩]
    have hval : h q.1 = (c b (τ b)).2 := by
      rw [hm, show h (half b + m) = h (half b) by simpa using hhp.int_mul m (half b),
        hnear b _ (by rw [sub_self, abs_zero]; norm_num), hpv]
    refine hfix b (hval ▸ hh0) q.2 ?_
    show e (half b, q.2) ∈ P
    rwa [← hband.apply_add_int (half b) q.2 m, ← hm]
  obtain ⟨δ, hδ, hδs⟩ := exists_reaches γ hiso
  have hflat : ∀ b, ∀ᶠ s in 𝓝 (τ b), δ s = e ((c b s).1, 0) := fun b => by
    have hy : ∀ᶠ s in 𝓝 (τ b), |(c b s).2| ≤ R ∧ |(c b s).1 - half b| ≤ 1 / 16 := by
      have hy0 : |(c b (τ b)).2| < R := by
        cases b <;> rw [hR] <;>
          linarith [mul_nonneg hH0 hC0, abs_nonneg (c false (τ false)).2,
            abs_nonneg (c true (τ true)).2]
      have hx0 : |(c b (τ b)).1 - half b| < 1 / 16 := by rw [h1 b]; norm_num [half]
      filter_upwards [(hc b).snd.abs.eventually (gt_mem_nhds hy0),
        ((hc b).fst.sub continuousAt_const).abs.eventually (gt_mem_nhds hx0)] with s ha hb
      exact ⟨le_of_lt ha, le_of_lt hb⟩
    filter_upwards [hev b, hy, hpc b] with s hs ⟨hsR, hsx⟩ hsp
    rw [hδs, hs, hge]
    congr 1
    have hb1 : β₀ ((c b s).2 / R) = 1 := β₀.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hR0,
        div_le_one hR0]
      exact hsR)
    ext <;> simp [hw, hb1, hnear b _ hsx, hsp]
  refine ⟨δ, hδ, fun b => ?_, fun b => (hflat b).mono fun s hs => ⟨_, hs.symm⟩,
    fun s a b hmem => ?_⟩
  · rw [(hflat b).self_of_nhds, h1]
  · obtain ⟨q, hq, hqs⟩ := hmem
    refine ⟨q + w q • ((0 : ℝ), (1 : ℝ)), ⟨by simpa using hq.1, trivial⟩, ?_⟩
    rw [hδs, ← hqs, hge]

end Canon.Necklace

end
