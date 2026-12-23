/-
The cross propagator extends continuously to pairs at the seam and to radius zero.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.EdgeLimit
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.CompositeDensity
import Mathlib.Topology.ExtendFrom

/-!
# The cross propagator at the seam

Two polar boundary kernels over a common seam point, integrated over it, give a form in the polar
coordinates of the pair which has a limit at every pair of unit size with heights down to zero and
radius down to zero.  Far from the points under the pair this is dominated convergence, near them
the limit of a kernel against a Lipschitz factor.  By compactness the form is bounded and
uniformly continuous: in particular it tends uniformly to its value at radius zero.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.exists_tendsto_integral_crossDensity`: the limit.
* `QuantisationTheory.BVBFV.CrossPropagator.exists_crossPropagator_modulus`: bound and modulus.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Metric Set Function Filter
open scoped Topology NNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n : ℕ}

/-- The pairs with both points off the seam. -/
def crossOpenDomain (ε : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (B : ℝ) :
    Set (PairVector n × (Fin n → PairVector n)) :=
  crossDomain ε z₀ B ∩ {x | 0 < x.1.2.2.1 0 ∧ 0 < x.1.2.2.2 0}

/-- Pairs off the seam are dense. -/
theorem subset_closure_crossOpenDomain (ε : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (B : ℝ) :
    crossDomain ε z₀ B ⊆ closure (crossOpenDomain ε z₀ B) := by
  rintro ⟨⟨ρ, b, v, w⟩, u⟩ ⟨h1, h2, ⟨hv, hw⟩, ⟨h4, h5⟩, h6, h7⟩
  set lift : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun v δ =>
    max (v 0) δ • normalVector + seamInclusion (horizontal v)
  have hl : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), 0 ≤ v 0 →
      Tendsto (lift v) (𝓝[>] 0) (𝓝 v) := fun v hv => by
    have : Continuous (lift v) :=
      ((continuous_const.max continuous_id).smul continuous_const).add continuous_const
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [show lift v 0 = v by simp [lift, max_eq_left hv, ← eq_height_add_horizontal]] at this
  have hcomp : ∀ (v : EuclideanSpace ℝ (Fin (n + 1))) δ,
      lift v δ 0 = max (v 0) δ ∧ horizontal (lift v δ) = horizontal v := fun v δ =>
    ⟨by simp [lift], by ext i; simp [lift]⟩
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
    (f := fun δ => ((ρ, (b, (lift v δ, lift w δ))), u))
    ((tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      ((hl v hv.1).prodMk_nhds (hl w hw.1)))).prodMk_nhds tendsto_const_nhds) ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with δ hδ
  obtain ⟨e1, e2⟩ := hcomp v δ
  obtain ⟨e3, e4⟩ := hcomp w δ
  have hh : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 2 → max x δ ∈ Icc (0 : ℝ) 2 := fun hx =>
    ⟨hx.1.trans (le_max_left _ _), max_le hx.2 hδ.2⟩
  refine ⟨⟨h1, h2, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, h7⟩, ?_, ?_⟩
  · simpa [e1] using hh hv
  · simpa [e3] using hh hw
  · simpa [e2] using h4
  · simpa [e4] using h5
  · refine h6.trans ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_height_horizontal,
      norm_sq_height_horizontal (lift v δ - mirror (lift w δ))]
    refine add_le_add (pow_le_pow_left₀ ?_ ?_ 2) (le_of_eq ?_)
    · simp; linarith [hv.1, hw.1]
    · simp [e1, e3]
      linarith [le_max_left (v 0) δ, le_max_left (w 0) δ]
    · congr 2
      ext i
      simp [lift]
  · show 0 < lift v δ 0
    rw [e1]; exact hδ.1.trans_le (le_max_right _ _)
  · show 0 < lift w δ 0
    rw [e3]; exact hδ.1.trans_le (le_max_right _ _)

/-- The pairs form a compact set. -/
theorem isCompact_crossDomain (ε : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) (B : ℝ) :
    IsCompact (crossDomain ε z₀ B) := by
  set K := closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 3
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := ε / 8)).prod ((isCompact_closedBall z₀ (ε / 4)).prod
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 3).prod
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 3))) |>.prod
      (isCompact_univ_pi fun _ => isCompact_closedBall (0 : PairVector n) B)).of_isClosed_subset
    ?_ fun x hx => ?_
  · have hc : ∀ i, Continuous fun v : EuclideanSpace ℝ (Fin (n + 1)) => v i :=
      fun i => PiLp.continuous_apply 2 _ i
    simp only [crossDomain, mem_Icc, mem_closedBall, ofPred_and, ofPred_forall]
    repeat' apply IsClosed.inter
    all_goals first
      | exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
      | exact isClosed_le (by fun_prop) (by fun_prop)
  · obtain ⟨h1, h2, ⟨h3, h4⟩, ⟨h5, h6⟩, -, h7⟩ := hx
    exact ⟨⟨h1, h2, mem_closedBall_zero_iff.2 (norm_le_three h3 h5),
      mem_closedBall_zero_iff.2 (norm_le_three h4 h6)⟩,
      fun i _ => mem_closedBall_zero_iff.2 (h7 i)⟩

/-- A seam point near a pair gives coordinates of the kernels. -/
theorem kernelPoint_mem_of_le {ε : ℝ} (hε : 0 ≤ ε) {z₀ : EuclideanSpace ℝ (Fin n)} {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 (ε / 8)) {b : EuclideanSpace ℝ (Fin n)} (hb : b ∈ closedBall z₀ (ε / 4))
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv0 : 0 ≤ v 0) (hv : ‖v‖ ≤ 3)
    {α : EuclideanSpace ℝ (Fin n)} (hα : ‖α‖ ≤ 3) (hne : seamDifference v α ≠ 0) :
    kernelPoint ρ b v α ∈ polarDomain ε z₀ := by
  refine ⟨⟨mul_nonneg hρ.1 (norm_nonneg _), ?_⟩, ?_, by simp [kernelPoint, norm_smul, hne], ?_⟩
  · have h2 := norm_sub_le v (seamInclusion α)
    rw [norm_seamInclusion] at h2
    calc ρ * ‖seamDifference v α‖ ≤ ε / 8 * 6 :=
          mul_le_mul hρ.2 (h2.trans (by linarith)) (norm_nonneg _) (by linarith)
      _ ≤ ε := by linarith
  · rw [mem_closedBall, dist_eq_norm] at hb ⊢
    simp only [kernelPoint]
    rw [show b + ρ • α - z₀ = (b - z₀) + ρ • α by abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hρ.1]
    nlinarith [mul_le_mul hρ.2 hα (norm_nonneg _) (by linarith)]
  · simpa [kernelPoint, seamDifference] using mul_nonneg (inv_nonneg.2 (norm_nonneg _)) hv0

/-- The first point is no larger. -/
theorem norm_firstPoint_le (q : PairVector n × EuclideanSpace ℝ (Fin n)) :
    ‖firstPoint q‖ ≤ ‖q‖ := by
  simp only [firstPoint_apply, Prod.norm_def]
  exact max_le_max (max_le_max le_rfl (max_le_max le_rfl (le_max_left _ _))) le_rfl

/-- The second point is no larger. -/
theorem norm_secondPoint_le (q : PairVector n × EuclideanSpace ℝ (Fin n)) :
    ‖secondPoint q‖ ≤ ‖q‖ := by
  simp only [secondPoint_apply, Prod.norm_def]
  exact max_le_max (max_le_max le_rfl (max_le_max le_rfl (le_max_right _ _))) le_rfl

/-- The motions of a term are bounded. -/
theorem norm_termMotion_le
    {π : PairVector n × EuclideanSpace ℝ (Fin n) →L[ℝ] PolarVector n × EuclideanSpace ℝ (Fin n)}
    (hπ : ∀ q, ‖π q‖ ≤ ‖q‖) {u : Fin n → PairVector n} {B : ℝ} (hu : ∀ i, ‖u i‖ ≤ B)
    (e : Fin n → Fin (n + n)) (i : Fin n) : ‖termMotion π u e i‖ ≤ max B 1 := by
  refine (hπ _).trans ?_
  generalize e i = j
  induction j using Fin.addCases with
  | left j =>
    rw [pairFrame, Fin.append_left]
    simpa [Prod.norm_def] using (hu j).trans (le_max_left B 1)
  | right j =>
    rw [pairFrame, Fin.append_right]
    simp [Prod.norm_def, seamFrame]

/-- The motions of a term follow those of the pair. -/
theorem tendsto_termMotion {T : Type*} {F : Filter T}
    (π : PairVector n × EuclideanSpace ℝ (Fin n) →L[ℝ] PolarVector n × EuclideanSpace ℝ (Fin n))
    {u : T → Fin n → PairVector n} {u₀ : Fin n → PairVector n} (hu : Tendsto u F (𝓝 u₀))
    (e : Fin n → Fin (n + n)) :
    Tendsto (fun t => termMotion π (u t) e) F (𝓝 (termMotion π u₀ e)) :=
  tendsto_pi_nhds.2 fun i => by
    refine (π.continuous.tendsto _).comp ?_
    generalize e i = j
    induction j using Fin.addCases with
    | left j =>
      simp only [pairFrame, Fin.append_left]
      exact (tendsto_pi_nhds.1 hu j).prodMk_nhds tendsto_const_nhds
    | right j =>
      simp only [pairFrame, Fin.append_right]
      exact tendsto_const_nhds

variable {Φ Ψ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ} {ε : ℝ}
  {z₀ : EuclideanSpace ℝ (Fin n)} {L L' : ℝ} {χ : EuclideanSpace ℝ (Fin n) → ℝ}

section

variable (hΦ : IsPolarKernel Φ ε z₀ L) (hΨ : IsPolarKernel Ψ ε z₀ L')
include hΦ hΨ

/-- The product is continuous in the seam point. -/
theorem continuousOn_crossProduct (p : PairVector n) (u : Fin n → PairVector n)
    {s : Set (EuclideanSpace ℝ (Fin n))}
    (hv : ∀ α ∈ s, seamDifference p.2.2.1 α ≠ 0 ∧
      kernelPoint p.1 p.2.1 p.2.2.1 α ∈ polarDomain ε z₀)
    (hw : ∀ α ∈ s, seamDifference p.2.2.2 α ≠ 0 ∧
      kernelPoint p.1 p.2.1 p.2.2.2 α ∈ polarDomain ε z₀) :
    ContinuousOn (fun α => crossProduct Φ Ψ p α u) s := by
  simp only [crossProduct_apply]
  exact continuousOn_const.mul (continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
    ((continuousOn_kernelValue hΦ _ _ _ hv _).mul (continuousOn_kernelValue hΨ _ _ _ hw _)))

/-- The product follows the pair. -/
theorem tendsto_crossProduct {T : Type*} {F : Filter T} [F.NeBot]
    {x : T → PairVector n × (Fin n → PairVector n)} {x₀ : PairVector n × (Fin n → PairVector n)}
    (hx : Tendsto x F (𝓝 x₀)) (α : EuclideanSpace ℝ (Fin n))
    (hv : seamDifference x₀.1.2.2.1 α ≠ 0) (hw : seamDifference x₀.1.2.2.2 α ≠ 0)
    (hdom : ∀ᶠ t in F, kernelPoint (x t).1.1 (x t).1.2.1 (x t).1.2.2.1 α ∈ polarDomain ε z₀ ∧
      kernelPoint (x t).1.1 (x t).1.2.1 (x t).1.2.2.2 α ∈ polarDomain ε z₀) :
    Tendsto (fun t => crossProduct Φ Ψ (x t).1 α (x t).2) F
      (𝓝 (crossProduct Φ Ψ x₀.1 α x₀.2)) := by
  simp only [crossProduct_apply]
  have hρ : Tendsto (fun t => (x t).1.1) F (𝓝 x₀.1.1) := hx.fst_nhds.fst_nhds
  have hb : Tendsto (fun t => (x t).1.2.1) F (𝓝 x₀.1.2.1) := hx.fst_nhds.snd_nhds.fst_nhds
  have hV : Tendsto (fun t => (x t).1.2.2.1) F (𝓝 x₀.1.2.2.1) :=
    hx.fst_nhds.snd_nhds.snd_nhds.fst_nhds
  have hW : Tendsto (fun t => (x t).1.2.2.2) F (𝓝 x₀.1.2.2.2) :=
    hx.fst_nhds.snd_nhds.snd_nhds.snd_nhds
  have hu : Tendsto (fun t => (x t).2) F (𝓝 x₀.2) := hx.snd_nhds
  exact (tendsto_finsetSum _ fun σ _ => ((tendsto_kernelValue hΦ hρ hb hV tendsto_const_nhds
    (tendsto_termMotion _ hu _) hv (hdom.mono fun t h => h.1)).mul
    (tendsto_kernelValue hΨ hρ hb hW tendsto_const_nhds (tendsto_termMotion _ hu _) hw
      (hdom.mono fun t h => h.2))).const_mul _).const_mul _

end

/-- A cut-off of the seam is bounded. -/
theorem exists_abs_cutoff_le {Kχ : ℝ≥0} (hχ : LipschitzWith Kχ χ)
    (hχs : ∀ z, z ∉ closedBall z₀ (ε / 4) → χ z = 0) : ∃ M, 0 ≤ M ∧ ∀ z, |χ z| ≤ M := by
  obtain ⟨M, hM⟩ := hχ.continuous.bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_closedBall z₀ (ε / 4)) hχs)
  exact ⟨M, (norm_nonneg _).trans (hM 0), fun z => (Real.norm_eq_abs _).symm.le.trans (hM z)⟩

/-- The integrand far from both singular points is dominated. -/
theorem exists_crossDensity_le (hΦ : IsPolarKernel Φ ε z₀ L) (hΨ : IsPolarKernel Ψ ε z₀ L')
    (hε : 0 ≤ ε) {Kχ : ℝ≥0} (hχ : LipschitzWith Kχ χ)
    (hχs : ∀ z, z ∉ closedBall z₀ (ε / 4) → χ z = 0) {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ crossDomain ε z₀ B, ∀ α : EuclideanSpace ℝ (Fin n),
      c ≤ ‖seamDifference x.1.2.2.1 α‖ → c ≤ ‖seamDifference x.1.2.2.2 α‖ →
        |crossDensity χ Φ Ψ x.1 x.2 α| ≤ C * seamKernel 1 α ∧
          |crossDensity χ Φ Ψ x.1 x.2 α| ≤ |χ (x.1.2.1 + x.1.1 • α)| * (C * seamKernel 1 α) := by
  obtain ⟨C, hC, hle⟩ := exists_crossProduct_le hΦ hΨ hε hB hc
  obtain ⟨M, hM, hχM⟩ := exists_abs_cutoff_le hχ hχs
  refine ⟨(M + 1) * C, by positivity, fun x hx α h1 h2 => ?_⟩
  have hk := (seamKernel_pos one_pos α).le
  by_cases hz : x.1.2.1 + x.1.1 • α ∈ closedBall z₀ (ε / 4)
  · have := hle x hx α hz h1 h2
    rw [crossDensity, abs_mul]
    refine ⟨(mul_le_mul (hχM _) this (abs_nonneg _) hM).trans ?_,
      mul_le_mul_of_nonneg_left (this.trans ?_) (abs_nonneg _)⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hC) hk
    · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC (by linarith)) hk
  · simp only [crossDensity, hχs _ hz, zero_mul, abs_zero]
    exact ⟨by positivity, le_rfl⟩

/-- The integrand off the seam is measurable. -/
theorem aestronglyMeasurable_crossDensity (hΦ : IsPolarKernel Φ ε z₀ L)
    (hΨ : IsPolarKernel Ψ ε z₀ L') (hε : 0 ≤ ε) {Kχ : ℝ≥0} (hχ : LipschitzWith Kχ χ)
    (hχs : ∀ z, z ∉ closedBall z₀ (ε / 4) → χ z = 0) {B : ℝ}
    {x : PairVector n × (Fin n → PairVector n)} (hx : x ∈ crossOpenDomain ε z₀ B) :
    AEStronglyMeasurable (crossDensity χ Φ Ψ x.1 x.2) volume := by
  obtain ⟨⟨hρ, hb, ⟨hv, hw⟩, ⟨hv', hw'⟩, -, -⟩, hv0, hw0⟩ := hx
  set s := {α : EuclideanSpace ℝ (Fin n) | x.1.2.1 + x.1.1 • α ∈ closedBall z₀ (ε / 4)}
  have hs : IsClosed s :=
    isClosed_closedBall.preimage (continuous_const.add (continuous_id.const_smul x.1.1))
  have hne : ∀ {v : EuclideanSpace ℝ (Fin (n + 1))}, 0 < v 0 →
      ∀ α, seamDifference v α ≠ 0 := fun {v} hv α h0 => by
    have := congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y 0) h0
    simp [seamDifference] at this
    linarith
  have hcont : ContinuousOn (crossDensity χ Φ Ψ x.1 x.2) s :=
    (hχ.continuous.comp (continuous_const.add (continuous_id.const_smul x.1.1))).continuousOn.mul
      (continuousOn_crossProduct hΦ hΨ x.1 x.2
        (fun α hα => ⟨hne hv0 α,
          kernelPoint_mem hε hρ hb hv.1 (norm_le_three hv hv') hα (hne hv0 α)⟩)
        fun α hα => ⟨hne hw0 α,
          kernelPoint_mem hε hρ hb hw.1 (norm_le_three hw hw') hα (hne hw0 α)⟩)
  have heq : s.indicator (crossDensity χ Φ Ψ x.1 x.2) = crossDensity χ Φ Ψ x.1 x.2 :=
    indicator_eq_self.2 fun α hα => by
      by_contra h
      exact hα (by simp [crossDensity, hχs _ h])
  rw [← heq, aestronglyMeasurable_indicator_iff hs.measurableSet]
  exact hcont.aestronglyMeasurable hs.measurableSet

variable {T : Type*} {F : Filter T} [F.NeBot] [F.IsCountablyGenerated]

/-- **The part near a point on the seam has a limit.** -/
theorem exists_tendsto_integral_zone (hΦ : IsPolarKernel Φ ε z₀ L)
    (hΨ : IsPolarKernel Ψ ε z₀ L') (hn : 0 < n) (hε : 0 ≤ ε) {Kχ : ℝ≥0}
    (hχ : LipschitzWith Kχ χ) (hχs : ∀ z, z ∉ closedBall z₀ (ε / 4) → χ z = 0) {B : ℝ} (hB : 0 ≤ B)
    {ρ : T → ℝ} {b : T → EuclideanSpace ℝ (Fin n)} {v w : T → EuclideanSpace ℝ (Fin (n + 1))}
    {q q' : T → Fin n → PolarVector n × EuclideanSpace ℝ (Fin n)} {ρ₀ : ℝ}
    {b₀ : EuclideanSpace ℝ (Fin n)} {v₀ w₀ : EuclideanSpace ℝ (Fin (n + 1))}
    {q₀ q₀' : Fin n → PolarVector n × EuclideanSpace ℝ (Fin n)} (hρ : Tendsto ρ F (𝓝 ρ₀))
    (hb : Tendsto b F (𝓝 b₀)) (hv : Tendsto v F (𝓝 v₀)) (hw : Tendsto w F (𝓝 w₀))
    (hq : Tendsto q F (𝓝 q₀)) (hq' : Tendsto q' F (𝓝 q₀'))
    (hx : ∀ᶠ t in F, ρ t ∈ Icc 0 (ε / 8) ∧ b t ∈ closedBall z₀ (ε / 4) ∧
      (v t 0 ∈ Ioc (0 : ℝ) 2 ∧ w t 0 ∈ Ioc (0 : ℝ) 2) ∧
      (‖horizontal (v t)‖ ≤ 2 ∧ ‖horizontal (w t)‖ ≤ 2) ∧ ∀ i, ‖q' t i‖ ≤ B)
    (hv₀ : v₀ 0 = 0) (hsep : 1 ≤ ‖seamDifference w₀ (horizontal v₀)‖) :
    ∃ y, Tendsto (fun t => ∫ α, radialCutoff (1 / 8) (α - horizontal (v t)) *
      (χ (b t + ρ t • α) * (kernelValue Φ (ρ t) (b t) (v t) α (q t) *
        kernelValue Ψ (ρ t) (b t) (w t) α (q' t)))) F (𝓝 y) := by
  obtain ⟨M, hM, hχM⟩ := exists_abs_cutoff_le hχ hχs
  obtain ⟨K, hK, hlip⟩ := exists_kernelValue_lipschitz hΨ hε hB (c := 1 / 4) (by norm_num)
  have hhor : Tendsto (fun t => horizontal (v t)) F (𝓝 (horizontal v₀)) :=
    (horizontal.continuous.tendsto _).comp hv
  have hnear : ∀ᶠ t in F, ∀ a : EuclideanSpace ℝ (Fin n), ‖a‖ ≤ 2 * (1 / 8) →
      ‖horizontal (v t) + a‖ ≤ 3 ∧ 1 / 4 ≤ ‖seamDifference (w t) (horizontal (v t) + a)‖ := by
    have hd : Tendsto (fun t => ‖seamDifference (w t) (horizontal (v t))‖) F
        (𝓝 ‖seamDifference w₀ (horizontal v₀)‖) :=
      (hw.sub ((seamInclusion.continuous.tendsto _).comp hhor)).norm
    filter_upwards [hx, hd.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < _ by linarith))] with t ht
      (hd' : 1 / 2 < ‖seamDifference (w t) (horizontal (v t))‖) a ha
    refine ⟨(norm_add_le _ _).trans (by linarith [ht.2.2.2.1.1]), ?_⟩
    have h1 : seamDifference (w t) (horizontal (v t) + a) =
        seamDifference (w t) (horizontal (v t)) - seamInclusion a := by
      simp [seamDifference, sub_sub]
    rw [h1]
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_seamInclusion]
    linarith
  have hne : ∀ {x : EuclideanSpace ℝ (Fin (n + 1))}, 0 < x 0 → ∀ α, seamDifference x α ≠ 0 :=
    fun {x} hx α h0 => by
      have := congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y 0) h0
      simp [seamDifference] at this
      linarith
  set Q : T → EuclideanSpace ℝ (Fin n) → ℝ := fun t a =>
    χ (b t + ρ t • (horizontal (v t) + a)) *
      kernelValue Ψ (ρ t) (b t) (w t) (horizontal (v t) + a) (q' t)
  set Q₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun a =>
    χ (b₀ + ρ₀ • (horizontal v₀ + a)) * kernelValue Ψ ρ₀ b₀ w₀ (horizontal v₀ + a) q₀'
  obtain ⟨y, hy⟩ := exists_tendsto_integral_near hΦ hn hε (δ := 1 / 8) (by norm_num)
    (K := M * K + (Kχ * (ε / 8)) * K) (Q := Q) (Q₀ := Q₀) hρ hb hv hq hv₀
    (hx.mono fun t ht => ht.2.2.1.1.1)
    (by
      filter_upwards [hx] with t ⟨hρt, hbt, _, ⟨hvh, _⟩, _⟩
      rw [mem_closedBall, dist_eq_norm] at hbt ⊢
      rw [show b t + ρ t • horizontal (v t) - z₀ = (b t - z₀) + ρ t • horizontal (v t) by abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hρt.1]
      nlinarith [mul_le_mul hρt.2 hvh (norm_nonneg _) (by linarith)])
    (by
      filter_upwards [hx, hnear] with t ⟨hρt, hbt, ⟨hv0, _⟩, ⟨hvh, _⟩, _⟩ hn'
      exact ⟨hρt.1, fun a ha => kernelPoint_mem_of_le hε hρt hbt hv0.1.le
        (norm_le_three ⟨hv0.1.le, hv0.2⟩ hvh) (hn' a ha).1 (hne hv0.1 _)⟩)
    (fun a ha => by
      have hα : Tendsto (fun t => horizontal (v t) + a) F (𝓝 (horizontal v₀ + a)) :=
        hhor.add_const a
      refine ((hχ.continuous.tendsto _).comp (hb.add (hρ.smul hα))).mul
        (tendsto_kernelValue hΨ hρ hb hw hα hq' ?_ ?_)
      · intro h0
        have h1 : seamDifference w₀ (horizontal v₀) = seamInclusion a := by
          rw [← sub_eq_zero]
          simpa [seamDifference, sub_sub] using h0
        rw [h1, norm_seamInclusion] at hsep
        linarith
      · filter_upwards [hx, hnear] with t ⟨hρt, hbt, ⟨_, hw0⟩, ⟨_, hwh⟩, _⟩ hn'
        exact kernelPoint_mem_of_le hε hρt hbt hw0.1.le (norm_le_three ⟨hw0.1.le, hw0.2⟩ hwh)
          (hn' a ha).1 (hne hw0.1 _))
    (by
      filter_upwards [hx, hnear] with t ⟨hρt, hbt, ⟨_, hw0⟩, ⟨_, hwh⟩, hqt⟩ hn' a a' ha ha'
      have hw3 := norm_le_three (v := w t) ⟨hw0.1.le, hw0.2⟩ hwh
      obtain ⟨hk, hkd⟩ := hlip (ρ t) (b t) (w t) (q' t) ⟨hρt.1, hρt.2.trans (by linarith)⟩ hw3 hqt
        (horizontal (v t) + a) (horizontal (v t) + a') ((hn' a ha).1.trans (by norm_num))
        ((hn' a' ha').1.trans (by norm_num)) (hn' a ha).2 (hn' a' ha').2
        (kernelPoint_mem_of_le hε hρt hbt hw0.1.le hw3 (hn' a ha).1 (hne hw0.1 _))
        (kernelPoint_mem_of_le hε hρt hbt hw0.1.le hw3 (hn' a' ha').1 (hne hw0.1 _))
      have hk' := hlip (ρ t) (b t) (w t) (q' t) ⟨hρt.1, hρt.2.trans (by linarith)⟩ hw3 hqt
        (horizontal (v t) + a') (horizontal (v t) + a') ((hn' a' ha').1.trans (by norm_num))
        ((hn' a' ha').1.trans (by norm_num)) (hn' a' ha').2 (hn' a' ha').2
        (kernelPoint_mem_of_le hε hρt hbt hw0.1.le hw3 (hn' a' ha').1 (hne hw0.1 _))
        (kernelPoint_mem_of_le hε hρt hbt hw0.1.le hw3 (hn' a' ha').1 (hne hw0.1 _))
      rw [add_sub_add_left_eq_sub] at hkd
      have hext : 0 ≤ (Kχ : ℝ) * (ε / 8) * K := by positivity
      refine ⟨?_, ?_⟩
      · simp only [Q, abs_mul]
        exact (mul_le_mul (hχM _) hk (abs_nonneg _) hM).trans (le_add_of_nonneg_right hext)
      · have hd := hχ.dist_le_mul (b t + ρ t • (horizontal (v t) + a))
          (b t + ρ t • (horizontal (v t) + a'))
        rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub,
          add_sub_add_left_eq_sub, norm_smul, Real.norm_of_nonneg hρt.1] at hd
        simp only [Q]
        set x := χ (b t + ρ t • (horizontal (v t) + a))
        set x' := χ (b t + ρ t • (horizontal (v t) + a'))
        set k := kernelValue Ψ (ρ t) (b t) (w t) (horizontal (v t) + a) (q' t)
        set k' := kernelValue Ψ (ρ t) (b t) (w t) (horizontal (v t) + a') (q' t)
        calc |x * k - x' * k'| = |x * (k - k') + (x - x') * k'| := by ring_nf
          _ ≤ M * (K * ‖a - a'‖) + Kχ * (ε / 8 * ‖a - a'‖) * K := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            exact add_le_add (mul_le_mul (hχM _) hkd (abs_nonneg _) hM) (mul_le_mul
              (hd.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hρt.2 (norm_nonneg _))
                Kχ.coe_nonneg)) hk'.1 (abs_nonneg _) (by positivity))
          _ = _ := by ring)
  refine ⟨y, hy.congr fun t => ?_⟩
  rw [← integral_add_left_eq_self (μ := volume)
    (fun α => radialCutoff (1 / 8) (α - horizontal (v t)) * _) (horizontal (v t))]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only [Q, add_sub_cancel_left]
  ring

/-- **The cross propagator has a limit at every pair of unit size.** -/
theorem exists_tendsto_integral_crossDensity (hΦ : IsPolarKernel Φ ε z₀ L)
    (hΨ : IsPolarKernel Ψ ε z₀ L') (hn : 0 < n) (hε : 0 ≤ ε) {Kχ : ℝ≥0}
    (hχ : LipschitzWith Kχ χ) (hχs : ∀ z, z ∉ closedBall z₀ (ε / 4) → χ z = 0) {B : ℝ} (hB : 0 ≤ B)
    {x₀ : PairVector n × (Fin n → PairVector n)} (hx₀ : x₀ ∈ crossDomain ε z₀ B) :
    ∃ y, Tendsto (fun x => ∫ α, crossDensity χ Φ Ψ x.1 x.2 α)
      (𝓝[crossOpenDomain ε z₀ B] x₀) (𝓝 y) := by
  classical
  set G := 𝓝[crossOpenDomain ε z₀ B] x₀
  have : G.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure_crossOpenDomain ε z₀ B hx₀)
  obtain ⟨h1₀, h2₀, ⟨h3₀, h3₀'⟩, ⟨h4₀, h4₀'⟩, hsep, h6₀⟩ := hx₀
  have hid : Tendsto id G (𝓝 x₀) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hρ : Tendsto (fun x => x.1.1) G (𝓝 x₀.1.1) := hid.fst_nhds.fst_nhds
  have hb : Tendsto (fun x => x.1.2.1) G (𝓝 x₀.1.2.1) := hid.fst_nhds.snd_nhds.fst_nhds
  have hv : Tendsto (fun x => x.1.2.2.1) G (𝓝 x₀.1.2.2.1) :=
    hid.fst_nhds.snd_nhds.snd_nhds.fst_nhds
  have hw : Tendsto (fun x => x.1.2.2.2) G (𝓝 x₀.1.2.2.2) :=
    hid.fst_nhds.snd_nhds.snd_nhds.snd_nhds
  have hu : Tendsto (fun x => x.2) G (𝓝 x₀.2) := hid.snd_nhds
  set v₀ := x₀.1.2.2.1
  set w₀ := x₀.1.2.2.2
  have hmem : ∀ᶠ x in G, x ∈ crossOpenDomain ε z₀ B := self_mem_nhdsWithin
  set eA : ℝ := if v₀ 0 = 0 then 1 else 0
  set eB : ℝ := if w₀ 0 = 0 then 1 else 0
  set φ : PairVector n × (Fin n → PairVector n) → EuclideanSpace ℝ (Fin n) → ℝ := fun x α =>
    1 - eA * radialCutoff (1 / 8) (α - horizontal x.1.2.2.1) -
      eB * radialCutoff (1 / 8) (α - horizontal x.1.2.2.2)
  have hφc : ∀ x, Continuous (φ x) := fun x => (continuous_const.sub (continuous_const.mul
    ((continuous_radialCutoff _).comp (continuous_id.sub continuous_const)))).sub
      (continuous_const.mul ((continuous_radialCutoff _).comp (continuous_id.sub continuous_const)))
  have he : |eA| ≤ 1 ∧ |eB| ≤ 1 := by simp only [eA, eB]; constructor <;> split_ifs <;> simp
  have hφ3 : ∀ x α, |φ x α| ≤ 3 := fun x α => by
    have h : ∀ (e : ℝ) (a : EuclideanSpace ℝ (Fin n)), |e| ≤ 1 →
        |e * radialCutoff (1 / 8) a| ≤ 1 := fun e a he => by
      rw [abs_mul]; exact mul_le_one₀ he (abs_nonneg _) (abs_radialCutoff_le _ _)
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
    rw [abs_one]
    linarith [h eA (α - horizontal x.1.2.2.1) he.1, h eB (α - horizontal x.1.2.2.2) he.2]
  have hsepA : v₀ 0 = 0 → 1 ≤ ‖seamDifference w₀ (horizontal v₀)‖ := fun h0 => by
    refine hsep.trans (le_of_eq ?_)
    rw [show v₀ - mirror w₀ = mirror (v₀ - w₀) by
        ext i
        induction i using Fin.cases <;> simp [h0],
      norm_mirror, norm_sub_rev,
      show seamDifference w₀ (horizontal v₀) = w₀ - v₀ by
        ext i
        induction i using Fin.cases <;> simp [seamDifference, h0]]
  have hsepB : w₀ 0 = 0 → 1 ≤ ‖seamDifference v₀ (horizontal w₀)‖ := fun h0 => by
    refine hsep.trans (le_of_eq (congrArg norm ?_))
    ext i
    induction i using Fin.cases <;> simp [seamDifference, h0]
  -- a uniform distance where the rest of the cut-off lives
  set c := min (1 / 8) (min (if v₀ 0 = 0 then 1 else v₀ 0 / 2) (if w₀ 0 = 0 then 1 else w₀ 0 / 2))
  have hc : 0 < c := by
    refine lt_min (by norm_num) (lt_min ?_ ?_) <;> split_ifs with h
    · exact one_pos
    · exact half_pos (lt_of_le_of_ne h3₀.1 (Ne.symm h))
    · exact one_pos
    · exact half_pos (lt_of_le_of_ne h3₀'.1 (Ne.symm h))
  have hfar : ∀ᶠ x in G, ∀ α, φ x α ≠ 0 → c ≤ ‖seamDifference x.1.2.2.1 α‖ ∧
      c ≤ ‖seamDifference x.1.2.2.2 α‖ := by
    have hdisj : ∀ᶠ x in G, v₀ 0 = 0 → w₀ 0 = 0 →
        3 / 4 ≤ ‖horizontal x.1.2.2.1 - horizontal x.1.2.2.2‖ := by
      by_cases h : v₀ 0 = 0 ∧ w₀ 0 = 0
      · have h1 : Tendsto (fun x => ‖horizontal x.1.2.2.1 - horizontal x.1.2.2.2‖) G
            (𝓝 ‖horizontal v₀ - horizontal w₀‖) :=
          (((horizontal.continuous.tendsto _).comp hv).sub
            ((horizontal.continuous.tendsto _).comp hw)).norm
        have h2 : (3 / 4 : ℝ) < ‖horizontal v₀ - horizontal w₀‖ := by
          have := norm_sq_height_horizontal (v₀ - mirror w₀)
          rw [show horizontal (v₀ - mirror w₀) = horizontal v₀ - horizontal w₀ by ext i; simp,
            show (v₀ - mirror w₀) 0 = 0 by simp [h.1, h.2]] at this
          nlinarith [norm_nonneg (horizontal v₀ - horizontal w₀)]
        filter_upwards [h1.eventually (Ici_mem_nhds h2)] with x hx _ _ using hx
      · exact Eventually.of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ h
    have hhv : ∀ᶠ x in G, v₀ 0 ≠ 0 → v₀ 0 / 2 ≤ x.1.2.2.1 0 := by
      by_cases h : v₀ 0 = 0
      · exact Eventually.of_forall fun x h' => absurd h h'
      · filter_upwards [(((PiLp.continuous_apply 2 _ 0).tendsto v₀).comp hv).eventually
          (Ici_mem_nhds (half_lt_self (lt_of_le_of_ne h3₀.1 (Ne.symm h))))] with x hx _ using hx
    have hhw : ∀ᶠ x in G, w₀ 0 ≠ 0 → w₀ 0 / 2 ≤ x.1.2.2.2 0 := by
      by_cases h : w₀ 0 = 0
      · exact Eventually.of_forall fun x h' => absurd h h'
      · filter_upwards [(((PiLp.continuous_apply 2 _ 0).tendsto w₀).comp hw).eventually
          (Ici_mem_nhds (half_lt_self (lt_of_le_of_ne h3₀'.1 (Ne.symm h))))] with x hx _ using hx
    filter_upwards [hdisj, hhv, hhw] with x hd hv' hw' α hφ
    have key : ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
        ‖α - horizontal v‖ ≤ ‖seamDifference v α‖ ∧ v 0 ≤ ‖seamDifference v α‖ := fun v => by
      refine ⟨?_, le_trans (le_of_eq (by simp [seamDifference]))
        ((le_abs_self _).trans (abs_apply_zero_le (seamDifference v α)))⟩
      have h1 := norm_le_norm_seamDifference (v 0) (α - horizontal v)
      rwa [← seamDifference_horizontal_add, add_sub_cancel] at h1
    constructor
    · by_cases h : v₀ 0 = 0
      · by_contra hlt
        have hnear : ‖α - horizontal x.1.2.2.1‖ ≤ 1 / 8 :=
          (key _).1.trans ((le_of_lt (not_le.1 hlt)).trans (min_le_left _ _))
        refine hφ ?_
        simp only [φ, eA, if_pos h, one_mul, radialCutoff_eq_one (by norm_num) hnear]
        by_cases h' : w₀ 0 = 0
        · have := hd h h'
          have h3 : 1 / 4 ≤ ‖α - horizontal x.1.2.2.2‖ := by
            have := norm_sub_le_norm_sub_add_norm_sub (horizontal x.1.2.2.1) α
              (horizontal x.1.2.2.2)
            rw [norm_sub_rev (horizontal x.1.2.2.1) α] at this
            linarith
          rw [radialCutoff_eq_zero (show (0 : ℝ) < 1 / 8 by norm_num)
            (show 2 * (1 / 8) ≤ _ from le_trans (by norm_num) h3)]
          simp [eB, h']
        · simp [eB, h']
      · exact ((min_le_right _ _).trans ((min_le_left _ _).trans (le_of_eq (if_neg h)))).trans
          ((hv' h).trans (key _).2)
    · by_cases h : w₀ 0 = 0
      · by_contra hlt
        have hnear : ‖α - horizontal x.1.2.2.2‖ ≤ 1 / 8 :=
          (key _).1.trans ((le_of_lt (not_le.1 hlt)).trans (min_le_left _ _))
        refine hφ ?_
        simp only [φ, eB, if_pos h, one_mul, radialCutoff_eq_one (by norm_num) hnear]
        by_cases h' : v₀ 0 = 0
        · have := hd h' h
          have h3 : 1 / 4 ≤ ‖α - horizontal x.1.2.2.1‖ := by
            have := norm_sub_le_norm_sub_add_norm_sub (horizontal x.1.2.2.1) α
              (horizontal x.1.2.2.2)
            rw [norm_sub_rev (horizontal x.1.2.2.1) α] at this
            linarith
          rw [radialCutoff_eq_zero (show (0 : ℝ) < 1 / 8 by norm_num)
            (show 2 * (1 / 8) ≤ _ from le_trans (by norm_num) h3)]
          simp [eA, h']
        · simp [eA, h']
      · exact ((min_le_right _ _).trans ((min_le_right _ _).trans (le_of_eq (if_neg h)))).trans
          ((hw' h).trans (key _).2)
  obtain ⟨C, hC, hCle⟩ := exists_crossDensity_le hΦ hΨ hε hχ hχs hB hc
  -- the part far from the singular points
  have hle : ∀ᶠ x in G, ∀ α, |φ x α * crossDensity χ Φ Ψ x.1 x.2 α| ≤ 3 * C * seamKernel 1 α ∧
      |φ x α * crossDensity χ Φ Ψ x.1 x.2 α| ≤
        |φ x α * χ (x.1.2.1 + x.1.1 • α)| * (C * seamKernel 1 α) := by
    filter_upwards [hmem, hfar] with x hx hx' α
    have hk := (seamKernel_pos one_pos α).le
    by_cases h : φ x α = 0
    · rw [h]; simp; positivity
    obtain ⟨h1, h2⟩ := hCle x hx.1 α (hx' α h).1 (hx' α h).2
    rw [abs_mul, abs_mul]
    refine ⟨(mul_le_mul (hφ3 x α) h1 (abs_nonneg _) (by norm_num)).trans_eq (by ring), ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  set lim : EuclideanSpace ℝ (Fin n) → ℝ := fun α =>
    φ x₀ α * (χ (x₀.1.2.1 + x₀.1.1 • α) * crossProduct Φ Ψ x₀.1 α x₀.2)
  have hrest : Tendsto (fun x => ∫ α, φ x α * crossDensity χ Φ Ψ x.1 x.2 α) G
      (𝓝 (∫ α, lim α)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun α => 3 * C * seamKernel 1 α) ?_ (hle.mono fun x hx => ae_of_all _ fun α => (hx α).1)
      ((integrable_seamKernel one_pos).const_mul _) (ae_of_all _ fun α => ?_)
    · filter_upwards [hmem] with x hx
      exact (hφc x).aestronglyMeasurable.mul
        (aestronglyMeasurable_crossDensity hΦ hΨ hε hχ hχs hx)
    have hα : Tendsto (fun x => φ x α * χ (x.1.2.1 + x.1.1 • α)) G
        (𝓝 (φ x₀ α * χ (x₀.1.2.1 + x₀.1.1 • α))) := by
      have hr : ∀ {g : PairVector n × (Fin n → PairVector n) → EuclideanSpace ℝ (Fin (n + 1))}
          {g₀}, Tendsto g G (𝓝 g₀) →
          Tendsto (fun x => radialCutoff (1 / 8) (α - horizontal (g x))) G
            (𝓝 (radialCutoff (1 / 8) (α - horizontal g₀))) := fun hg =>
        ((continuous_radialCutoff _).tendsto _).comp
          (tendsto_const_nhds.sub ((horizontal.continuous.tendsto _).comp hg))
      exact ((tendsto_const_nhds.sub ((hr hv).const_mul eA)).sub ((hr hw).const_mul eB)).mul
        ((hχ.continuous.tendsto _).comp (hb.add (hρ.smul_const α)))
    by_cases h0 : φ x₀ α * χ (x₀.1.2.1 + x₀.1.1 • α) = 0
    · have hz : Tendsto (fun x => |φ x α * χ (x.1.2.1 + x.1.1 • α)| * (C * seamKernel 1 α)) G
          (𝓝 0) := by simpa [h0] using hα.abs.mul_const (C * seamKernel 1 α)
      rw [show lim α = 0 by simp only [lim, ← mul_assoc, h0, zero_mul]]
      exact squeeze_zero_norm' (hle.mono fun x hx => (Real.norm_eq_abs _).le.trans (hx α).2) hz
    have hne' : ∀ᶠ x in G, φ x α * χ (x.1.2.1 + x.1.1 • α) ≠ 0 := hα.eventually_ne h0
    have hgood : ∀ᶠ x in G, c ≤ ‖seamDifference x.1.2.2.1 α‖ ∧
        c ≤ ‖seamDifference x.1.2.2.2 α‖ ∧ x.1.2.1 + x.1.1 • α ∈ closedBall z₀ (ε / 4) := by
      filter_upwards [hne', hfar] with x hx hx'
      exact ⟨(hx' α (left_ne_zero_of_mul hx)).1, (hx' α (left_ne_zero_of_mul hx)).2,
        by_contra fun h => right_ne_zero_of_mul hx (hχs _ h)⟩
    have hnz : ∀ {g : PairVector n × (Fin n → PairVector n) → EuclideanSpace ℝ (Fin (n + 1))}
        {g₀}, Tendsto g G (𝓝 g₀) → (∀ᶠ x in G, c ≤ ‖seamDifference (g x) α‖) →
        seamDifference g₀ α ≠ 0 := fun {g g₀} hg hge h => by
      have := ge_of_tendsto (hg.sub_const (seamInclusion α)).norm hge
      rw [show ‖g₀ - seamInclusion α‖ = 0 from norm_eq_zero.2 h] at this
      linarith
    refine (hα.mul (tendsto_crossProduct hΦ hΨ hid α (hnz hv (hgood.mono fun x h => h.1))
      (hnz hw (hgood.mono fun x h => h.2.1)) ?_)).congr' (Eventually.of_forall fun x => ?_) |>.trans
        (le_of_eq (congrArg 𝓝 (mul_assoc _ _ _)))
    · filter_upwards [hgood, hmem] with x ⟨g1, g2, g3⟩ ⟨⟨k1, k2, ⟨k3, k3'⟩, ⟨k4, k4'⟩, _⟩, _⟩
      exact ⟨kernelPoint_mem hε k1 k2 k3.1 (norm_le_three k3 k4) g3
        (fun h => hc.not_ge (g1.trans_eq (norm_eq_zero.2 h))),
        kernelPoint_mem hε k1 k2 k3'.1 (norm_le_three k3' k4') g3
          (fun h => hc.not_ge (g2.trans_eq (norm_eq_zero.2 h)))⟩
    · simp only [crossDensity, id_eq]
      ring
  -- the parts near the two points
  set κ := ((n.factorial : ℝ) * n.factorial)⁻¹
  have hq : ∀ (π : PairVector n × EuclideanSpace ℝ (Fin n) →L[ℝ]
      PolarVector n × EuclideanSpace ℝ (Fin n)) (e : Fin n → Fin (n + n)),
      Tendsto (fun x => termMotion π x.2 e) G (𝓝 (termMotion π x₀.2 e)) :=
    fun π e => tendsto_termMotion π hu e
  have hzoneA : ∀ σ : Equiv.Perm (Fin (n + n)), v₀ 0 = 0 → ∃ y, Tendsto (fun x => ∫ α,
      radialCutoff (1 / 8) (α - horizontal x.1.2.2.1) * (χ (x.1.2.1 + x.1.1 • α) *
        (kernelValue Φ x.1.1 x.1.2.1 x.1.2.2.1 α (termMotion firstPoint x.2 (σ ∘ Fin.castAdd n)) *
          kernelValue Ψ x.1.1 x.1.2.1 x.1.2.2.2 α
            (termMotion secondPoint x.2 (σ ∘ Fin.natAdd n))))) G (𝓝 y) := fun σ h0 =>
    exists_tendsto_integral_zone hΦ hΨ hn hε hχ hχs (hB.trans (le_max_left B 1)) hρ hb hv hw
      (hq firstPoint _) (hq secondPoint _)
      (hmem.mono fun x ⟨⟨k1, k2, ⟨k3, k3'⟩, k4, _, k6⟩, k7, k8⟩ =>
        ⟨k1, k2, ⟨⟨k7, k3.2⟩, ⟨k8, k3'.2⟩⟩, k4,
          norm_termMotion_le norm_secondPoint_le k6 _⟩)
      h0 (hsepA h0)
  have hzoneB : ∀ σ : Equiv.Perm (Fin (n + n)), w₀ 0 = 0 → ∃ y, Tendsto (fun x => ∫ α,
      radialCutoff (1 / 8) (α - horizontal x.1.2.2.2) * (χ (x.1.2.1 + x.1.1 • α) *
        (kernelValue Ψ x.1.1 x.1.2.1 x.1.2.2.2 α (termMotion secondPoint x.2 (σ ∘ Fin.natAdd n)) *
          kernelValue Φ x.1.1 x.1.2.1 x.1.2.2.1 α
            (termMotion firstPoint x.2 (σ ∘ Fin.castAdd n))))) G (𝓝 y) := fun σ h0 =>
    exists_tendsto_integral_zone hΨ hΦ hn hε hχ hχs (hB.trans (le_max_left B 1)) hρ hb hw hv
      (hq secondPoint _) (hq firstPoint _)
      (hmem.mono fun x ⟨⟨k1, k2, ⟨k3, k3'⟩, k4, _, k6⟩, k7, k8⟩ =>
        ⟨k1, k2, ⟨⟨k8, k3'.2⟩, ⟨k7, k3.2⟩⟩, ⟨k4.2, k4.1⟩,
          norm_termMotion_le norm_firstPoint_le k6 _⟩)
      h0 (hsepB h0)
  have hpart : ∀ {g : PairVector n × (Fin n → PairVector n) → EuclideanSpace ℝ (Fin (n + 1))},
      (∀ x ∈ crossOpenDomain ε z₀ B, ‖horizontal (g x)‖ ≤ 2) →
      ∀ x ∈ crossOpenDomain ε z₀ B,
        Integrable (fun α => radialCutoff (1 / 8) (α - horizontal (g x)) *
          crossDensity χ Φ Ψ x.1 x.2 α) ∧
        ∀ σ : Equiv.Perm (Fin (n + n)),
          Integrable (fun α => radialCutoff (1 / 8) (α - horizontal (g x)) *
            (χ (x.1.2.1 + x.1.1 • α) * (kernelValue Φ x.1.1 x.1.2.1 x.1.2.2.1 α
                (termMotion firstPoint x.2 (σ ∘ Fin.castAdd n)) *
              kernelValue Ψ x.1.1 x.1.2.1 x.1.2.2.2 α
                (termMotion secondPoint x.2 (σ ∘ Fin.natAdd n))))) := by
    intro g hg x hx
    have hgx := hg x hx
    obtain ⟨⟨k1, k2, ⟨k3, k3'⟩, ⟨k4, k4'⟩, -, -⟩, k7, k8⟩ := hx
    have hgood : ∀ {v : EuclideanSpace ℝ (Fin (n + 1))}, 0 < v 0 → v 0 ≤ 2 → ‖horizontal v‖ ≤ 2 →
        ∀ α ∈ (fun a => horizontal (g x) + a) '' closedBall (0 : EuclideanSpace ℝ (Fin n))
          (2 * (1 / 8)), seamDifference v α ≠ 0 ∧
            kernelPoint x.1.1 x.1.2.1 v α ∈ polarDomain ε z₀ := by
      rintro v hv0 hv2 hvh _ ⟨a, ha, rfl⟩
      have hne : seamDifference v (horizontal (g x) + a) ≠ 0 := fun h0 => by
        have := congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y 0) h0
        simp [seamDifference] at this
        linarith
      refine ⟨hne, kernelPoint_mem_of_le hε k1 k2 hv0.le (norm_le_three ⟨hv0.le, hv2⟩ hvh) ?_ hne⟩
      refine (norm_add_le _ _).trans ?_
      have := mem_closedBall_zero_iff.1 ha
      linarith
    have hshift : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
        ContinuousOn f ((fun a => horizontal (g x) + a) '' closedBall 0 (2 * (1 / 8))) →
        Integrable fun α => radialCutoff (1 / 8) (α - horizontal (g x)) * f α := fun f hf => by
      have h := (integrable_radialCutoff_mul (show (0 : ℝ) < 1 / 8 by norm_num)
        (f := fun a => f (horizontal (g x) + a)) (hf.comp
          (continuous_const.add continuous_id).continuousOn fun a ha => mem_image_of_mem _ ha)
        ).comp_sub_right (horizontal (g x))
      simpa only [add_sub_cancel] using h
    have hχ' : Continuous fun α => χ (x.1.2.1 + x.1.1 • α) :=
      hχ.continuous.comp (continuous_const.add (continuous_id.const_smul x.1.1))
    refine ⟨hshift _ (hχ'.continuousOn.mul (continuousOn_crossProduct hΦ hΨ x.1 x.2
      (hgood k7 k3.2 k4) (hgood k8 k3'.2 k4'))), fun σ => hshift _ (hχ'.continuousOn.mul
        ((continuousOn_kernelValue hΦ _ _ _ (hgood k7 k3.2 k4) _).mul
          (continuousOn_kernelValue hΨ _ _ _ (hgood k8 k3'.2 k4') _)))⟩
  -- assemble
  have hexpand : ∀ {g : PairVector n × (Fin n → PairVector n) → EuclideanSpace ℝ (Fin (n + 1))},
      (∀ x ∈ crossOpenDomain ε z₀ B, ‖horizontal (g x)‖ ≤ 2) →
      ∀ x ∈ crossOpenDomain ε z₀ B,
        ∫ α, radialCutoff (1 / 8) (α - horizontal (g x)) * crossDensity χ Φ Ψ x.1 x.2 α =
          κ * ∑ σ : Equiv.Perm (Fin (n + n)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∫ α, radialCutoff (1 / 8) (α - horizontal (g x)) * (χ (x.1.2.1 + x.1.1 • α) *
              (kernelValue Φ x.1.1 x.1.2.1 x.1.2.2.1 α
                  (termMotion firstPoint x.2 (σ ∘ Fin.castAdd n)) *
                kernelValue Ψ x.1.1 x.1.2.1 x.1.2.2.2 α
                  (termMotion secondPoint x.2 (σ ∘ Fin.natAdd n)))) := by
    intro g hg x hx
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun σ _ => ((hpart hg x hx).2 σ).const_mul _, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun α => ?_)
    simp only [crossDensity, crossProduct_apply, Finset.mul_sum, κ]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have hA : ∃ y, Tendsto (fun x => eA * ∫ α, radialCutoff (1 / 8) (α - horizontal x.1.2.2.1) *
      crossDensity χ Φ Ψ x.1 x.2 α) G (𝓝 y) := by
    by_cases h : v₀ 0 = 0
    · choose y hy using fun σ => hzoneA σ h
      refine ⟨_, (((tendsto_finsetSum Finset.univ fun σ _ =>
        (hy σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)).const_mul κ).congr' ?_).const_mul eA⟩
      filter_upwards [hmem] with x hx using (hexpand (fun x hx => hx.1.2.2.2.1.1) x hx).symm
    · exact ⟨0, by simp [eA, h]⟩
  have hB' : ∃ y, Tendsto (fun x => eB * ∫ α, radialCutoff (1 / 8) (α - horizontal x.1.2.2.2) *
      crossDensity χ Φ Ψ x.1 x.2 α) G (𝓝 y) := by
    by_cases h : w₀ 0 = 0
    · choose y hy using fun σ => hzoneB σ h
      refine ⟨_, (((tendsto_finsetSum Finset.univ fun σ _ =>
        (hy σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)).const_mul κ).congr' ?_).const_mul eB⟩
      filter_upwards [hmem] with x hx
      rw [hexpand (fun x hx => hx.1.2.2.2.1.2) x hx]
      simp only [mul_comm (kernelValue Φ x.1.1 x.1.2.1 x.1.2.2.1 _ _)]
    · exact ⟨0, by simp [eB, h]⟩
  obtain ⟨yA, hyA⟩ := hA
  obtain ⟨yB, hyB⟩ := hB'
  refine ⟨_, ((hrest.add hyA).add hyB).congr' ?_⟩
  filter_upwards [hmem, hle] with x hx hx'
  have h1 : Integrable fun α => φ x α * crossDensity χ Φ Ψ x.1 x.2 α :=
    ((integrable_seamKernel one_pos).const_mul (3 * C)).mono'
      ((hφc x).aestronglyMeasurable.mul (aestronglyMeasurable_crossDensity hΦ hΨ hε hχ hχs hx))
      (ae_of_all _ fun α => (hx' α).1)
  have h2 := (hpart (g := fun x => x.1.2.2.1) (fun x hx => hx.1.2.2.2.1.1) x hx).1
  have h3 := (hpart (g := fun x => x.1.2.2.2) (fun x hx => hx.1.2.2.2.1.2) x hx).1
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1 (h2.const_mul eA)]
  refine (integral_add (h1.add (h2.const_mul eA)) (h3.const_mul eB)).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun α => ?_)
  simp only [φ, Pi.add_apply]
  ring

/-- **Bound and modulus of the cross propagator** on pairs of unit size off the seam, down to
radius zero. -/
theorem exists_crossPropagator_modulus (hΦ : IsPolarKernel Φ ε z₀ L)
    (hΨ : IsPolarKernel Ψ ε z₀ L') (hn : 0 < n) (hε : 0 ≤ ε) {Kχ : ℝ≥0}
    (hχ : LipschitzWith Kχ χ) (hχs : ∀ z, z ∉ closedBall z₀ (ε / 4) → χ z = 0) {B : ℝ}
    (hB : 0 ≤ B) :
    ∃ (M : ℝ) (μ : ℝ → ℝ), Tendsto μ (𝓝[>] 0) (𝓝 0) ∧
      ∀ x ∈ crossOpenDomain ε z₀ B, Integrable (crossDensity χ Φ Ψ x.1 x.2) ∧
        |∫ α, crossDensity χ Φ Ψ x.1 x.2 α| ≤ M ∧
        ∀ δ, ∀ y ∈ crossOpenDomain ε z₀ B, dist x y ≤ δ →
          |(∫ α, crossDensity χ Φ Ψ x.1 x.2 α) - ∫ α, crossDensity χ Φ Ψ y.1 y.2 α| ≤ μ δ := by
  set f := fun x : PairVector n × (Fin n → PairVector n) => ∫ α, crossDensity χ Φ Ψ x.1 x.2 α
  set S := crossOpenDomain ε z₀ B
  have hlim := fun x (hx : x ∈ crossDomain ε z₀ B) =>
    exists_tendsto_integral_crossDensity hΦ hΨ hn hε hχ hχs hB hx
  have hc := continuousOn_extendFrom (subset_closure_crossOpenDomain ε z₀ B) hlim
  have hext : ∀ x ∈ S, extendFrom S f x = f x := fun x hx => by
    obtain ⟨y, hy⟩ := hlim x hx.1
    have h1 : y = f x := tendsto_nhds_unique (hy.mono_left (pure_le_nhdsWithin hx))
      (tendsto_pure_nhds f x)
    exact (extendFrom_eq (subset_closure_crossOpenDomain ε z₀ B hx.1) hy).trans h1
  have hK := isCompact_crossDomain ε z₀ B
  obtain ⟨μ, hμ, -, hμd⟩ := ClusterLimit.exists_modulus hK hc
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hc).isBounded.exists_norm_le
  refine ⟨M, μ, hμ, fun x hx => ⟨?_, ?_, fun δ y hy hd => ?_⟩⟩
  · obtain ⟨C, -, hC⟩ := exists_crossDensity_le hΦ hΨ hε hχ hχs hB (lt_min hx.2.1 hx.2.2)
    refine ((integrable_seamKernel one_pos).const_mul C).mono'
      (aestronglyMeasurable_crossDensity hΦ hΨ hε hχ hχs hx) (ae_of_all _ fun α => ?_)
    have hh : ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v 0 ≤ ‖seamDifference v α‖ := fun v =>
      le_trans (le_of_eq (by simp [seamDifference]))
        ((le_abs_self _).trans (abs_apply_zero_le (seamDifference v α)))
    exact (hC x hx.1 α ((min_le_left _ _).trans (hh _)) ((min_le_right _ _).trans (hh _))).1
  · rw [show (∫ α, crossDensity χ Φ Ψ x.1 x.2 α) = extendFrom S f x from (hext x hx).symm,
      ← Real.norm_eq_abs]
    exact hM _ ⟨x, hx.1, rfl⟩
  · rw [show (∫ α, crossDensity χ Φ Ψ x.1 x.2 α) = extendFrom S f x from (hext x hx).symm,
      show (∫ α, crossDensity χ Φ Ψ y.1 y.2 α) = extendFrom S f y from (hext y hy).symm,
      ← Real.dist_eq]
    exact hμd δ x hx.1 y hy.1 hd

end QuantisationTheory.BVBFV.CrossPropagator

end
