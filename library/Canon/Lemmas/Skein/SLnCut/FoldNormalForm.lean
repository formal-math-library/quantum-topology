/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.FoldStage

/-!
# The normal form of a fold

By stages a strand with a maximum of `x` is made, near the maximum, the curve
`(x(s), y + p s, h - p s)` with upward framing.  The framing is changed by segments, and the other
two coordinates are made linear one after the other, each time keeping a monotone one.

## Main results

* `Skein.SLnCut.IsFoldStage.exists_reframe`, `Skein.SLnCut.IsFoldStage.exists_linear`: the two
  kinds of stages.
* `Skein.SLnCut.IsFold.exists_normalForm`: the normal form.
-/

open scoped ContDiff Topology
open Set Filter Real

noncomputable section

namespace Skein.SLnCut

variable {γ φ P Φ : ℝ → Coords} {ρ R σ d : ℝ} {B : Set Coords} {z : Coords}

/-- The bump vanishes already beyond three quarters of its radius. -/
theorem foldBump_eq_zero_of_three_quarters {r s : ℝ} (hr : 0 < r) (h : 3 / 4 * r ≤ |s|) :
    foldBump r s = 0 := by
  refine smoothTransition.zero_of_nonpos ?_
  have h1 : 3 / 2 ≤ |2 * s / r| := by
    rw [abs_div, abs_mul, abs_two, abs_of_pos hr, le_div_iff₀ hr]
    linarith
  nlinarith [sq_abs (2 * s / r)]

/-- A function with slope near `a` stays so while it is replaced near `0` by `c + t a`. -/
theorem exists_hasDerivAt_segment_pos {f : ℝ → ℝ} {a c f' s r τ C : ℝ} (hr : 0 < r)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hC : ∀ t, |deriv (foldBump r) t| * r ≤ C) (hC0 : 0 ≤ C) (ha : a ≠ 0)
    (hf : HasDerivAt f f' s) (hbig : a ^ 2 / 2 < a * f')
    (hsmall : |c + s * a - f s| ≤ |a| / (4 * (C + 1)) * |s|) :
    ∃ w, HasDerivAt (fun t => f t + τ * foldBump r t * (c + t * a - f t)) w s ∧ 0 < a * w := by
  refine ⟨_, hf.add ((((contDiff_foldBump r).differentiable (by simp) s).hasDerivAt.const_mul τ).mul
    ((((hasDerivAt_id' s).mul_const a).const_add c).sub hf)), ?_⟩
  have hb := foldBump_mem r s
  have hk : τ * foldBump r s ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hτ.1 hb.1, mul_le_one₀ hτ.2 hb.1 hb.2⟩
  have herr : |τ * deriv (foldBump r) s * (c + s * a - f s)| ≤ |a| / 4 := by
    rcases le_or_gt |s| r with hsr | hsr
    · rw [abs_mul, abs_mul, abs_of_nonneg hτ.1, mul_assoc]
      calc τ * (|deriv (foldBump r) s| * |c + s * a - f s|)
          ≤ 1 * (|deriv (foldBump r) s| * (|a| / (4 * (C + 1)) * r)) := by
            refine mul_le_mul hτ.2 ?_ (by positivity) zero_le_one
            exact mul_le_mul_of_nonneg_left (hsmall.trans (by gcongr)) (abs_nonneg _)
        _ = |a| / (4 * (C + 1)) * (|deriv (foldBump r) s| * r) := by ring
        _ ≤ |a| / (4 * (C + 1)) * C := mul_le_mul_of_nonneg_left (hC s) (by positivity)
        _ ≤ |a| / 4 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [abs_nonneg a]
    · have hz : foldBump r =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hsr] with t ht
        exact foldBump_eq_zero hr (le_of_lt ht)
      rw [hz.deriv_eq]
      simp
      positivity
  have herr' : |a * (τ * deriv (foldBump r) s * (c + s * a - f s))| ≤ a ^ 2 / 4 := by
    rw [abs_mul, ← sq_abs a]
    calc |a| * |τ * deriv (foldBump r) s * (c + s * a - f s)| ≤ |a| * (|a| / 4) :=
          mul_le_mul_of_nonneg_left herr (abs_nonneg a)
      _ = |a| ^ 2 / 4 := by ring
  nlinarith [neg_abs_le (a * (τ * deriv (foldBump r) s * (c + s * a - f s))),
    mul_le_mul_of_nonneg_left hbig.le (sub_nonneg.2 hk.2), mul_nonneg hk.1 (sq_nonneg a),
    mul_self_pos.2 ha]

/-- An open condition at the time `0` for all weights of a segment of framings holds near `0`. -/
theorem exists_radius_indep {Z : ℝ → Coords} {w : Coords} (hZ : ContinuousAt Z 0)
    (hΦ : ContinuousAt Φ 0)
    (h : ∀ c ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![Z 0, (1 - c) • Φ 0 + c • w]) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s, |s| < r → ∀ c ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![Z s, (1 - c) • Φ s + c • w] := by
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ c ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![Z s, (1 - c) • Φ s + c • w] := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun c hc => ?_
    have hcont : ContinuousAt
        (fun q : ℝ × ℝ => (![Z q.1, (1 - q.2) • Φ q.1 + q.2 • w] : Fin 2 → Coords)) (0, c) := by
      refine continuousAt_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · show ContinuousAt (fun q : ℝ × ℝ => Z q.1) (0, c)
        exact ContinuousAt.comp (x := ((0 : ℝ), c)) (f := Prod.fst) hZ continuousAt_fst
      · show ContinuousAt (fun q : ℝ × ℝ => (1 - q.2) • Φ q.1 + q.2 • w) (0, c)
        exact ((continuousAt_const.sub continuousAt_snd).smul
          (ContinuousAt.comp (x := ((0 : ℝ), c)) (f := Prod.fst) hΦ continuousAt_fst)).add
          (continuousAt_snd.smul continuousAt_const)
    exact hcont.preimage_mem_nhds (isOpen_setOfPred_linearIndependent.mem_nhds (h c hc))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr s hs
  exact hball (by rw [Real.dist_eq, sub_zero]; exact hs.trans hr.2)

/-- Segments to a vector outside two planes stay independent of the velocity. -/
theorem linearIndependent_segment_of_notMem {v a b w : Coords} (ha : LinearIndependent ℝ ![v, a])
    (hb : LinearIndependent ℝ ![v, b]) (hw : w ∉ Submodule.span ℝ {v, a})
    (hw' : w ∉ Submodule.span ℝ {v, b}) {c : ℝ} :
    LinearIndependent ℝ ![v, (1 - c) • a + c • w] ∧
      LinearIndependent ℝ ![v, (1 - c) • w + c • b] := by
  have key : ∀ {a w : Coords}, LinearIndependent ℝ ![v, a] → w ∉ Submodule.span ℝ {v, a} →
      ∀ c e : ℝ, c ≠ 0 ∨ e ≠ 0 → LinearIndependent ℝ ![v, e • a + c • w] := by
    intro a w ha hw c e hce
    refine LinearIndependent.pair_iff.2 fun p q h => ?_
    by_cases hqc : q * c = 0
    · have h' : p • v + (q * e) • a = 0 := by
        rw [← h, smul_add, smul_smul, smul_smul, hqc, zero_smul, add_zero]
      obtain ⟨hp, hqe⟩ := LinearIndependent.pair_iff.1 ha p (q * e) h'
      refine ⟨hp, ?_⟩
      rcases hce with hc | he
      exacts [(mul_eq_zero.1 hqc).resolve_right hc, (mul_eq_zero.1 hqe).resolve_right he]
    · refine absurd (Submodule.mem_span_pair.2 ⟨-p / (q * c), -(q * e) / (q * c), ?_⟩) hw
      have h' : (q * c) • w = -(p • v) - (q * e) • a := by
        rw [← sub_eq_zero]
        rw [← h]
        module
      calc (-p / (q * c)) • v + (-(q * e) / (q * c)) • a
          = (q * c)⁻¹ • (-(p • v) - (q * e) • a) := by module
        _ = w := by rw [← h', inv_smul_smul₀ hqc]
  refine ⟨key ha hw c _ ?_, ?_⟩
  · by_cases hc : c = 0
    · exact .inr (by simp [hc])
    · exact .inl hc
  · rw [add_comm]
    exact key hb hw' _ _ (by
      by_cases hc : c = 0
      · exact .inl (by simp [hc])
      · exact .inr hc)

/-- Outside two planes there is a vector. -/
theorem exists_notMem_span_pair (v a b : Coords) :
    ∃ w, w ∉ Submodule.span ℝ {v, a} ∧ w ∉ Submodule.span ℝ {v, b} := by
  have hne : ∀ a : Coords, ∃ w, w ∉ Submodule.span ℝ ({v, a} : Set Coords) := fun a => by
    by_contra hall
    push Not at hall
    have htop : Submodule.span ℝ ({v, a} : Set Coords) = ⊤ :=
      Submodule.eq_top_iff'.2 hall
    have hr := (finrank_range_le_card (R := ℝ) ![v, a])
    rw [Set.finrank, show range ![v, a] = ({v, a} : Set Coords) by simp [Set.pair_comm],
      htop, finrank_top] at hr
    simp at hr
  obtain ⟨x, hx⟩ := hne a
  obtain ⟨y, hy⟩ := hne b
  by_cases hxb : x ∈ Submodule.span ℝ ({v, b} : Set Coords)
  swap
  · exact ⟨x, hx, hxb⟩
  by_cases hya : y ∈ Submodule.span ℝ ({v, a} : Set Coords)
  swap
  · exact ⟨y, hya, hy⟩
  exact ⟨x + y, fun h => hx ((Submodule.add_mem_iff_left _ hya).1 h),
    fun h => hy ((Submodule.add_mem_iff_right _ hxb).1 h)⟩

namespace IsFoldStage

variable (hP : IsFoldStage γ φ ρ R B z P Φ) (h : IsFold γ φ ρ R B z)
include hP h

omit h in
/-- A stage of the fold is differentiable near the middle. -/
theorem hasDerivAt {s : ℝ} (hs : s ∈ Ioo (-ρ) ρ) : HasDerivAt P (deriv P s) s :=
  ((hP.contDiffOn.differentiableOn (by simp)).differentiableAt
    (isOpen_Ioo.mem_nhds hs)).hasDerivAt

/-- The framing of a stage is continuous in the middle. -/
theorem continuousAt_framing : ContinuousAt Φ 0 :=
  hP.curve.self_of_nhds.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h.zero_mem)

/-- The velocity of a stage is continuous in the middle. -/
theorem continuousAt_deriv : ContinuousAt (deriv P) 0 :=
  (hP.contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).continuousAt
    (isOpen_Ioo.mem_nhds h.zero_mem)

/-- Near the middle the velocity of the pushed strand is that of the strand. -/
theorem deriv_foldShift_eq (v : ℝ) {s : ℝ} (hs : |s| < R / 2) :
    deriv (foldShift R v P) s = deriv P s := by
  have hI : s ∈ Ioo (-ρ) ρ := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hs
    exact ⟨by linarith [h.radius_pos, h.lt], by linarith [h.radius_pos, h.lt]⟩
  rw [(hasDerivAt_foldShift (hP.hasDerivAt hI)).deriv,
    (eventually_foldBump_eq_one h.radius_pos hs).deriv_eq]
  simp

/-- **Changing the framing** near the middle to a constant one. -/
theorem exists_reframe (hd : 0 < d) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R / 2) {w : Coords}
    (hw : ∀ s, |s| < r → ∀ c ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![deriv P s, (1 - c) • Φ s + c • w]) :
    ∃ Ψ, IsFoldStage γ φ ρ R B z P Ψ ∧ (∀ s, |s| ≤ r / 2 → Ψ s = w) ∧
      ∀ᶠ v in 𝓝[≠] (0 : ℝ), Separates γ ρ R σ v P →
        FoldStep γ φ ρ R B z d (0, foldShift R v P, Φ) (0, foldShift R v P, Ψ) := by
  set Ψ : ℝ → Coords := fun s => (1 - foldBump r s) • Φ s + foldBump r s • w with hΨ
  have hseg : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) 1,
      IsFoldCurve γ φ ρ R B (foldShift R v P) ((1 - τ) • Φ + τ • Ψ) := by
    filter_upwards [hP.curve] with v hv τ hτ
    have hΦτ : ∀ s, ((1 - τ) • Φ + τ • Ψ) s =
        (1 - τ * foldBump r s) • Φ s + (τ * foldBump r s) • w := fun s => by
      simp only [Pi.add_apply, Pi.smul_apply, hΨ]
      module
    refine ⟨hv.contDiffOn, ?_, fun s hs => ?_, fun s hs hR => ⟨(hv.eq_of_le s hs hR).1, ?_⟩,
      hv.mem, hv.injOn⟩
    · rw [show (1 - τ) • Φ + τ • Ψ = fun s => (1 - τ * foldBump r s) • Φ s +
        (τ * foldBump r s) • w from funext hΦτ]
      have hb := (continuous_const.mul (contDiff_foldBump r).continuous :
        Continuous fun s => τ * foldBump r s).continuousOn (s := Ioo (-ρ) ρ)
      exact ((continuousOn_const.sub hb).smul hv.continuousOn).add (hb.smul continuousOn_const)
    · rw [hΦτ]
      by_cases hsr : |s| < r
      · rw [hP.deriv_foldShift_eq h v (hsr.trans_le hrR)]
        have hb := foldBump_mem r s
        exact hw s hsr _ ⟨mul_nonneg hτ.1 hb.1, mul_le_one₀ hτ.2 hb.1 hb.2⟩
      · simpa [foldBump_eq_zero hr (not_lt.1 hsr)] using hv.indep s hs
    · rw [hΦτ, foldBump_eq_zero hr (by linarith [h.radius_pos]), mul_zero, sub_zero, one_smul,
        zero_smul, add_zero]
      exact (hv.eq_of_le s hs hR).2
  have hst : IsFoldStage γ φ ρ R B z P Ψ := ⟨by
    filter_upwards [hseg] with v hv
    simpa using hv 1 (right_mem_Icc.2 zero_le_one), hP.zero, hP.apply_zero⟩
  refine ⟨Ψ, hst, fun s hs => by simp [hΨ, foldBump_eq_one hr hs], ?_⟩
  filter_upwards [hP.foldStep h hst hd (σ := σ) (by
    filter_upwards [hseg] with v hv τ hτ
    rw [show (1 - τ) • P + τ • P = P by module]
    exact hv τ hτ)] with v hv hs
  exact hv hs hs

/-- **Linearising** near the middle the coordinates other than `x`, keeping the coordinate `i`
monotone. -/
theorem exists_linear (hd : 0 < d) {r₀ : ℝ} (hr₀ : 0 < r₀) (hrR : r₀ ≤ R / 2)
    (hΦ : ∀ s, |s| < r₀ → Φ s = EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) {i : Fin 3}
    (hi : i ≠ 0) {l : Coords} (hl0 : l 0 = 0) (hli : l i = deriv P 0 i) (hne : l i ≠ 0)
    (hσ : 0 < σ * l 2) :
    ∃ Q r, 0 < r ∧ r ≤ r₀ ∧ IsFoldStage γ φ ρ R B z Q Φ ∧
      (∀ s, |s| ≤ r → Q s = z + s • l + γ s 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∧
      ∀ᶠ v in 𝓝[≠] (0 : ℝ), Separates γ ρ R σ v Q ∧ (Separates γ ρ R σ v P →
        FoldStep γ φ ρ R B z d (0, foldShift R v P, Φ) (0, foldShift R v Q, Φ)) := by
  set e0 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he0
  set L : ℝ → Coords := fun s => z + s • l + γ s 0 • e0 with hL
  set D : ℝ → Coords := fun s => L s - P s with hD
  have hDi : ∀ s, D s i = z i + s * l i - P s i := fun s => by simp [hD, hL, he0, hi]
  have hD0 : ∀ s, D s 0 = 0 := fun s => by simp [hD, hL, he0, hl0, h.level, hP.zero]
  obtain ⟨C, hC0, hC⟩ := exists_deriv_foldBump_bound
  -- a radius on which the coordinate `i` is monotone and near linear
  set ε := |l i| / (4 * (C + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hPi0 : HasDerivAt (fun s => D s i) 0 0 := by
    rw [show (fun s => D s i) = fun s => z i + s * l i - P s i from funext hDi]
    exact ((((hasDerivAt_id (0 : ℝ)).mul_const (l i)).const_add (z i)).sub
      (hasDerivAt_apply (hP.hasDerivAt h.zero_mem) i)).congr_deriv (by simp [hli])
  have hDi0 : D 0 i = 0 := by simp [hDi, hP.apply_zero]
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), l i ^ 2 / 2 < l i * deriv P s i ∧ |D s i| ≤ ε * |s| := by
    have h1 : ContinuousAt (fun s => l i * deriv P s i) 0 := continuousAt_const.mul
      ((EuclideanSpace.proj i : Coords →L[ℝ] ℝ).continuous.continuousAt.comp
        (hP.continuousAt_deriv h))
    filter_upwards [h1.eventually_const_lt (show l i ^ 2 / 2 < l i * deriv P 0 i by
        rw [← hli]; nlinarith [mul_self_pos.2 hne]), hPi0.isLittleO.def hε] with s a b
    exact ⟨a, by simpa [Real.norm_eq_abs, hDi0] using b⟩
  obtain ⟨δ, hδ, hgood⟩ := Metric.eventually_nhds_iff.1 hev
  set r₁ := min (δ / 2) r₀
  have hr₁ : 0 < r₁ := lt_min (half_pos hδ) hr₀
  have hr₁R : r₁ ≤ R / 2 := (min_le_right _ _).trans hrR
  have hr₁ρ : r₁ ∈ Ioo 0 ρ := ⟨hr₁, by linarith [h.radius_pos, h.lt]⟩
  -- a smaller one, separated from the outside and mapped into the set
  have hcontL : ContinuousAt (fun p : ℝ × ℝ => L p.2 + (p.1 * foldBump R p.2) • e0) (0, 0) := by
    refine ContinuousAt.add ?_ (((continuous_fst.mul ((contDiff_foldBump R).continuous.comp
      continuous_snd)).smul continuous_const).continuousAt)
    exact ContinuousAt.comp (x := ((0 : ℝ), (0 : ℝ))) (f := Prod.snd)
      ((continuousAt_const.add (continuousAt_id.smul continuousAt_const)).add
        (((EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ).continuous.continuousAt.comp
          (h.contDiffOn.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h.zero_mem))).smul
            continuousAt_const)) continuousAt_snd
  have hevB : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), L p.2 + (p.1 * foldBump R p.2) • e0 ∈ B :=
    hcontL.preimage_mem_nhds (by simpa [hL, h.apply_zero, h.level] using h.mem_nhds)
  obtain ⟨ζ, hζ, hζB⟩ := Metric.eventually_nhds_iff.1 hevB
  set m := max (γ r₁ 0) (γ (-r₁) 0)
  have hm : m < 0 := h.max_neg hr₁ρ
  have hev2 : ∀ᶠ s in 𝓝 (0 : ℝ), m / 2 < γ s 0 :=
    ((EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ).continuous.continuousAt.comp
      (h.contDiffOn.continuousOn.continuousAt
        (isOpen_Ioo.mem_nhds h.zero_mem))).eventually_const_lt
      (show m / 2 < γ 0 0 by rw [h.apply_zero, h.level]; linarith)
  obtain ⟨μ, hμ, hμγ⟩ := Metric.eventually_nhds_iff.1 hev2
  set r := min (min (μ / 2) (ζ / 2)) r₁
  have hr : 0 < r := lt_min (lt_min (half_pos hμ) (half_pos hζ)) hr₁
  have hrr₁ : r ≤ r₁ := min_le_right _ _
  set b := foldBump r
  set Q : ℝ → Coords := fun s => P s + b s • D s with hQ
  have hQ0 : ∀ s, Q s 0 = γ s 0 := fun s => by simp [hQ, hD0, hP.zero]
  -- the segment
  have hseg : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) 1,
      IsFoldCurve γ φ ρ R B (foldShift R v ((1 - τ) • P + τ • Q)) Φ := by
    filter_upwards [hP.curve, Metric.ball_mem_nhds (0 : ℝ) (half_pos hζ),
      (continuous_abs.tendsto (0 : ℝ)).eventually (eventually_lt_nhds (b := -m / 2)
        (by simpa using by linarith))] with v hv hvζ hvm τ hτ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hvζ
    set W := (1 - τ) • P + τ • Q with hWdef
    have hW : ∀ s, W s = P s + (τ * b s) • D s := fun s => by
      simp only [hWdef, Pi.add_apply, Pi.smul_apply, hQ]
      module
    have hout : ∀ s, r ≤ |s| → W s = P s := fun s hs => by
      rw [hW, show b s = 0 from foldBump_eq_zero hr hs, mul_zero, zero_smul, add_zero]
    have hDc : ContDiffOn ℝ ∞ D (Ioo (-ρ) ρ) :=
      ((contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn.add
        (((EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ).contDiff.comp_contDiffOn
          h.contDiffOn).smul contDiffOn_const)).sub hP.contDiffOn
    have hWs : ContDiffOn ℝ ∞ W (Ioo (-ρ) ρ) := by
      rw [show W = fun s => P s + (τ * b s) • D s from funext hW]
      exact hP.contDiffOn.add
        ((contDiff_const.mul (contDiff_foldBump r)).contDiffOn.smul hDc)
    have hsm : ContDiffOn ℝ ∞ (foldShift R v W) (Ioo (-ρ) ρ) :=
      hWs.add ((contDiff_const.mul (contDiff_foldBump R)).smul contDiff_const).contDiffOn
    have hsub : ∀ {s}, |s| < r₁ → s ∈ Ioo (-ρ) ρ := fun {s} hs =>
      ⟨by linarith [(abs_lt.1 hs).1, hr₁ρ.2], by linarith [(abs_lt.1 hs).2, hr₁ρ.2]⟩
    have hpos : ∀ s, |s| < r₁ → 0 < l i * deriv (foldShift R v W) s i := by
      intro s hs
      have hsI := hsub hs
      obtain ⟨hbig, hsmall⟩ := hgood (show dist s 0 < δ by
        rw [Real.dist_eq, sub_zero]; linarith [min_le_left (δ / 2) r₀])
      obtain ⟨w, hw, hw0⟩ := exists_hasDerivAt_segment_pos hr hτ (fun t => (hC r hr t).2) hC0 hne
        (hasDerivAt_apply (hP.hasDerivAt hsI) i) hbig (c := z i) (by rwa [← hDi])
      have h1 : HasDerivAt (fun t => foldShift R v W t i) (deriv (foldShift R v W) s i) s :=
        hasDerivAt_apply ((hsm.differentiableOn (by simp)).differentiableAt
          (isOpen_Ioo.mem_nhds hsI)).hasDerivAt i
      rw [show (fun t => foldShift R v W t i) =
        fun t => P t i + τ * foldBump r t * (z i + t * l i - P t i) from
        funext fun t => by rw [foldShift_apply_of_ne _ _ _ _ hi, hW, ← hDi]; simp [b]] at h1
      rwa [h1.unique hw]
    refine ⟨hsm, hv.continuousOn, fun s hs => ?_, fun s hs hR => ⟨?_, (hv.eq_of_le s hs hR).2⟩,
      fun s hs => ?_, ?_⟩
    · by_cases hsr : |s| < r₁
      · rw [hΦ s (hsr.trans_le (min_le_right _ _))]
        have hne' : deriv (foldShift R v W) s i ≠ 0 :=
          fun h0 => lt_irrefl (0 : ℝ) (by simpa [h0] using hpos s hsr)
        refine linearIndependent_single_zero ?_
        fin_cases i
        exacts [absurd rfl hi, .inl hne', .inr hne']
      · have hlt : r < |s| ∨ r = |s| := (hrr₁.trans (not_lt.1 hsr)).lt_or_eq
        have heq : deriv (foldShift R v W) s = deriv (foldShift R v P) s := by
          refine (?_ : foldShift R v W =ᶠ[𝓝 s] foldShift R v P).deriv_eq
          rcases hlt with hlt | hlt
          · filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hlt] with t ht
            rw [foldShift, foldShift, hout t (le_of_lt ht)]
          · filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
              (show 3 / 4 * r < |s| by linarith)] with t ht
            rw [foldShift, foldShift, hW,
              show b t = 0 from foldBump_eq_zero_of_three_quarters hr (le_of_lt ht),
              mul_zero, zero_smul, add_zero]
        rw [heq]
        exact hv.indep s hs
    · rw [foldShift, hout s (by linarith [h.radius_pos])]
      exact (hv.eq_of_le s hs hR).1
    · by_cases hsr : r ≤ |s|
      · rw [foldShift, hout s hsr]
        exact hv.mem s hs
      · have hLB : L s + (v * foldBump R s) • e0 ∈ B := hζB (y := (v, s)) (by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
          exact ⟨by linarith, by
            linarith [not_le.1 hsr, min_le_left (min (μ / 2) (ζ / 2)) r₁,
              min_le_right (μ / 2) (ζ / 2)]⟩)
        have hb := foldBump_mem r s
        have h1 := h.convex (hv.mem s hs) hLB (sub_nonneg.2 (mul_le_one₀ hτ.2 hb.1 hb.2))
          (mul_nonneg hτ.1 hb.1) (sub_add_cancel 1 (τ * b s))
        refine Eq.mp (congrArg (· ∈ B) ?_) h1
        simp only [foldShift, hW, hD]
        module
    · refine injOn_of_inner (Γ' := foldShift R v P) hrr₁ (fun s _ hs => ?_) hv.injOn ?_
        fun s hs t ht hsr htr => ?_
      · rw [foldShift, foldShift, hout s hs]
      · have hI1 : Ioo (-ρ) ρ ∩ {s | |s| < r₁} = Ioo (-r₁) r₁ := by
          ext s
          exact ⟨fun hs => abs_lt.1 hs.2, fun hs => ⟨hsub (abs_lt.2 hs), abs_lt.2 hs⟩⟩
        rw [hI1]
        have hmono : StrictMonoOn (fun s => l i * foldShift R v W s i) (Ioo (-r₁) r₁) := by
          refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (continuousOn_const.mul
            (((EuclideanSpace.proj i : Coords →L[ℝ] ℝ).continuous.comp_continuousOn
              hsm.continuousOn).mono fun s hs => hsub (abs_lt.2 hs))) fun s hs => ?_
          rw [interior_Ioo] at hs
          have hsI := hsub (abs_lt.2 hs)
          rw [((hasDerivAt_apply ((hsm.differentiableOn (by simp)).differentiableAt
            (isOpen_Ioo.mem_nhds hsI)).hasDerivAt i).const_mul (l i)).deriv]
          exact hpos s (abs_lt.2 hs)
        exact fun a ha c hc hac => hmono.injOn ha hc (congrArg (fun w : Coords => l i * w i) hac)
      · have hWz : ∀ s, W s 0 = γ s 0 := fun s => by simp [hW, hD0, hP.zero]
        rw [foldShift_apply_zero, foldShift_apply_zero, hWz, hWz,
          foldBump_eq_one (s := s) h.radius_pos (by linarith)]
        have h1 : γ t 0 ≤ m := h.zero_le_max hr₁.le ht htr
        have h2 : m / 2 < γ s 0 := hμγ (show dist s 0 < μ by
          rw [Real.dist_eq, sub_zero]
          linarith [min_le_left (min (μ / 2) (ζ / 2)) r₁, min_le_left (μ / 2) (ζ / 2)])
        have h3 : v * foldBump R t - v * 1 ≤ |v| := by
          rw [← mul_sub]
          refine (le_abs_self _).trans (le_of_eq_of_le (abs_mul _ _) ?_)
          refine mul_le_of_le_one_right (abs_nonneg v) (abs_le.2 ?_)
          have := foldBump_mem R t
          constructor <;> linarith [this.1, this.2]
        linarith
  have hst : IsFoldStage γ φ ρ R B z Q Φ := by
    refine ⟨?_, hQ0, ?_⟩
    · filter_upwards [hseg] with v hv
      simpa using hv 1 (right_mem_Icc.2 zero_le_one)
    · simp [hQ, hD, hL, hP.apply_zero, h.apply_zero, h.level]
  refine ⟨Q, r / 2, half_pos hr, by linarith [min_le_right (δ / 2) r₀], hst, fun s hs => ?_, ?_⟩
  · simp [hQ, hD, hL, show b s = 1 from foldBump_eq_one hr hs]
  filter_upwards [hP.foldStep h hst hd (σ := σ) (by
      filter_upwards [hseg] with v hv τ hτ
      rw [show (1 - τ) • Φ + τ • Φ = Φ by module]
      exact hv τ hτ), h.eventually_crossing (half_pos hr)] with v hstep hx
  have hsep : Separates γ ρ R σ v Q := by
    intro s hs s' hs' hlt h0 h0'
    have e : ∀ s, |s| < r / 2 → Q s 2 = z 2 + s * l 2 := fun s hs => by
      simp [hQ, hD, hL, he0, show b s = 1 from foldBump_eq_one hr hs.le]
    rw [e s (hx s hs h0).1, e s' (hx s' hs' h0').1]
    nlinarith
  exact ⟨hsep, fun hs => hstep hs hsep⟩

end IsFoldStage

/-- **The normal form.**  A fold is joined by steps to a stage which near `0` is the curve
`(x(s), z₁ + p s, z₂ - p s)` with upward framing. -/
theorem IsFold.exists_normalForm (h : IsFold γ φ ρ R B z) (hd : 0 < d) (hσ : σ ≠ 0)
    (hσ' : deriv γ 0 2 ≠ 0 → 0 < σ * deriv γ 0 2) :
    ∃ P Φ p r, p ≠ 0 ∧ 0 < r ∧ r ≤ R / 2 ∧ IsFoldStage γ φ ρ R B z P Φ ∧
      (∀ s, |s| ≤ r → P s = !₂[γ s 0, z 1 + p * s, z 2 - p * s] ∧
        Φ s = EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∧
      ∀ᶠ v in 𝓝[≠] (0 : ℝ), Separates γ ρ R σ v γ →
        Relation.EqvGen (FoldStep γ φ ρ R B z d) (v, γ, φ) (0, foldShift R v P, Φ) := by
  set e0 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he0
  set e2 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with he2
  have h0 := h.zero_mem
  have hR := h.radius_pos
  have hst := h.isFoldStage
  -- the velocity in the middle
  have hv0 : deriv γ 0 0 = 0 := by
    have h1 : IsLocalMax (fun s => γ s 0) 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds h0] with s hs
      by_cases hs0 : s = 0
      · rw [hs0]
      · rw [h.apply_zero, h.level]
        exact (h.zero_neg hs hs0).le
    rw [← (hasDerivAt_apply (h.hasDerivAt h0) 0).deriv]
    exact h1.deriv_eq_zero
  have hyh : deriv γ 0 1 ≠ 0 ∨ deriv γ 0 2 ≠ 0 := by
    obtain ⟨i, hi, hg⟩ := h.graph
    have := hg 0 h0
    fin_cases i
    exacts [absurd rfl hi, .inl this, .inr this]
  obtain ⟨w, hw1, hw2⟩ := exists_notMem_span_pair (deriv γ 0) (φ 0) e0
  have hLI := fun c : ℝ => linearIndependent_segment_of_notMem (c := c) (h.indep 0 h0)
    (linearIndependent_single_zero hyh) hw1 hw2
  -- the framing near the middle
  obtain ⟨r₁, hr₁, hr₁R, hgood⟩ : ∃ r, 0 < r ∧ r ≤ R / 2 ∧ ∀ s, |s| < r → ∀ c ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![deriv γ s, (1 - c) • φ s + c • w] := by
    obtain ⟨r, ⟨hr, hrR⟩, hall⟩ := (Eventually.and (Ioo_mem_nhdsGT (half_pos hR))
      (exists_radius_indep (hst.continuousAt_deriv h) (hst.continuousAt_framing h)
        fun c _ => (hLI c).1)).exists
    exact ⟨r, hr, hrR.le, hall⟩
  obtain ⟨φ₁, hst₁, hφ₁, hstep₁⟩ := hst.exists_reframe h hd hr₁ hr₁R hgood (σ := σ)
  obtain ⟨r₂, hr₂, hr₂₁, hgood₂⟩ : ∃ r, 0 < r ∧ r ≤ r₁ / 2 ∧ ∀ s, |s| < r →
      ∀ c ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv γ s, (1 - c) • φ₁ s + c • e0] := by
    obtain ⟨r, ⟨hr, hr'⟩, hall⟩ := (Eventually.and (Ioo_mem_nhdsGT (half_pos hr₁))
      (exists_radius_indep (hst₁.continuousAt_deriv h) (hst₁.continuousAt_framing h)
        (w := e0) fun c _ => by rw [hφ₁ 0 (by simp; linarith)]; exact (hLI c).2)).exists
    exact ⟨r, hr, hr'.le, hall⟩
  obtain ⟨φ₂, hst₂, hφ₂, hstep₂⟩ := hst₁.exists_reframe h hd hr₂ (by linarith) hgood₂ (σ := σ)
  have hφ₂' : ∀ s, |s| < r₂ / 2 → φ₂ s = e0 := fun s hs => hφ₂ s hs.le
  -- first the height moves, if it does not yet
  obtain ⟨P₃, r₃, c, hr₃, hr₃₂, hst₃, hc, hσc, hP₃, hjoin₃⟩ : ∃ P₃ r₃ c, 0 < r₃ ∧ r₃ ≤ r₂ / 2 ∧
      IsFoldStage γ φ ρ R B z P₃ φ₂ ∧ c ≠ 0 ∧ 0 < σ * c ∧ deriv P₃ 0 2 = c ∧
      ∀ᶠ v in 𝓝[≠] (0 : ℝ), Separates γ ρ R σ v γ → Separates γ ρ R σ v P₃ ∧
        Relation.EqvGen (FoldStep γ φ ρ R B z d) (0, foldShift R v γ, φ₂)
          (0, foldShift R v P₃, φ₂) := by
    by_cases hH : deriv γ 0 2 = 0
    · have hY : deriv γ 0 1 ≠ 0 := hyh.resolve_right (not_not_intro hH)
      set c := σ * |deriv γ 0 1| with hc
      obtain ⟨Q, r, hr, hrr, hQ, hlin, hjoin⟩ := hst₂.exists_linear h hd (half_pos hr₂)
        (by linarith) hφ₂' (i := 1) (l := !₂[0, deriv γ 0 1, c]) (σ := σ) (by decide) (by simp)
        (by simp) (by simpa using hY) (by
          simp [hc, ← mul_assoc]
          exact mul_pos (mul_self_pos.2 hσ) (abs_pos.2 hY))
      have hQ2 : deriv Q 0 2 = c := by
        have heq : (fun s => Q s 2) =ᶠ[𝓝 0] fun s => z 2 + s * c := by
          filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
            (show |(0 : ℝ)| < r by simpa using hr)] with s hs
          simp [hlin s (le_of_lt hs)]
        rw [← (hasDerivAt_apply (hQ.hasDerivAt h0) 2).deriv, heq.deriv_eq,
          (((hasDerivAt_id' (0 : ℝ)).mul_const c).const_add (z 2)).deriv, one_mul]
      refine ⟨Q, r, c, hr, hrr, hQ, mul_ne_zero hσ (abs_ne_zero.2 hY), ?_, hQ2, ?_⟩
      · rw [hc, ← mul_assoc]
        exact mul_pos (mul_self_pos.2 hσ) (abs_pos.2 hY)
      · filter_upwards [hjoin] with v hv hs
        exact ⟨hv.1, .rel _ _ (hv.2 hs)⟩
    · exact ⟨γ, r₂ / 2, deriv γ 0 2, half_pos hr₂, le_rfl, hst₂, hH, hσ' hH, rfl,
        Eventually.of_forall fun v hs => ⟨hs, .refl _⟩⟩
  -- then both are linear
  obtain ⟨P₄, r₄, hr₄, hr₄₃, hst₄, hlin, hjoin₄⟩ := hst₃.exists_linear h hd hr₃
    (by linarith) (fun s hs => hφ₂' s (hs.trans_le hr₃₂)) (i := 2) (l := !₂[0, -c, c]) (σ := σ)
    (by decide) (by simp) (by simpa using hP₃.symm) (by simpa using hc) (by simpa using hσc)
  -- at last the framing is upward
  have hvel : ∀ s, |s| < r₄ → deriv P₄ s 1 = -c := by
    intro s hs
    have hsI : s ∈ Ioo (-ρ) ρ := by
      obtain ⟨a, b⟩ := abs_lt.1 hs
      exact ⟨by linarith [h.lt], by linarith [h.lt]⟩
    have heq : (fun t => P₄ t 1) =ᶠ[𝓝 s] fun t => z 1 + t * -c := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hs] with t ht
      simp [hlin t (le_of_lt ht)]
    rw [← (hasDerivAt_apply (hst₄.hasDerivAt hsI) 1).deriv, heq.deriv_eq,
      (((hasDerivAt_id' s).mul_const (-c)).const_add (z 1)).deriv, one_mul]
  obtain ⟨Φ, hst₅, hΦ, hstep₅⟩ := hst₄.exists_reframe h hd hr₄ (by linarith) (w := e2) (σ := σ)
    fun s hs k hk => by
      rw [hφ₂' s (hs.trans_le (hr₄₃.trans hr₃₂))]
      refine linearIndependent_of_one_ne_zero (by rw [hvel s hs]; exact neg_ne_zero.2 hc) ?_
        (by simp [he0, he2])
      intro hz
      have h1 : (1 - k) = 0 := by simpa [he0, he2] using congrArg (fun w : Coords => w 0) hz
      have h2 : k = 0 := by simpa [he0, he2] using congrArg (fun w : Coords => w 2) hz
      linarith
  refine ⟨P₄, Φ, -c, r₄ / 2, neg_ne_zero.2 hc, half_pos hr₄, by linarith, hst₅,
    fun s hs => ⟨?_, hΦ s hs⟩, ?_⟩
  · rw [hlin s (by linarith)]
    ext j
    fin_cases j <;> simp [h.level] <;> ring
  filter_upwards [h.foldStep_base hd (σ := σ), hstep₁, hstep₂, hjoin₃, hjoin₄, hstep₅]
    with v b₀ b₁ b₂ b₃ b₄ b₅ hsep
  obtain ⟨hsep₃, hj₃⟩ := b₃ hsep
  exact ((((Relation.EqvGen.rel _ _ (b₀ hsep)).trans _ _ _ (.rel _ _ (b₁ hsep))).trans _ _ _
    (.rel _ _ (b₂ hsep))).trans _ _ _ hj₃).trans _ _ _
    ((Relation.EqvGen.rel _ _ (b₄.2 hsep₃)).trans _ _ _ (.rel _ _ (b₅ b₄.1)))

end Skein.SLnCut
