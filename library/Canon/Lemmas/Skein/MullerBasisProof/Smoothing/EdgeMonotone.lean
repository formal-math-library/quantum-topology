/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The long edges of a band with connected fibres

Let `g` embed a rectangle or a strip `J × [-1, 1]` of the plane into the plane, smoothly, in such
a way that the part of the image on every vertical line is an interval.  A point of a long edge at
which the first coordinate is regular along the edge is then an end of the interval on its
vertical line, so no vertical line contains three such points, and, by Sard's lemma, the first
coordinate is monotone along the two long edges.

## Main statements

* `Skein.MullerSmoothing.le_or_le_of_deriv_edge_ne_zero`: a regular point of a long edge is an
  end of its fibre.
* `Skein.MullerSmoothing.monotoneOn_edge`: monotonicity for a rectangle.
* `Skein.MullerSmoothing.monotone_edge_of_periodic`: monotonicity for a strip of degree one.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff

noncomputable section

namespace Skein.MullerSmoothing

variable {g : ℝ × ℝ → ℝ × ℝ} {J : Set ℝ}

/-- A continuous injective function on an interval with values in `[-1, 1]` does not take one of
the values `1`, `-1` inside the interval. -/
theorem false_of_injOn_of_abs_eq_one {φ : ℝ → ℝ} {a m b : ℝ} (ham : a < m) (hmb : m < b)
    (hc : ContinuousOn φ (Icc a b)) (hi : InjOn φ (Icc a b))
    (hr : ∀ y ∈ Icc a b, φ y ∈ Icc (-1 : ℝ) 1) (hm : |φ m| = 1) : False := by
  have hab : a ≤ b := (ham.trans hmb).le
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hm' : m ∈ Icc a b := ⟨ham.le, hmb.le⟩
  have h1 := hr a ha
  have h2 := hr b hb
  rcases hc.strictMonoOn_of_injOn_Icc' hab hi with h | h <;>
    rcases (abs_eq zero_le_one).1 hm with e | e
  · linarith [h hm' hb hmb, h2.2]
  · linarith [h ha hm' ham, h1.1]
  · linarith [h ha hm' ham, h1.2]
  · linarith [h hm' hb hmb, h2.1]

/-- **A regular point of a long edge is an end of its fibre.** -/
theorem le_or_le_of_deriv_edge_ne_zero (hg : ContDiffOn ℝ 1 g (J ×ˢ Icc (-1 : ℝ) 1))
    (hinj : InjOn g (J ×ˢ Icc (-1 : ℝ) 1))
    (hconn : ∀ X, ((fun p => (g p).2) ''
      {p ∈ J ×ˢ Icc (-1 : ℝ) 1 | (g p).1 = X}).OrdConnected)
    {ε : ℝ} (hε : |ε| = 1) {t : ℝ} (ht : J ∈ 𝓝 t)
    (hcpt : IsCompact {p ∈ J ×ˢ Icc (-1 : ℝ) 1 | (g p).1 = (g (t, ε)).1})
    (hd : deriv (fun τ => (g (τ, ε)).1) t ≠ 0) :
    (∀ p ∈ J ×ˢ Icc (-1 : ℝ) 1, (g p).1 = (g (t, ε)).1 → (g p).2 ≤ (g (t, ε)).2) ∨
      ∀ p ∈ J ×ˢ Icc (-1 : ℝ) 1, (g p).1 = (g (t, ε)).1 → (g (t, ε)).2 ≤ (g p).2 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨p₁, hp₁, hX₁, hlt₁⟩, p₂, hp₂, hX₂, hlt₂⟩ := hcon
  obtain ⟨r, hr, hrJ⟩ : ∃ r, 0 < r ∧ Icc (t - r) (t + r) ⊆ J := by
    obtain ⟨r, hr, hrJ⟩ := Metric.mem_nhds_iff.1 ht
    refine ⟨r / 2, half_pos hr, fun x hx => hrJ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hεI : ε ∈ Icc (-1 : ℝ) 1 := abs_le.1 hε.le
  set K' : Set (ℝ × ℝ) := Icc (t - r) (t + r) ×ˢ Icc (-1 : ℝ) 1 with hK'
  have hK'K : K' ⊆ J ×ˢ Icc (-1 : ℝ) 1 := prod_mono hrJ Subset.rfl
  have hu : UniqueDiffOn ℝ K' :=
    (uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc (by norm_num))
  have hf : ContDiffOn ℝ 1 (fun p => (g p).1) K' := (hg.mono hK'K).fst
  -- the partial derivative along the band
  have hline : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ τ ∈ Ioo (t - r) (t + r),
      HasDerivAt (fun τ' => (g (τ', s)).1)
        (fderivWithin ℝ (fun p => (g p).1) K' (τ, s) (1, 0)) τ := by
    intro s hs τ hτ
    have h1 := ((hf.differentiableOn (by simp)) (τ, s)
      ⟨Ioo_subset_Icc_self hτ, hs⟩).hasFDerivWithinAt
    have h0 : HasDerivAt (fun τ' : ℝ => (τ', s)) ((1 : ℝ), (0 : ℝ)) τ :=
      (hasDerivAt_id τ).prodMk (hasDerivAt_const τ s)
    have h2 : MapsTo (fun τ' : ℝ => (τ', s)) (Icc (t - r) (t + r)) K' := fun τ' hτ' => ⟨hτ', hs⟩
    exact (h1.comp_hasDerivWithinAt τ h0.hasDerivWithinAt h2).hasDerivAt
      (Icc_mem_nhds hτ.1 hτ.2)
  have hDc : ContinuousOn (fun p => fderivWithin ℝ (fun q => (g q).1) K' p (1, 0)) K' :=
    (hf.continuousOn_fderivWithin hu le_rfl).clm_apply continuousOn_const
  have he : (t, ε) ∈ K' := ⟨⟨by linarith, by linarith⟩, hεI⟩
  have hDe : fderivWithin ℝ (fun q => (g q).1) K' (t, ε) (1, 0) ≠ 0 := by
    rw [← (hline ε hεI t ⟨by linarith, by linarith⟩).deriv]
    exact hd
  obtain ⟨δ₀, hδ₀, hδ₀D⟩ := Metric.mem_nhdsWithin_iff.1 ((hDc (t, ε) he).eventually_ne hDe)
  obtain ⟨δ, hδ, hδr, hδδ⟩ : ∃ δ, 0 < δ ∧ δ < r ∧ δ < δ₀ :=
    ⟨min r δ₀ / 2, half_pos (lt_min hr hδ₀), by linarith [min_le_left r δ₀],
      by linarith [min_le_right r δ₀]⟩
  set L : Set (ℝ × ℝ) := {p ∈ J ×ˢ Icc (-1 : ℝ) 1 | (g p).1 = (g (t, ε)).1} with hL
  have hinjL : InjOn (fun p => (g p).2) L := fun p hp q hq hpq =>
    hinj hp.1 hq.1 (Prod.ext (hp.2.trans hq.2.symm) hpq)
  have hcont : ContinuousOn (fun p => (g p).2) L :=
    (ContDiffOn.snd hg).continuousOn.mono fun p hp => hp.1
  have heL : (t, ε) ∈ L := ⟨hK'K he, rfl⟩
  -- the height is not attained away from the point
  have hfar : IsClosed ((fun p => (g p).2) '' (L ∩ {p | δ ≤ dist p (t, ε)})) :=
    ((hcpt.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
      ).image_of_continuousOn (hcont.mono inter_subset_left)).isClosed
  have hnot : (g (t, ε)).2 ∉ (fun p => (g p).2) '' (L ∩ {p | δ ≤ dist p (t, ε)}) := by
    rintro ⟨p, ⟨hpL, hpd⟩, hpe⟩
    rw [mem_ofPred_eq, hinjL hpL heL hpe, dist_self] at hpd
    linarith
  obtain ⟨ρ₀, hρ₀, hρ₀b⟩ := Metric.mem_nhds_iff.1 (hfar.isOpen_compl.mem_nhds hnot)
  set h₀ := (g (t, ε)).2 with hh₀
  obtain ⟨ρ, hρ, hρb, hρ₁, hρ₂⟩ : ∃ ρ, 0 < ρ ∧ ρ < ρ₀ ∧ (g p₂).2 ≤ h₀ - ρ ∧ h₀ + ρ ≤ (g p₁).2 := by
    refine ⟨min (ρ₀ / 2) (min (h₀ - (g p₂).2) ((g p₁).2 - h₀)), lt_min (half_pos hρ₀)
      (lt_min (sub_pos.2 hlt₂) (sub_pos.2 hlt₁)), ?_, ?_, ?_⟩
    · linarith [min_le_left (ρ₀ / 2) (min (h₀ - (g p₂).2) ((g p₁).2 - h₀))]
    · linarith [(min_le_right (ρ₀ / 2) (min (h₀ - (g p₂).2) ((g p₁).2 - h₀))).trans
        (min_le_left _ _)]
    · linarith [(min_le_right (ρ₀ / 2) (min (h₀ - (g p₂).2) ((g p₁).2 - h₀))).trans
        (min_le_right _ _)]
  -- the part of the fibre with heights near that of the point
  set A : Set (ℝ × ℝ) := L ∩ {p | (g p).2 ∈ Icc (h₀ - ρ) (h₀ + ρ)} with hA
  have hAc : IsCompact A :=
    hcpt.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hcpt.isClosed isClosed_Icc)
      inter_subset_left
  have hAimg : (fun p => (g p).2) '' A = Icc (h₀ - ρ) (h₀ + ρ) := by
    refine Subset.antisymm (image_subset_iff.2 fun p hp => hp.2) fun y hy => ?_
    obtain ⟨p, hpL, rfl⟩ := (hconn (g (t, ε)).1).out ⟨p₂, ⟨hp₂, hX₂⟩, rfl⟩
      ⟨p₁, ⟨hp₁, hX₁⟩, rfl⟩ ⟨hρ₁.trans hy.1, hy.2.trans hρ₂⟩
    exact ⟨p, ⟨hpL, hy⟩, rfl⟩
  have hnear : ∀ p ∈ A, dist p (t, ε) < δ := by
    intro p hp
    by_contra hge
    refine hρ₀b ?_ ⟨p, ⟨hp.1, not_lt.1 hge⟩, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hp.2.1, hp.2.2]
  have hinjA : InjOn Prod.snd A := by
    intro p hp q hq hpq
    by_contra hne
    wlog hlt : p.1 < q.1 generalizing p q
    · refine this hq hp hpq.symm (Ne.symm hne) ((not_lt.1 hlt).lt_of_ne fun e => ?_)
      exact hne (Prod.ext e.symm hpq)
    have hb : ∀ z ∈ A, |z.1 - t| < δ ∧ |z.2 - ε| < δ := fun z hz => by
      have := hnear z hz
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at this
      exact this
    obtain ⟨hbp, hbp2⟩ := hb p hp
    obtain ⟨hbq, -⟩ := hb q hq
    rw [abs_lt] at hbp hbq
    have hsub : ∀ τ ∈ Icc p.1 q.1, τ ∈ Ioo (t - r) (t + r) := fun τ hτ =>
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    obtain ⟨τ, hτ, hτ0⟩ := exists_hasDerivAt_eq_zero hlt
      (fun τ hτ => ((hline p.2 hp.1.1.2 τ (hsub τ hτ)).continuousAt).continuousWithinAt)
      (by
        show (g (p.1, p.2)).1 = (g (q.1, p.2)).1
        rw [show p.2 = q.2 from hpq]
        conv_lhs => rw [show q.2 = p.2 from hpq.symm]
        exact (show (g p).1 = _ from hp.1.2).trans hq.1.2.symm)
      (fun τ hτ => hline p.2 hp.1.1.2 τ (hsub τ (Ioo_subset_Icc_self hτ)))
    refine hδ₀D (show (τ, p.2) ∈ Metric.ball (t, ε) δ₀ ∩ K' from
      ⟨?_, Ioo_subset_Icc_self (hsub τ (Ioo_subset_Icc_self hτ)), hp.1.1.2⟩) hτ0
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    refine ⟨?_, hbp2.trans hδδ⟩
    rw [abs_lt]
    constructor <;> linarith [hτ.1, hτ.2]
  -- the inverse of the height on this part
  have : CompactSpace A := isCompact_iff_compactSpace.1 hAc
  let F : A → Icc (h₀ - ρ) (h₀ + ρ) := fun p => ⟨(g p.1).2, p.2.2⟩
  have hFb : Function.Bijective F := by
    refine ⟨fun p q hpq => Subtype.ext (hinjL p.2.1 q.2.1 (congrArg Subtype.val hpq)), fun y => ?_⟩
    obtain ⟨p, hp, hpy⟩ := hAimg.symm.subset y.2
    exact ⟨⟨p, hp⟩, Subtype.ext hpy⟩
  have hFc : Continuous F := Continuous.subtype_mk
    (continuousOn_iff_continuous_domRestrict.1 (hcont.mono inter_subset_left)) _
  let G := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hFb) hFc
  have hab : h₀ - ρ ≤ h₀ + ρ := by linarith
  let φ : ℝ → ℝ := fun y => (G.symm (projIcc _ _ hab y)).1.2
  have hφ : Continuous φ :=
    continuous_snd.comp (continuous_subtype_val.comp (G.symm.continuous.comp continuous_projIcc))
  refine false_of_injOn_of_abs_eq_one (a := h₀ - ρ) (b := h₀ + ρ) (m := h₀)
      (by linarith) (by linarith) hφ.continuousOn
    (fun y hy z hz hyz => ?_) (fun y _ => (G.symm (projIcc _ _ hab y)).2.1.1.2) ?_
  · have h1 : G.symm (projIcc _ _ hab y) = G.symm (projIcc _ _ hab z) :=
      Subtype.ext (hinjA (G.symm _).2 (G.symm _).2 hyz)
    simpa [projIcc_of_mem hab hy, projIcc_of_mem hab hz] using G.symm.injective h1
  · have h2 : (t, ε) ∈ A := ⟨heL, by constructor <;> linarith⟩
    have h3 : G ⟨(t, ε), h2⟩ = projIcc _ _ hab h₀ := by
      rw [projIcc_of_mem hab h2.2]
      rfl
    show |(G.symm (projIcc _ _ hab h₀)).1.2| = 1
    rw [← h3, G.symm_apply_apply]
    exact hε

/-- A fibre has at most two regular points on the long edges. -/
theorem false_of_three_edge_points (hg : ContDiffOn ℝ 1 g (J ×ˢ Icc (-1 : ℝ) 1))
    (hinj : InjOn g (J ×ˢ Icc (-1 : ℝ) 1))
    (hconn : ∀ X, ((fun p => (g p).2) ''
      {p ∈ J ×ˢ Icc (-1 : ℝ) 1 | (g p).1 = X}).OrdConnected)
    {X : ℝ} (hcpt : IsCompact {p ∈ J ×ˢ Icc (-1 : ℝ) 1 | (g p).1 = X})
    (τ ε : Fin 3 → ℝ) (hε : ∀ i, |ε i| = 1) (hτ : ∀ i, J ∈ 𝓝 (τ i))
    (hX : ∀ i, (g (τ i, ε i)).1 = X) (hd : ∀ i, deriv (fun x => (g (x, ε i)).1) (τ i) ≠ 0)
    (hne : Function.Injective fun i => (τ i, ε i)) : False := by
  have hK : ∀ i, (τ i, ε i) ∈ J ×ˢ Icc (-1 : ℝ) 1 := fun i =>
    ⟨mem_of_mem_nhds (hτ i), abs_le.1 (hε i).le⟩
  have hval : Function.Injective fun i => (g (τ i, ε i)).2 := fun i j hij =>
    hne (hinj (hK i) (hK j) (Prod.ext ((hX i).trans (hX j).symm) hij))
  have hext : ∀ i, (∀ j, (g (τ j, ε j)).2 ≤ (g (τ i, ε i)).2) ∨
      ∀ j, (g (τ i, ε i)).2 ≤ (g (τ j, ε j)).2 := by
    intro i
    rcases le_or_le_of_deriv_edge_ne_zero hg hinj hconn (hε i) (hτ i)
      (by rw [hX i]; exact hcpt) (hd i) with h | h
    · exact Or.inl fun j => h _ (hK j) ((hX j).trans (hX i).symm)
    · exact Or.inr fun j => h _ (hK j) ((hX j).trans (hX i).symm)
  have h01 : (g (τ 0, ε 0)).2 ≠ (g (τ 1, ε 1)).2 := fun h => absurd (hval h) (by decide)
  have h02 : (g (τ 0, ε 0)).2 ≠ (g (τ 2, ε 2)).2 := fun h => absurd (hval h) (by decide)
  have h12 : (g (τ 1, ε 1)).2 ≠ (g (τ 2, ε 2)).2 := fun h => absurd (hval h) (by decide)
  rcases hext 0 with a | a <;> rcases hext 1 with b | b <;> rcases hext 2 with c | c <;>
    rcases lt_trichotomy (g (τ 0, ε 0)).2 (g (τ 1, ε 1)).2 with e | e | e <;>
    first
      | exact h01 e
      | exact absurd (a 1) (by linarith)
      | exact absurd (b 0) (by linarith)
      | exact h01 (le_antisymm (by linarith [a 1, b 0]) (by linarith [a 1, b 0]))
      | exact h02 (le_antisymm (by linarith [a 2, c 0]) (by linarith [a 2, c 0]))
      | exact h12 (le_antisymm (by linarith [b 2, c 1]) (by linarith [b 2, c 1]))

/-- Every nonempty open interval contains a regular value of two functions which are
differentiable on an open set of the line. -/
theorem exists_mem_Ioo_regular {u v : ℝ → ℝ} {O : Set ℝ}
    (hu : ∀ s ∈ O, DifferentiableAt ℝ u s) (hv : ∀ s ∈ O, DifferentiableAt ℝ v s)
    {a b : ℝ} (hab : a < b) :
    ∃ X ∈ Ioo a b, ∀ s ∈ O, (u s = X → deriv u s ≠ 0) ∧ (v s = X → deriv v s ≠ 0) := by
  have key : ∀ w : ℝ → ℝ, (∀ s ∈ O, DifferentiableAt ℝ w s) →
      volume (w '' {s | s ∈ O ∧ deriv w s = 0}) = 0 := fun w hw =>
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
      (fun s hs => by
        have hd := (hw s hs.1).hasDerivAt
        rw [hs.2] at hd
        simpa using hd.hasFDerivAt.hasFDerivWithinAt (s := {s | s ∈ O ∧ deriv w s = 0}))
      (fun s _ => by simp)
  have hnull := measure_union_null (key u hu) (key v hv)
  by_contra hcon
  push Not at hcon
  have hsub : Ioo a b ⊆ u '' {s | s ∈ O ∧ deriv u s = 0} ∪ v '' {s | s ∈ O ∧ deriv v s = 0} := by
    intro X hX
    obtain ⟨s, hs, h⟩ := hcon X hX
    by_cases hus : u s = X ∧ deriv u s = 0
    · exact Or.inl ⟨s, ⟨hs, hus.2⟩, hus.1⟩
    · obtain ⟨hvs, hv0⟩ := h fun e e0 => hus ⟨e, e0⟩
      exact Or.inr ⟨s, ⟨hs, hv0⟩, hvs⟩
  have h := measure_mono (μ := volume) hsub
  rw [hnull, Real.volume_Ioo, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
  linarith

/-- **The first coordinate is monotone along the long edges of a rectangle.**  The map `g`
embeds `[0, 1] × [-1, 1]`, its first coordinate has values in `[0, 1]` and is `0` at `t = 0` and
`1` at `t = 1`, and every vertical line meets the image in an interval. -/
theorem monotoneOn_edge (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hinj : InjOn g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (hconn : ∀ X, ((fun p => (g p).2) ''
      {p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 | (g p).1 = X}).OrdConnected)
    (hr : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (g p).1 ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ s ∈ Icc (-1 : ℝ) 1, (g (0, s)).1 = 0) (h1 : ∀ s ∈ Icc (-1 : ℝ) 1, (g (1, s)).1 = 1)
    {ε : ℝ} (hε : |ε| = 1) : MonotoneOn (fun t => (g (t, ε)).1) (Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ h12
  by_contra hlt
  rw [not_le] at hlt
  have hI : ∀ {e : ℝ}, |e| = 1 → e ∈ Icc (-1 : ℝ) 1 := fun he => abs_le.1 he.le
  have hε' : |-ε| = 1 := by rwa [abs_neg]
  have hcont : ∀ {e : ℝ}, |e| = 1 → ContinuousOn (fun t => (g (t, e)).1) (Icc 0 1) := fun he =>
    (ContDiffOn.fst hg).continuousOn.comp (by fun_prop) fun t ht => ⟨ht, hI he⟩
  have hdiff : ∀ {e : ℝ}, |e| = 1 → ∀ s ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (fun t => (g (t, e)).1) s := fun {e} he s hs =>
    ((((ContDiffOn.fst hg).differentiableOn (by simp)) (s, e) ⟨Ioo_subset_Icc_self hs,
        hI he⟩).comp s
      (f := fun t : ℝ => (t, e)) (by fun_prop) fun t ht => ⟨ht, hI he⟩).differentiableAt
        (Icc_mem_nhds hs.1 hs.2)
  obtain ⟨X, hX, hreg⟩ := exists_mem_Ioo_regular (hdiff hε) (hdiff hε') hlt
  have hX0 : 0 < X := (hr _ ⟨ht₂, hI hε⟩).1.trans_lt hX.1
  have hX1 : X < 1 := hX.2.trans_le (hr _ ⟨ht₁, hI hε⟩).2
  -- the two hits on the edge and the hit on the other edge
  obtain ⟨τ₁, hτ₁, hτ₁X⟩ := intermediate_value_Ioo ht₁.1
    ((hcont hε).mono (Icc_subset_Icc le_rfl ht₁.2)) ⟨by rw [h0 ε (hI hε)]; exact hX0, hX.2⟩
  obtain ⟨τ₂, hτ₂, hτ₂X⟩ := intermediate_value_Ioo' h12
    ((hcont hε).mono (Icc_subset_Icc ht₁.1 ht₂.2)) hX
  obtain ⟨τ₃, hτ₃, hτ₃X⟩ := intermediate_value_Ioo zero_le_one (hcont hε')
    ⟨by rw [h0 _ (hI hε')]; exact hX0, by rw [h1 _ (hI hε')]; exact hX1⟩
  have m₁ : τ₁ ∈ Ioo (0 : ℝ) 1 := ⟨hτ₁.1, hτ₁.2.trans_le ht₁.2⟩
  have m₂ : τ₂ ∈ Ioo (0 : ℝ) 1 := ⟨ht₁.1.trans_lt hτ₂.1, hτ₂.2.trans_le ht₂.2⟩
  refine false_of_three_edge_points hg hinj hconn ?_ ![τ₁, τ₂, τ₃] ![ε, ε, -ε] ?_ ?_ (X := X)
    ?_ ?_ ?_
  · exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      ((ContDiffOn.fst hg).continuousOn.preimage_isClosed_of_isClosed
          (isClosed_Icc.prod isClosed_Icc)
        isClosed_singleton) fun p hp => hp.1
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i
    exacts [Icc_mem_nhds m₁.1 m₁.2, Icc_mem_nhds m₂.1 m₂.2, Icc_mem_nhds hτ₃.1 hτ₃.2]
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i
    exacts [(hreg τ₁ m₁).1 hτ₁X, (hreg τ₂ m₂).1 hτ₂X, (hreg τ₃ hτ₃).2 hτ₃X]
  · have hne : ε ≠ -ε := fun e => by
      have : ε = 0 := by linarith
      simp [this] at hε
    intro i j hij
    have : τ₁ ≠ τ₂ := (hτ₁.2.trans hτ₂.1).ne
    fin_cases i <;> fin_cases j <;> simp_all

/-- **The first coordinate is monotone along the long edges of a strip of degree one.**  The map
`g` embeds the strip `ℝ × [-1, 1]`, commuting with the translations by `(1, 0)` on both sides,
and every vertical line meets the image in an interval. -/
theorem monotone_edge_of_periodic (hg : ContDiffOn ℝ 1 g (univ ×ˢ Icc (-1 : ℝ) 1))
    (hinj : InjOn g (univ ×ˢ Icc (-1 : ℝ) 1))
    (hper : ∀ t : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, g (t + 1, s) = g (t, s) + (1, 0))
    (hcpt : ∀ X, IsCompact {p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 | (g p).1 = X})
    (hconn : ∀ X, ((fun p => (g p).2) ''
      {p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 | (g p).1 = X}).OrdConnected)
    {ε : ℝ} (hε : |ε| = 1) : Monotone fun t => (g (t, ε)).1 := by
  have hI : ∀ {e : ℝ}, |e| = 1 → e ∈ Icc (-1 : ℝ) 1 := fun he => abs_le.1 he.le
  have hε' : |-ε| = 1 := by rwa [abs_neg]
  have hcont : ∀ {e : ℝ}, |e| = 1 → Continuous fun t => (g (t, e)).1 := fun he =>
    (ContDiffOn.fst hg).continuousOn.comp_continuous (by fun_prop) fun t => ⟨mem_univ t, hI he⟩
  have hdiff : ∀ {e : ℝ}, |e| = 1 → ∀ s ∈ (univ : Set ℝ),
      DifferentiableAt ℝ (fun t => (g (t, e)).1) s := fun {e} he s _ =>
    ((((ContDiffOn.fst hg).differentiableOn (by simp)) (s, e) ⟨mem_univ s, hI he⟩).comp s
      (f := fun t : ℝ => (t, e)) (by fun_prop) fun t _ => ⟨mem_univ t, hI he⟩).differentiableAt
        Filter.univ_mem
  have hnat : ∀ {e : ℝ}, |e| = 1 → ∀ t : ℝ, ∀ k : ℤ,
      (g (t + k, e)).1 = (g (t, e)).1 + k := by
    intro e he t k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have := congrArg Prod.fst (hper (t + k) e (hI he))
      simp only [Prod.fst_add] at this
      push_cast
      rw [← add_assoc, this]
      push_cast at ih
      linarith
    | pred k ih =>
      have := congrArg Prod.fst (hper (t + ((-k - 1 : ℤ) : ℝ)) e (hI he))
      simp only [Prod.fst_add] at this
      push_cast at ih this ⊢
      rw [show t + (-(k : ℝ) - 1) + 1 = t + -(k : ℝ) by ring] at this
      linarith
  intro t₁ t₂ h12
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨X, hX, hreg⟩ := exists_mem_Ioo_regular (hdiff hε) (hdiff hε') hlt
  obtain ⟨τ₁, hτ₁, hτ₁X⟩ := intermediate_value_Ioo' h12 (hcont hε).continuousOn hX
  -- a hit after `t₂`
  obtain ⟨k, hk, hkX⟩ : ∃ k : ℤ, t₂ ≤ t₁ + k ∧ X < (g (t₁ + k, ε)).1 := by
    obtain ⟨k, hk⟩ := exists_nat_ge (max (t₂ - t₁) 0)
    have h1 := (le_max_left (t₂ - t₁) 0).trans hk
    refine ⟨k, by push_cast; linarith, ?_⟩
    rw [hnat hε]
    push_cast
    linarith [hX.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  obtain ⟨τ₂, hτ₂, hτ₂X⟩ := intermediate_value_Ioo hk (hcont hε).continuousOn ⟨hX.1, hkX⟩
  obtain ⟨τ₃, hτ₃⟩ : ∃ τ, (g (τ, -ε)).1 = X := by
    obtain ⟨n, hn⟩ := exists_nat_ge |X - (g (0, -ε)).1|
    have h1 := abs_le.1 hn
    have h2 := hnat hε' 0 (-n : ℤ)
    have h3 := hnat hε' 0 (n : ℤ)
    push_cast at h2 h3
    rw [zero_add] at h2 h3
    exact mem_range.1 (intermediate_value_univ (-(n : ℝ)) n (hcont hε')
      ⟨by linarith, by linarith⟩)
  refine false_of_three_edge_points hg hinj hconn (hcpt X) ![τ₁, τ₂, τ₃] ![ε, ε, -ε] ?_ ?_
    ?_ ?_ ?_
  · intro i
    fin_cases i <;> assumption
  · exact fun i => Filter.univ_mem
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i
    exacts [(hreg τ₁ trivial).1 hτ₁X, (hreg τ₂ trivial).1 hτ₂X, (hreg τ₃ trivial).2 hτ₃]
  · have hne : ε ≠ -ε := fun e => by
      have : ε = 0 := by linarith
      simp [this] at hε
    intro i j hij
    have : τ₁ ≠ τ₂ := (hτ₁.2.trans hτ₂.1).ne
    fin_cases i <;> fin_cases j <;> simp_all

end Skein.MullerSmoothing
