/-
Regions of a flow carried onto one another along the orbits.
-/
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.Manifold.SmoothRoot
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Regions of a flow with the same orbits

An open set that the flow carries into itself, strictly from its closure, has corners in general.
If it has a smooth non-negative function that decreases along the orbits and tends to infinity at
the frontier, two such sets that are reached by the same orbits are diffeomorphic along the
orbits, by a map continuous up to the frontiers: a point `x` of the first goes to `φ t x` for the
only `t` with `t + e x = e' (φ t x)`.  No smoothing of the frontiers is needed.

## Main definitions

* `Manifold.IsShiftRegion`: such a set with such a function.

## Main results

* `Manifold.IsShiftRegion.exists_shift`.
-/

open Filter Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An open set into which the flow carries its closure in positive time, with a smooth
non-negative function on it that decreases along the orbits and has closed sublevels. -/
structure IsShiftRegion (I : ModelWithCorners ℝ E H) (φ : ℝ → M → M) (A : Set M) (e : M → ℝ) :
    Prop where
  /-- The set is open. -/
  isOpen : IsOpen A
  /-- The function is smooth on it. -/
  smooth : ContMDiffOn I 𝓘(ℝ) ∞ e A
  /-- The function is not negative. -/
  nonneg : ∀ x ∈ A, 0 ≤ e x
  /-- Positive times carry the closure into the set. -/
  flow_mem : ∀ x ∈ closure A, ∀ t : ℝ, 0 < t → φ t x ∈ A
  /-- The function decreases along the orbits. -/
  antitone : ∀ x ∈ A, ∀ t : ℝ, 0 ≤ t → e (φ t x) ≤ e x
  /-- The sublevels are closed. -/
  isClosed_le : ∀ C : ℝ, IsClosed {x | x ∈ A ∧ e x ≤ C}

variable {φ : ℝ → M → M} {A B : Set M} {a b : M → ℝ} {x : M} {s t : ℝ}

/-- The difference that vanishes at the time of the shift. -/
private def shiftGap (φ : ℝ → M → M) (a b : M → ℝ) (t : ℝ) (x : M) : ℝ := t + a x - b (φ t x)

open Classical in
/-- The time of the shift: the root of the gap, or the time of entry for a point of the
frontier. -/
private def shiftTime (φ : ℝ → M → M) (A B : Set M) (a b : M → ℝ) (x : M) : ℝ :=
  if x ∈ A then Classical.epsilon fun t => φ t x ∈ B ∧ shiftGap φ a b t x = 0
  else sInf {t | φ t x ∈ B}

namespace IsShiftRegion

variable (hc : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => φ p.1 p.2)
  (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
  (hA : IsShiftRegion I φ A a) (hB : IsShiftRegion I φ B b)

omit [TopologicalSpace M] in
include hadd in
private theorem flow_eq_flow_sub (s t : ℝ) (x : M) : φ t x = φ (t - s) (φ s x) := by
  rw [← hadd, sub_add_cancel]

include hadd hB in
private theorem flow_mem_of_le (hs : φ s x ∈ B) (hst : s ≤ t) : φ t x ∈ B := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact hs
  · rw [flow_eq_flow_sub hadd s t x]
    exact hB.flow_mem _ (subset_closure hs) _ (sub_pos.2 hlt)

include hadd hB in
private theorem add_le_shiftGap (hs : φ s x ∈ B) (hst : s ≤ t) :
    shiftGap φ a b s x + (t - s) ≤ shiftGap φ a b t x := by
  have h := hB.antitone _ hs (t - s) (sub_nonneg.2 hst)
  rw [← flow_eq_flow_sub hadd s t x] at h
  unfold shiftGap
  linarith

include hc in
private theorem continuous_flow_time (x : M) : Continuous fun t : ℝ => φ t x :=
  hc.continuous.comp (continuous_id.prodMk continuous_const)

include hc in
private theorem continuous_flow_point (t : ℝ) : Continuous fun x : M => φ t x :=
  hc.continuous.comp (continuous_const.prodMk continuous_id)

include hc hadd hB in
private theorem exists_root (hne : ∃ t, φ t x ∈ B) :
    ∃ t, φ t x ∈ B ∧ shiftGap φ a b t x = 0 := by
  obtain ⟨t₁, ht₁⟩ := hne
  set K := |shiftGap φ a b t₁ x|
  have hK : t₁ ≤ t₁ + K := le_add_of_nonneg_right (abs_nonneg _)
  have hup : 0 ≤ shiftGap φ a b (t₁ + K) x := by
    have := add_le_shiftGap hadd hB (a := a) ht₁ hK
    have := neg_abs_le (shiftGap φ a b t₁ x)
    linarith
  obtain ⟨t₂, ht₂, ht₂le, hdown⟩ :
      ∃ t₂, φ t₂ x ∈ B ∧ t₂ ≤ t₁ + K ∧ shiftGap φ a b t₂ x ≤ 0 := by
    by_cases hall : ∀ t, φ t x ∈ B
    · refine ⟨t₁ - K, hall _, by linarith [abs_nonneg (shiftGap φ a b t₁ x)], ?_⟩
      have := add_le_shiftGap hadd hB (a := a) (hall (t₁ - K))
        (by linarith [abs_nonneg (shiftGap φ a b t₁ x)] : t₁ - K ≤ t₁)
      have := le_abs_self (shiftGap φ a b t₁ x)
      linarith
    push Not at hall
    obtain ⟨t₀, ht₀⟩ := hall
    set S := {t | φ t x ∈ B}
    have hbdd : BddBelow S := ⟨t₀, fun t ht => le_of_not_gt fun h =>
      ht₀ (flow_mem_of_le hadd hB ht h.le)⟩
    set σ := sInf S
    have hσ : φ σ x ∉ B := fun h => by
      obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.1
        ((hB.isOpen.preimage (continuous_flow_time hc x)).mem_nhds h)
      have hmem : σ - e / 2 ∈ S :=
        hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
      linarith [csInf_le hbdd hmem]
    have hσ₁ : σ < t₁ := (csInf_le hbdd ht₁).lt_of_ne fun e =>
        hσ (by rw [show σ = t₁ from e]; exact ht₁)
    have hgt : ∀ t, σ < t → t ∈ S := fun t ht => by
      obtain ⟨t', ht', hlt⟩ := exists_lt_of_csInf_lt ⟨t₁, ht₁⟩ ht
      exact flow_mem_of_le hadd hB ht' hlt.le
    by_contra hno
    push Not at hno
    have hcl : φ σ x ∈ closure {y | y ∈ B ∧ b y ≤ t₁ + K + a x} := by
      refine mem_closure_of_tendsto (((continuous_flow_time hc x).tendsto σ).mono_left
        nhdsWithin_le_nhds) (f := fun t => φ t x) (b := 𝓝[>] σ) ?_
      filter_upwards [Ioo_mem_nhdsGT hσ₁] with t ht
      refine ⟨hgt t ht.1, ?_⟩
      have := hno t (hgt t ht.1) (ht.2.le.trans hK)
      unfold shiftGap at this
      linarith [ht.2.le.trans hK]
    rw [(hB.isClosed_le _).closure_eq] at hcl
    exact hσ hcl.1
  have hcont : ContinuousOn (fun t => shiftGap φ a b t x) (Icc t₂ (t₁ + K)) := by
    refine (continuousOn_id.add continuousOn_const).sub ?_
    exact hB.smooth.continuousOn.comp (continuous_flow_time hc x).continuousOn fun t ht =>
      flow_mem_of_le hadd hB ht₂ ht.1
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc ht₂le hcont ⟨hdown, hup⟩
  exact ⟨t, flow_mem_of_le hadd hB ht₂ ht.1, hft⟩

include hc hadd hB in
private theorem shiftTime_spec (hx : x ∈ A) (hne : ∃ t, φ t x ∈ B) :
    φ (shiftTime φ A B a b x) x ∈ B ∧ shiftGap φ a b (shiftTime φ A B a b x) x = 0 := by
  rw [shiftTime, if_pos hx]
  exact Classical.epsilon_spec (p := fun t => φ t x ∈ B ∧ shiftGap φ a b t x = 0)
    (exists_root hc hadd hB hne)

include hc hadd hB in
private theorem shiftTime_eq (hx : x ∈ A) (ht : φ t x ∈ B) (hg : shiftGap φ a b t x = 0) :
    shiftTime φ A B a b x = t := by
  obtain ⟨h1, h2⟩ := shiftTime_spec hc hadd hB hx ⟨t, ht⟩
  rcases le_total t (shiftTime φ A B a b x) with h | h
  · linarith [add_le_shiftGap hadd hB (a := a) ht h]
  · linarith [add_le_shiftGap hadd hB (a := a) h1 h]

include hc hadd hB in
/-- On the frontier the times in the target are those after the time of the shift. -/
private theorem frontier_spec (hx : x ∉ A) (hne : ∃ t, φ t x ∈ B)
    (hout : ∃ t, φ t x ∉ closure B) :
    φ (shiftTime φ A B a b x) x ∉ B ∧
      (∀ t, φ t x ∈ B ↔ shiftTime φ A B a b x < t) ∧
      ∀ t, t < shiftTime φ A B a b x → φ t x ∉ closure B := by
  rw [shiftTime, if_neg hx]
  set S := {t | φ t x ∈ B}
  set σ := sInf S
  obtain ⟨t₀, ht₀⟩ := hout
  have hbdd : BddBelow S := ⟨t₀, fun t ht => le_of_not_gt fun h =>
    ht₀ (subset_closure (flow_mem_of_le hadd hB ht h.le))⟩
  have hσ : φ σ x ∉ B := fun h => by
    obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.1
      ((hB.isOpen.preimage (continuous_flow_time hc x)).mem_nhds h)
    have hmem : σ - e / 2 ∈ S :=
      hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    linarith [csInf_le hbdd hmem]
  refine ⟨hσ, fun t => ⟨fun ht => (csInf_le hbdd ht).lt_of_ne fun e =>
      hσ (by rw [show σ = t from e]; exact ht), fun ht => ?_⟩,
    fun t ht hcl => ?_⟩
  · obtain ⟨t', ht', hlt⟩ := exists_lt_of_csInf_lt hne ht
    exact flow_mem_of_le hadd hB ht' hlt.le
  · have h := hB.flow_mem _ hcl (σ - t) (sub_pos.2 ht)
    rw [← flow_eq_flow_sub hadd t σ x] at h
    exact hσ h

include hc h0 hadd hA hB in
/-- The shift carries the closure to the closure, and the shift back undoes it. -/
private theorem shift_spec (hx : x ∈ closure A) (hne : ∃ t, φ t x ∈ B)
    (hout : x ∉ A → ∃ t, φ t x ∉ closure B) :
    φ (shiftTime φ A B a b x) x ∈ closure B ∧
      (φ (shiftTime φ A B a b x) x ∈ B ↔ x ∈ A) ∧
      shiftTime φ B A b a (φ (shiftTime φ A B a b x) x) = -shiftTime φ A B a b x := by
  set τ := shiftTime φ A B a b x with hτ
  have hback : ∀ s, φ s (φ τ x) = φ (s + τ) x := fun s => (hadd s τ x).symm
  by_cases hxA : x ∈ A
  · obtain ⟨h1, h2⟩ := shiftTime_spec hc hadd hB hxA hne
    refine ⟨subset_closure h1, iff_of_true h1 hxA, shiftTime_eq hc hadd hA h1 ?_ ?_⟩
    · rw [hback, neg_add_cancel, h0]
      exact hxA
    · unfold shiftGap at h2 ⊢
      rw [hback, neg_add_cancel, h0]
      linarith
  obtain ⟨h1, h2, -⟩ := frontier_spec hc hadd hB (a := a) hxA hne (hout hxA)
  refine ⟨mem_closure_of_tendsto (((continuous_flow_time hc x).tendsto τ).mono_left
    nhdsWithin_le_nhds) (f := fun t => φ t x) (b := 𝓝[>] τ)
    (eventually_nhdsWithin_of_forall fun t ht => (h2 t).2 ht), iff_of_false h1 hxA, ?_⟩
  rw [shiftTime, if_neg h1]
  have hset : {s | φ s (φ τ x) ∈ A} = Ioi (-τ) := by
    ext s
    simp only [mem_ofPred_eq, mem_Ioi, hback]
    refine ⟨fun h => ?_, fun h => hA.flow_mem x hx _ (by linarith)⟩
    by_contra hle
    push Not at hle
    have h' := flow_mem_of_le hadd hA h (show s + τ ≤ 0 by linarith)
    rw [h0] at h'
    exact hxA h'
  rw [hset, csInf_Ioi]

include hc hadd hA hB in
private theorem continuousWithinAt_shiftTime (hx : x ∈ closure A)
    (hne : ∀ y ∈ closure A, ∃ t, φ t y ∈ B)
    (hout : ∀ y ∈ closure A, y ∉ A → ∃ t, φ t y ∉ closure B) :
    ContinuousWithinAt (shiftTime φ A B a b) (closure A) x := by
  set τ := shiftTime φ A B a b x
  -- the gap near `x` at a time in the target
  have hgap : ∀ t, φ t x ∈ B → x ∈ A → Tendsto (fun y => shiftGap φ a b t y) (𝓝 x)
      (𝓝 (shiftGap φ a b t x)) := fun t ht hxA =>
    (tendsto_const_nhds.add ((hA.smooth.continuousOn.continuousAt
      (hA.isOpen.mem_nhds hxA)).tendsto)).sub
      (((hB.smooth.continuousOn.continuousAt (hB.isOpen.mem_nhds ht)).tendsto).comp
        ((continuous_flow_point hc t).tendsto x))
  -- eventually the time is below every later one
  have hupper : ∀ t, τ < t → ∀ᶠ y in 𝓝[closure A] x, shiftTime φ A B a b y ≤ t := by
    intro t ht
    have key : ∀ y ∈ closure A, φ t y ∈ B → (y ∈ A → 0 < shiftGap φ a b t y) →
        shiftTime φ A B a b y ≤ t := by
      intro y hy hty hpos
      by_cases hyA : y ∈ A
      · obtain ⟨h1, h2⟩ := shiftTime_spec hc hadd hB hyA ⟨t, hty⟩
        by_contra hlt
        push Not at hlt
        linarith [add_le_shiftGap hadd hB (a := a) hty hlt.le, hpos hyA]
      · exact (((frontier_spec hc hadd hB (a := a) hyA (hne y hy) (hout y hy hyA)).2.1 t).1
          hty).le
    have htB : φ t x ∈ B := by
      by_cases hxA : x ∈ A
      · exact flow_mem_of_le hadd hB (shiftTime_spec hc hadd hB hxA (hne x hx)).1 ht.le
      · exact ((frontier_spec hc hadd hB (a := a) hxA (hne x hx) (hout x hx hxA)).2.1 t).2 ht
    have hev : ∀ᶠ y in 𝓝 x, φ t y ∈ B :=
      ((continuous_flow_point hc t).tendsto x).eventually (hB.isOpen.mem_nhds htB)
    have hpos : ∀ᶠ y in 𝓝 x, y ∈ A → 0 < shiftGap φ a b t y := by
      by_cases hxA : x ∈ A
      · obtain ⟨h1, h2⟩ := shiftTime_spec hc hadd hB hxA (hne x hx)
        have : 0 < shiftGap φ a b t x := by
          linarith [add_le_shiftGap hadd hB (a := a) h1 ht.le]
        exact ((hgap t htB hxA).eventually (eventually_gt_nhds this)).mono fun y hy _ => hy
      · have h1 : ∀ᶠ y in 𝓝 x, b (φ t y) < b (φ t x) + 1 :=
          (((hB.smooth.continuousOn.continuousAt (hB.isOpen.mem_nhds htB)).tendsto).comp
            ((continuous_flow_point hc t).tendsto x)).eventually
              (eventually_lt_nhds (lt_add_one _))
        filter_upwards [h1, (hA.isClosed_le (b (φ t x) + 1 - t)).isOpen_compl.mem_nhds
          fun h => hxA h.1] with y hy hy' hyA
        have : b (φ t x) + 1 - t < a y := not_le.1 fun h => hy' ⟨hyA, h⟩
        unfold shiftGap
        linarith
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hev,
      mem_nhdsWithin_of_mem_nhds hpos] with y h1 h2 h3 using key y h1 h2 h3
  -- eventually it is above every earlier one
  have hlower : ∀ t, t < τ → ∀ᶠ y in 𝓝[closure A] x, t ≤ shiftTime φ A B a b y := by
    intro t ht
    by_cases hxA : x ∈ A
    · obtain ⟨h1, h2⟩ := shiftTime_spec hc hadd hB hxA (hne x hx)
      obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.1
        ((hB.isOpen.preimage (continuous_flow_time hc x)).mem_nhds h1)
      set t' := max t (τ - e / 2)
      have ht' : t' < τ := max_lt ht (by linarith)
      have ht'B : φ t' x ∈ B := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right t (τ - e / 2)], by linarith⟩)
      have hneg : shiftGap φ a b t' x < 0 := by
        linarith [add_le_shiftGap hadd hB (a := a) ht'B ht'.le]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hA.isOpen.mem_nhds hxA),
        mem_nhdsWithin_of_mem_nhds (((continuous_flow_point hc t').tendsto x).eventually
          (hB.isOpen.mem_nhds ht'B)),
        mem_nhdsWithin_of_mem_nhds ((hgap t' ht'B hxA).eventually (eventually_lt_nhds hneg))]
        with y hyA hyB hy
      obtain ⟨g1, g2⟩ := shiftTime_spec hc hadd hB hyA ⟨t', hyB⟩
      by_contra hlt
      push Not at hlt
      linarith [add_le_shiftGap hadd hB (a := a) g1 (show shiftTime φ A B a b y ≤ t' from
          hlt.le.trans (le_max_left t (τ - e / 2))),
        le_max_left t (τ - e / 2)]
    · have hnot : φ t x ∉ closure B :=
        (frontier_spec hc hadd hB (a := a) hxA (hne x hx) (hout x hx hxA)).2.2 t ht
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (((continuous_flow_point hc t).tendsto x).eventually
          (isClosed_closure.isOpen_compl.mem_nhds hnot))] with y hy hyB
      have hnB : φ t y ∉ B := fun h => hyB (subset_closure h)
      by_contra hlt
      push Not at hlt
      by_cases hyA : y ∈ A
      · exact hnB (flow_mem_of_le hadd hB
          (shiftTime_spec hc hadd hB hyA (hne y hy)).1 hlt.le)
      · exact hnB (((frontier_spec hc hadd hB (a := a) hyA (hne y hy) (hout y hy hyA)).2.1 t).2
          hlt)
  refine Metric.tendsto_nhds.2 fun e he => ?_
  filter_upwards [hupper (τ + e / 2) (by linarith), hlower (τ - e / 2) (by linarith)] with y h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

include hc h0 hadd hA hB in
/-- Two such regions, reached by the same orbits and left backwards by the points of the other's
frontier, are diffeomorphic along the orbits, by a map continuous up to the frontiers. -/
theorem exists_shift [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    (hAB : ∀ x ∈ closure A, ∃ t, φ t x ∈ B) (hBA : ∀ x ∈ closure B, ∃ t, φ t x ∈ A)
    (hAout : ∀ x ∈ closure A, x ∉ A → ∃ t, φ t x ∉ closure B)
    (hBout : ∀ x ∈ closure B, x ∉ B → ∃ t, φ t x ∉ closure A) :
    ∃ S : M → M, ContMDiffOn I I ∞ S A ∧ (∀ x ∈ A, Bijective (mfderiv I I S x)) ∧
      ContinuousOn S (closure A) ∧ InjOn S (closure A) ∧ S '' closure A = closure B ∧
      ∀ x ∈ closure A, (S x ∈ B ↔ x ∈ A) := by
  have smooth : ∀ {A B : Set M} {a b : M → ℝ}, IsShiftRegion I φ A a → IsShiftRegion I φ B b →
      (∀ x ∈ closure A, ∃ t, φ t x ∈ B) →
      (∀ x ∈ closure A, x ∉ A → ∃ t, φ t x ∉ closure B) →
      ∀ x ∈ A, ContMDiffAt I I ∞ (fun y => φ (shiftTime φ A B a b y) y) x := by
    intro A B a b hA hB hAB hAout x hx
    obtain ⟨h1, h2⟩ := shiftTime_spec hc hadd hB hx (hAB x (subset_closure hx))
    set τ := shiftTime φ A B a b x
    have hflow : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q : ℝ × M => b (φ q.1 q.2)) (τ, x) :=
      (hB.smooth.contMDiffAt (hB.isOpen.mem_nhds h1)).comp (τ, x) hc.contMDiffAt
    have hbd : DifferentiableAt ℝ (fun t => b (φ t x)) τ := by
      have hι : ContMDiffAt 𝓘(ℝ) (𝓘(ℝ).prod I) ∞ (fun t : ℝ => (t, x)) τ :=
        contMDiffAt_id.prodMk contMDiffAt_const
      have : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t => b (φ t x)) τ :=
        ContMDiffAt.comp (g := fun q : ℝ × M => b (φ q.1 q.2)) τ hflow hι
      exact this.contDiffAt.differentiableAt (by simp)
    have hle : deriv (fun t => b (φ t x)) τ ≤ 0 := by
      refine le_of_tendsto (hbd.hasDerivAt.tendsto_slope.mono_left (nhdsGT_le_nhdsNE τ)) ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : τ < t)
      have h := hB.antitone _ h1 (t - τ) (sub_nonneg.2 ht.le)
      rw [← flow_eq_flow_sub hadd τ t x] at h
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_nonneg.2 ht.le)
    have hroot : ContMDiffAt I 𝓘(ℝ) ∞ (shiftTime φ A B a b) x := by
      refine contMDiffAt_root (F := shiftGap φ a b) (d := 1 - deriv (fun t => b (φ t x)) τ) ?_ ?_
        (by linarith) ?_ ?_
      · have hfst : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Prod.fst : ℝ × M → ℝ) (τ, x) :=
          contMDiffAt_fst
        have ha : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q : ℝ × M => a q.2) (τ, x) :=
          (hA.smooth.contMDiffAt (hA.isOpen.mem_nhds hx)).comp (τ, x) contMDiffAt_snd
        exact ContMDiffAt.sub (hfst.add ha) hflow
      · exact (((hasDerivAt_id τ).add_const (a x))).sub hbd.hasDerivAt
      · exact (continuousWithinAt_shiftTime hc hadd hA hB (subset_closure hx) hAB hAout)
          |>.continuousAt (mem_of_superset (hA.isOpen.mem_nhds hx) subset_closure)
      · filter_upwards [hA.isOpen.mem_nhds hx] with y hy
        exact (shiftTime_spec hc hadd hB hy (hAB y (subset_closure hy))).2
    exact hc.contMDiffAt.comp x (hroot.prodMk contMDiffAt_id)
  set S := fun y => φ (shiftTime φ A B a b y) y
  set S' := fun y => φ (shiftTime φ B A b a y) y
  have hS : ∀ x ∈ closure A, S x ∈ closure B ∧ (S x ∈ B ↔ x ∈ A) ∧ S' (S x) = x := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := shift_spec hc h0 hadd hA hB hx (hAB x hx) (hAout x hx)
    refine ⟨h1, h2, ?_⟩
    show φ (shiftTime φ B A b a (S x)) (S x) = x
    rw [h3, ← hadd, neg_add_cancel, h0]
  have hS' : ∀ y ∈ closure B, S' y ∈ closure A ∧ S (S' y) = y := fun y hy => by
    obtain ⟨h1, -, h3⟩ := shift_spec hc h0 hadd hB hA hy (hBA y hy) (hBout y hy)
    refine ⟨h1, ?_⟩
    show φ (shiftTime φ A B a b (S' y)) (S' y) = y
    rw [h3, ← hadd, neg_add_cancel, h0]
  refine ⟨S, fun x hx => (smooth hA hB hAB hAout x hx).contMDiffWithinAt, fun x hx => ?_,
    fun x hx => ?_, fun x hx y hy e => ?_, Subset.antisymm (image_subset_iff.2 fun x hx =>
        (hS x hx).1)
      (fun y hy => ⟨S' y, (hS' y hy).1, (hS' y hy).2⟩), fun x hx => (hS x hx).2.1⟩
  · refine bijective_mfderiv_of_leftInverse (g := S')
      ((smooth hA hB hAB hAout x hx).mdifferentiableAt (by simp))
      ((smooth hB hA hBA hBout _ ((hS x (subset_closure hx)).2.1.2 hx)).mdifferentiableAt
        (by simp)) ?_ rfl
    filter_upwards [hA.isOpen.mem_nhds hx] with y hy using (hS y (subset_closure hy)).2.2
  · exact hc.continuous.continuousAt.comp_continuousWithinAt
      ((continuousWithinAt_shiftTime hc hadd hA hB hx hAB hAout).prodMk continuousWithinAt_id)
  · rw [← (hS x hx).2.2, e, (hS y hy).2.2]

end IsShiftRegion

end Manifold

end
