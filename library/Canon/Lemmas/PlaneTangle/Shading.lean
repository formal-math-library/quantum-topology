/-
The sides of the strands of a plane tangle.
-/
import Canon.Lemmas.PlaneTangle.Uniqueness
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Regions
import Mathlib.Order.Interval.Set.Nat

/-!
# The sides of the strands

The regions of a drawing are shaded alternately.  So the direction of a strand is known when one
knows the shading of the region to which its normal vectors point.

## Main results

* `PlaneTangle.isShadedAt_iff`: the shading is the parity of the number of strands on the left.
* `PlaneTangle.side_eq`: the direction of a strand.
* `PlaneTangle.ncard_turns`: the number of turning points below a height.
-/

open Set Filter Topology ShadedPlanar FurtherNotions.PlanarIsotopy
open scoped RealInnerProductSpace

noncomputable section

namespace PlaneTangle

variable {X : Empty → Colour} {w : List (Slice Empty)} {v : Empty → ℂ} {S : Set ℂ} {A B : Set ℝ}
  {r s t : ℝ} {z : ℕ → ℂ}

/-- **The regions are shaded alternately.**  Between the turning points a region is shaded if the
number of strands on its left is odd. -/
theorem isShadedAt_iff (hD : IsDrawing X v s t r A w B S) (hz : HasEvents X v w S z) {q : ℂ}
    (hq : q ∉ S) (hqz : ∀ k < w.length, (z k).im ≠ q.im) :
    IsShadedAt false S q ↔ (leftCount S q).bodd = true := by
  have h1 := eventually_leftCount_of_regular hD.isClosed hD.abs_re_lt (hD.finite_level q.im)
    (fun a ha => hz.regular _ ha fun k hk h => hqz k hk (by rw [← h])) q.re
  have h2 : Tendsto (fun y : ℝ => (q.re, y)) (𝓝[>] q.im) (𝓝 q.re ×ˢ 𝓝 q.im) :=
    tendsto_const_nhds.prodMk (tendsto_id.mono_left nhdsWithin_le_nhds)
  have h3 : ∀ᶠ y in 𝓝[>] q.im, leftCount S ⟨q.re, y⟩ = leftCount S q := by
    filter_upwards [h2.eventually h1, ((tendsto_mk q le_rfl).comp h2).eventually
      (hD.isClosed.isOpen_compl.mem_nhds hq)] with y h3 h4
    exact h3 (iff_of_false h4 hq)
  have h4 : IsShadedAt false S q ↔ ∀ᶠ _ in 𝓝[>] q.im, (leftCount S q).bodd = true :=
    eventually_congr (h3.mono fun y hy => by rw [hy]; simp [shade])
  rw [h4, eventually_const]

/-- Right after an element of a finite set of real numbers one more element is on the left. -/
theorem eventually_ncard_right {R : Set ℝ} (hR : R.Finite) {x : ℝ} (hx : x ∈ R) :
    ∀ᶠ u in 𝓝[>] x, u ∉ R ∧ (R ∩ Iio u).ncard = (R ∩ Iio x).ncard + 1 := by
  have h : ∀ᶠ u in 𝓝[>] x, ∀ y ∈ R, x < y → u < y :=
    (eventually_all_finite hR).2 fun y _ => eventually_imp_distrib_left.2 fun hy =>
      nhdsWithin_le_nhds (eventually_lt_nhds hy)
  filter_upwards [h, self_mem_nhdsWithin] with u hu hxu
  refine ⟨fun h => lt_irrefl u (hu u h hxu), ?_⟩
  have h1 : R ∩ Iio u = insert x (R ∩ Iio x) := by
    ext y
    constructor
    · rintro ⟨hy, hyu⟩
      rcases lt_trichotomy y x with h | rfl | h
      · exact .inr ⟨hy, h⟩
      · exact .inl rfl
      · exact absurd hyu (hu y hy h).not_gt
    · rintro (rfl | ⟨hy, hyx⟩)
      · exact ⟨hx, hxu⟩
      · exact ⟨hy, (mem_Iio.1 hyx).trans hxu⟩
  have h2 : x ∉ R ∩ Iio x := fun h => lt_irrefl x h.2
  rw [h1, ncard_insert_of_notMem h2 (hR.subset inter_subset_left)]

/-- Right before an element of a finite set of real numbers equally many elements are on the
left. -/
theorem eventually_ncard_left {R : Set ℝ} (hR : R.Finite) (x : ℝ) :
    ∀ᶠ u in 𝓝[<] x, u ∉ R ∧ (R ∩ Iio u).ncard = (R ∩ Iio x).ncard := by
  have h : ∀ᶠ u in 𝓝[<] x, ∀ y ∈ R, y < x → y < u :=
    (eventually_all_finite hR).2 fun y _ => eventually_imp_distrib_left.2 fun hy =>
      nhdsWithin_le_nhds (eventually_gt_nhds hy)
  filter_upwards [h, self_mem_nhdsWithin] with u hu hux
  exact ⟨fun h => lt_irrefl u (hu u h hux), congrArg _ (Set.ext fun y => and_congr_right fun hy =>
    ⟨fun h => (mem_Iio.1 h).trans hux, hu y hy⟩)⟩

/-- The colour beside a strand tells its direction. -/
theorem side_eq {q : ℂ} (hq : q ∈ S) (hR : {x : ℝ | (⟨x, q.im⟩ : ℂ) ∈ S}.Finite) {h : ℂ → Bool}
    {κ : Bool} (hpar : ∀ q' ∉ S, q'.im = q.im → h q' = (leftCount S q').bodd) {ν : ℂ}
    (hν : ν.re ≠ 0) (hκ : ∀ μ, 0 < ⟪ν, μ⟫ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), h (q + ε • μ) = κ) :
    κ = (decide (0 < ν.re) ^^ (leftCount S q).bodd) := by
  have hqR : q.re ∈ {x : ℝ | (⟨x, q.im⟩ : ℂ) ∈ S} := hq
  have hin : ∀ c : ℝ, ⟪ν, (c : ℂ)⟫ = ν.re * c := fun c => by
    simp [Complex.inner, mul_comm]
  have hadd : ∀ ε c : ℝ, q + ε • (c : ℂ) = ⟨q.re + ε * c, q.im⟩ := fun ε c => by
    apply Complex.ext <;> simp
  have hc : ∀ c : ℝ, Tendsto (fun ε : ℝ => q.re + ε * c) (𝓝 0) (𝓝 q.re) := fun c =>
    (continuous_const.add (continuous_id.mul continuous_const)).tendsto' _ _ (by simp)
  rcases hν.lt_or_gt with h1 | h1
  · have h2 := hκ (-1 : ℝ) (by rw [hin]; linarith)
    have h3 : Tendsto (fun ε : ℝ => q.re + ε * -1) (𝓝[>] 0) (𝓝[<] q.re) :=
      tendsto_nhdsWithin_iff.2 ⟨(hc _).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have : 0 < ε := hε
        rw [mem_Iio]
        linarith⟩
    obtain ⟨ε, h4, h5, h6⟩ := (h2.and (h3.eventually (eventually_ncard_left hR q.re))).exists
    rw [hadd] at h4
    have h7 : leftCount S ⟨q.re + ε * (-1 : ℝ), q.im⟩ = leftCount S q := by
      rw [leftCount_eq, leftCount_eq]
      exact h6
    rw [← h4, hpar _ h5 rfl, h7, decide_eq_false h1.not_gt, Bool.false_xor]
  · have h2 := hκ (1 : ℝ) (by rw [hin]; linarith)
    have h3 : Tendsto (fun ε : ℝ => q.re + ε * 1) (𝓝[>] 0) (𝓝[>] q.re) :=
      tendsto_nhdsWithin_iff.2 ⟨(hc _).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have : 0 < ε := hε
        rw [mem_Ioi]
        linarith⟩
    obtain ⟨ε, h4, h5, h6⟩ := (h2.and (h3.eventually (eventually_ncard_right hR hqR))).exists
    rw [hadd] at h4
    have h7 : leftCount S ⟨q.re + ε * (1 : ℝ), q.im⟩ = leftCount S q + 1 := by
      rw [leftCount_eq, leftCount_eq]
      exact h6
    rw [← h4, hpar _ h5 rfl, h7, decide_eq_true h1, Nat.bodd_succ, Bool.true_xor]

/-- The heights of the turning points are those of the events. -/
theorem mem_turns_iff (hz : HasEvents X v w S z) {y : ℝ} :
    y ∈ turns S ↔ ∃ k < w.length, (z k).im = y := by
  constructor
  · rintro ⟨q, hq, rfl, h⟩
    by_contra! h1
    exact h (hz.regular q hq fun k hk h2 => h1 k hk (by rw [h2]))
  · rintro ⟨k, hk, rfl⟩
    exact ⟨z k, (hz.event k hk).1, rfl, not_isRegularAt_of_isEvent (hz.event k hk)⟩

/-- The number of turning points below a height. -/
theorem ncard_turns (hz : HasEvents X v w S z) (y : ℝ) :
    (turns S ∩ Iio y).ncard = storey z w.length y := by
  have h1 : turns S ∩ Iio y = (fun k => (z k).im) '' {k | k < storey z w.length y} := by
    ext x
    constructor
    · rintro ⟨hx, hxy⟩
      obtain ⟨k, hk, rfl⟩ := (mem_turns_iff hz).1 hx
      exact ⟨k, (lt_storey_iff hz.im_lt hk).2 hxy, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      have hk' : k < w.length := lt_of_lt_of_le hk storey_le
      exact ⟨(mem_turns_iff hz).2 ⟨k, hk', rfl⟩, (lt_storey_iff hz.im_lt hk').1 hk⟩
  have h2 : InjOn (fun k => (z k).im) {k | k < storey z w.length y} := fun i hi j hj hij =>
    hz.eq_of_im_eq (lt_of_lt_of_le hi storey_le) (lt_of_lt_of_le hj storey_le) hij
  rw [h1, h2.ncard_image]
  exact ncard_Iio_nat _

end PlaneTangle
