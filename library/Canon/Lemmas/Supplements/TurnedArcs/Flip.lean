/-
Turned rectangles run through backwards.
-/
import Canon.Lemmas.Supplements.TurnedArcs.EndAngles
import Canon.Lemmas.Skein.RelFibred.Junction

/-!
# Rectangles run through backwards

The class of the rectangles of a relative framed link turned by `z` half turns does not change when
some of the rectangles are run through backwards across the band, and when they are all run through
from their second ends.

## Main results

* `Supplements.TurnedArcs.IsTurned.congr`: the class depends on the rectangles only.
* `Supplements.TurnedArcs.IsTurned.flip`: rectangles turned over.
* `Supplements.TurnedArcs.IsTurned.rectFlip`: rectangles run through from their second ends.
-/

open scoped Manifold ContDiff Topology
open Set Skein KRel

noncomputable section

namespace Supplements.TurnedArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {o : Manifold.Orientation I W} {N : Set W} {k n m : ℕ}
  {ξ ζ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
  {R : Type*} [CommRing R] {A : Rˣ} {x : Directed.RelSkeinModule o N ξ R A}

omit [T2Space W] in
/-- A turn depends on the rectangles only, and not on the maps off the rectangles. -/
theorem IsTurn.congr {D : Fin m → ℝ × ℝ × W → W} {θ : Fin m → ℝ → ℝ} {η : ℝ}
    (ht : IsTurn o ξ a D θ η) {a' : Fin m → ℝ × ℝ → W}
    (h : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a' j p = a j p) : IsTurn o ξ a' D θ η := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨ht.pos, ht.lt, ht.push, ht.contDiff, ht.left, ht.right, ht.sin_left, ht.sin_right,
    fun j s hs hs' => ?_, fun j => ?_, fun i => ?_⟩
  · have hs1 := ht.mem_of_sin hs'
    have hc : ∀ i : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq (ht.positive j s hs hs') ?_
    filter_upwards [(hc 0).continuousAt.preimage_mem_nhds (Icc_mem_nhds (a := 0) (b := 1)
      (by simp; linarith [ht.pos, hs1.1]) (by simp; linarith [ht.pos, hs1.2])),
      (hc 1).continuousAt.preimage_mem_nhds (Icc_mem_nhds (a := -1) (b := 1) (by simp) (by simp))]
      with q h0 h1
    simp only [thicken, h j (q 0, q 1) ⟨h0, h1⟩]
  · obtain ⟨i, i', hi⟩ := ht.ends j
    refine ⟨i, i', fun t htt => ?_⟩
    rw [h j _ ⟨h0, mul_cos_mem htt _⟩, h j _ ⟨h1, mul_cos_mem htt _⟩]
    exact hi t htt
  · obtain ⟨j, hj⟩ := ht.surjective i
    refine ⟨j, ?_⟩
    rwa [h j _ ⟨h0, hz⟩, h j _ ⟨h1, hz⟩]

/-- The class of the turned rectangles depends on the rectangles only. -/
theorem IsTurned.congr {z : ℤ} (hx : IsTurned o N ξ R A b a z x) {a' : Fin m → ℝ × ℝ → W}
    (h : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a' j p = a j p) :
    IsTurned o N ξ R A b a' z x := by
  obtain ⟨D, θ, η, ht, hz, hx⟩ := hx
  refine ⟨D, θ, η, ht.congr h, hz, hx.congr fun j p hp => ?_⟩
  simp only [turnRect, h j (p.1, p.2 * Real.cos (θ j p.1)) ⟨hp.1, mul_cos_mem hp.2 _⟩]

/-- **Rectangles turned over.**  The class of the rectangles turned by `z` half turns in all does
not change when some of the rectangles are run through backwards across the band. -/
theorem IsTurned.flip (h : IsRelLinkParam I N ζ b a) {σ : Fin m → ℝ} (hσ : ∀ j, |σ j| = 1) {z : ℤ}
    (hx : IsTurned o N ξ R A b a z x) :
    IsTurned o N ξ R A b (fun j p => a j (p.1, σ j * p.2)) z x := by
  obtain ⟨D, θ, η, ht, hz, hx⟩ := hx
  have hσσ : ∀ j, σ j * σ j = 1 := fun j => by
    rw [← abs_mul_abs_self, hσ, one_mul]
  -- the angles grow by `π` where a rectangle is turned over
  let ϑ : Fin m → ℝ := fun j => (1 - σ j) / 2 * Real.pi
  have hϑ : ∀ j r, Real.sin (r + ϑ j) = σ j * Real.sin r ∧
      Real.cos (r + ϑ j) = σ j * Real.cos r := by
    intro j r
    rcases eq_or_eq_neg_of_abs_eq (hσ j) with h1 | h1
    · simp [ϑ, h1]
    · have h2 : ϑ j = Real.pi := by
        simp only [ϑ, h1]
        ring
      simp [h2, h1, Real.sin_add_pi, Real.cos_add_pi]
  have hrect : ∀ j, turnRect (fun p => D j (p.1, p.2.1 * σ j, p.2.2)) (fun s => θ j s + ϑ j)
      (fun p => a j (p.1, σ j * p.2)) = turnRect (D j) (θ j) (a j) := by
    intro j
    funext p
    simp only [turnRect, (hϑ j _).1, (hϑ j _).2]
    congr 1
    simp only [Prod.mk.injEq, true_and]
    constructor
    · linear_combination p.2 * Real.sin (θ j p.1) * hσσ j
    · congr 2
      linear_combination p.2 * Real.cos (θ j p.1) * hσσ j
  refine ⟨fun j p => D j (p.1, p.2.1 * σ j, p.2.2), fun j s => θ j s + ϑ j, η, ?_, ?_, ?_⟩
  · refine ⟨ht.pos, ht.lt, fun j => (ht.push j).scale contDiff_const,
      fun j => (ht.contDiff j).add contDiff_const, fun j s hs => by rw [ht.left j s hs],
      fun j s hs => by rw [ht.right j s hs], fun j => by rw [(hϑ j _).1, ht.sin_left, mul_zero],
      fun j => by rw [(hϑ j _).1, ht.sin_right, mul_zero], fun j s hs hs' => ?_, fun j => ?_,
      fun i => ?_⟩
    · rw [(hϑ j _).1] at hs'
      have h1 := ht.mem_of_sin (right_ne_zero_of_mul hs')
      have hn : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
        prod_mem_nhds (Icc_mem_nhds (by linarith [ht.pos, h1.1]) (by linarith [ht.pos, h1.2]))
          (Icc_mem_nhds (by norm_num) (by norm_num))
      refine IsPositiveAt.of_comp (ρ := fun s => s) (μ := fun _ => σ j) (ν := fun _ => σ j)
        (ht.push j) ((h.2.2.1 j).contMDiffAt hn) (ht.positive j s hs (right_ne_zero_of_mul hs'))
        (hasDerivAt_id' s) (differentiableAt_const _) (differentiableAt_const _)
        (by rw [one_mul, hσσ]; exact one_pos) (Filter.Eventually.of_forall fun q => ?_)
      simp [thicken, mul_comm]
    · obtain ⟨i, i', hi⟩ := ht.ends j
      refine ⟨i, i', fun t htt => ?_⟩
      rw [← (hi t htt).1, ← (hi t htt).2, (hϑ j _).2, (hϑ j _).2]
      constructor
      · congr 2
        linear_combination t * Real.cos (θ j 0) * hσσ j
      · congr 2
        linear_combination t * Real.cos (θ j 1) * hσσ j
    · obtain ⟨j, hj⟩ := ht.surjective i
      exact ⟨j, by simpa using hj⟩
  · rw [← hz]
    exact Finset.sum_congr rfl fun j _ => by ring
  · simp only [hrect]
    exact hx

/-- **Rectangles run through from their second ends.**  The class of the rectangles turned by `z`
half turns in all does not change when the rectangles are run through from their second ends. -/
theorem IsTurned.rectFlip (h : IsRelLinkParam I N ζ b a) (e : Bool) {z : ℤ}
    (hx : IsTurned o N ξ R A b a z x) :
    IsTurned o N ξ R A b (fun j p => a j (KRel.rectFlip e p)) z x := by
  cases e
  · simpa only [KRel.rectFlip_false] using hx
  obtain ⟨D, θ, η, ht, hz, c, w, hw, hp, hx⟩ := hx
  have hs : ContDiff ℝ ∞ fun s : ℝ => 1 - s := contDiff_const.sub contDiff_id
  have hflip : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  -- the turned rectangles are run through from their second ends
  have hrect : narrowArc (fun j s => w j (1 - s)) (fun j => turnRect
      (fun p => D j (1 - p.1, p.2.1, p.2.2)) (fun s => -θ j (1 - s)) fun p => a j (1 - p.1, -p.2)) =
      fun j p => narrowArc w (fun j => turnRect (D j) (θ j) (a j)) j (KRel.rectFlip true p) := by
    funext j p
    obtain ⟨s, t⟩ := p
    simp only [narrowArc_apply, turnRect, KRel.rectFlip_true, Real.sin_neg, Real.cos_neg]
    congr 1
    simp only [Prod.mk.injEq, true_and]
    exact ⟨by ring, by congr 2; ring⟩
  simp only [KRel.rectFlip_true]
  refine ⟨fun j p => D j (1 - p.1, p.2.1, p.2.2), fun j s => -θ j (1 - s), η, ?_, ?_, c,
    fun j s => w j (1 - s), ?_, ?_, ?_⟩
  · refine ⟨ht.pos, ht.lt, fun j => ⟨(ht.push j).contMDiff.comp ((hs.contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd), fun s x => (ht.push j).zero _ _⟩,
      fun j => ((ht.contDiff j).comp hs).neg, fun j s hs => ?_, fun j s hs => ?_, fun j => ?_,
      fun j => ?_, fun j s hs hs' => ?_, fun j => ?_, fun i => ?_⟩
    · rw [sub_zero, ht.right j _ (by linarith)]
    · rw [sub_self, ht.left j _ (by linarith)]
    · rw [sub_zero, Real.sin_neg, ht.sin_right, neg_zero]
    · rw [sub_self, Real.sin_neg, ht.sin_left, neg_zero]
    · rw [Real.sin_neg, neg_ne_zero] at hs'
      have h1 := ht.mem_of_sin hs'
      have hn : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((1 - s, 0) : ℝ × ℝ) :=
        prod_mem_nhds (Icc_mem_nhds (by linarith [ht.pos, h1.1]) (by linarith [ht.pos, h1.2]))
          (Icc_mem_nhds (by norm_num) (by norm_num))
      refine IsPositiveAt.of_comp (ρ := fun s => 1 - s) (μ := fun _ => -1) (ν := fun _ => 1)
        (ht.push j) ((h.2.2.1 j).contMDiffAt hn) (ht.positive j _ (hflip s hs) hs')
        ((hasDerivAt_id' s).const_sub 1) (differentiableAt_const _) (differentiableAt_const _)
        (by norm_num) (Filter.Eventually.of_forall fun q => ?_)
      simp [thicken]
    · obtain ⟨i, i', hi⟩ := ht.ends j
      refine ⟨i', i, fun t htt => ?_⟩
      have h1 := hi (-t) ⟨by linarith [htt.2], by linarith [htt.1]⟩
      rw [neg_neg] at h1
      simp only [sub_zero, sub_self, Real.cos_neg]
      rw [← h1.1, ← h1.2, neg_mul]
      exact ⟨rfl, by rw [neg_mul]⟩
    · obtain ⟨j, hj⟩ := ht.surjective i
      exact ⟨j, by simpa using hj.symm⟩
  · rw [← hz]
    exact Finset.sum_congr rfl fun j _ => by simp; ring
  · exact ⟨hw.pos, hw.le_one, fun j => (hw.contDiff j).comp hs,
      fun j s hs => hw.width_pos j _ (hflip s hs), fun j s hs => hw.width_le_one j _ (hflip s hs),
      fun j => by simp only [sub_zero, sub_self]; exact (hw.width_ends j).symm⟩
  · rw [hrect]
    exact hp.rectFlip fun _ => true
  · rw [hrect, arcSet_rectFlip _ fun _ => true]
    exact hx

end Supplements.TurnedArcs
