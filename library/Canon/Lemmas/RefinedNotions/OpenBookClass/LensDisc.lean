/-
Lemmas only: discs between a radius and a longitude that winds forth and back.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Generators

/-!
# Discs in a lens

In the strip of the meridian's band the longitude that winds `n` times forth and back and the
radius after `v` turns bound a lens, between the height where the longitude has fallen to the
radius and the height where it returns.  A lens disc is a holomorphic disc in the lens, with the
right half of its boundary on the radius, from the lower to the upper corner.

## Main definitions

* `RefinedNotions.OpenBookClass.lensRegion`: the open lens.
* `RefinedNotions.OpenBookClass.lensMultiplicity`: the number of its points over a point.
* `RefinedNotions.OpenBookClass.IsLensDisc`: the lens discs.

## Main results

* `RefinedNotions.OpenBookClass.lt_bumpTurns_iff`: the heights of the lens.
* `RefinedNotions.OpenBookClass.IsLensDisc.mem`: a lens disc is in the closed lens.
-/

open Set Metric FloerAnalysis.Surgery
open scoped Manifold Real Topology

noncomputable section

namespace RefinedNotions.OpenBookClass

section Heights

variable {n : ℕ} {v t : ℝ} (hv : v ∈ Ioo (0 : ℝ) n)
include hv

/-- **The heights of the lens**: those with more than `v` turns. -/
theorem lt_bumpTurns_iff : v < bumpTurns n t ↔ t ∈ Ioo (fallHeight n v) (returnHeight n v) := by
  obtain ⟨h1, h2⟩ := fallHeight_spec hv
  obtain ⟨h3, h4⟩ := returnHeight_spec hv
  have hn : 0 < n := by exact_mod_cast hv.1.trans hv.2
  rcases le_total t (1 / 2) with ht | ht
  · have hr : t < returnHeight n v := ht.trans_lt h3.1
    rcases le_total t 0 with h0 | h0
    · rw [bumpTurns_of_nonpos n h0]
      exact ⟨fun h => absurd h hv.1.not_gt, fun h => absurd (h0.trans_lt h1.1) h.1.not_gt⟩
    · refine Iff.trans ?_ (and_iff_left hr).symm
      conv_lhs => rw [← h2]
      exact (strictMonoOn_bumpTurns hn).lt_iff_lt (Ioo_subset_Icc_self h1) ⟨h0, ht⟩
  · have hr : fallHeight n v < t := h1.2.trans_le ht
    rcases le_total (7 / 8) t with h0 | h0
    · rw [bumpTurns_of_seven_eighths_le n h0]
      exact ⟨fun h => absurd h hv.1.not_gt, fun h => absurd (h3.2.trans_le h0) h.2.not_gt⟩
    · refine Iff.trans ?_ (and_iff_right hr).symm
      conv_lhs => rw [← h4]
      exact (strictAntiOn_bumpTurns hn).lt_iff_gt (Ioo_subset_Icc_self h3) ⟨ht, h0⟩

end Heights

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The *lens*: the points of the strip of the meridian's band between the longitude that winds `n`
times forth and back and the radius at `L`. -/
def lensRegion (F : WindingFrame S d) (n : ℕ) (L : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.2| < 1 ∧ F.s₀ + bumpShift n p.2 < p.1 ∧ p.1 < L}

/-- The number of points of the lens over a point of the surface. -/
def lensMultiplicity (F : WindingFrame S d) (n : ℕ) (L : ℝ) (p : S) : ℤ :=
  {q ∈ lensRegion F n L | F.band F.μ q = p}.ncard

/-- The map `w` of the closed disc is a *lens disc*: it is holomorphic in the band, in the lens of
the radius after `v` turns, with the right half of the boundary on the radius and the left one on
the longitude, from the height where this has fallen to the radius to the one where it returns. -/
structure IsLensDisc (F : WindingFrame S d) (n : ℕ) (v : ℝ) (w : ℂ → ℝ × ℝ) : Prop where
  continuousOn : ContinuousOn w (closedBall 0 1)
  mdifferentiableAt : ∀ z ∈ ball (0 : ℂ) 1,
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => F.band F.μ (w z)) z
  mapsTo : MapsTo w (ball 0 1) (lensRegion F n (F.s₀ - 2 * π * v))
  right : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.re → (w z).1 = F.s₀ - 2 * π * v
  left : ∀ z ∈ sphere (0 : ℂ) 1, z.re ≤ 0 → (w z).1 = F.s₀ + bumpShift n (w z).2
  bot : (w (-Complex.I)).2 = fallHeight n v
  top : (w Complex.I).2 = returnHeight n v

variable {F : WindingFrame S d} {n : ℕ} {v : ℝ}

/-- **The points of the lens** after `v` turns. -/
theorem mem_lensRegion_iff (hv : v ∈ Ioo (0 : ℝ) n) {p : ℝ × ℝ} :
    p ∈ lensRegion F n (F.s₀ - 2 * π * v) ↔ p.2 ∈ Ioo (fallHeight n v) (returnHeight n v) ∧
      F.s₀ + bumpShift n p.2 < p.1 ∧ p.1 < F.s₀ - 2 * π * v := by
  have h1 := (fallHeight_spec hv).1
  have h2 := (returnHeight_spec hv).1
  refine ⟨fun h => ⟨(lt_bumpTurns_iff hv).1 ?_, h.2⟩, fun h => ⟨abs_lt.2 ⟨?_, ?_⟩, h.2⟩⟩
  · have h3 := h.2.1.trans h.2.2
    rw [bumpShift] at h3
    exact lt_of_mul_lt_mul_left (by linarith) Real.two_pi_pos.le
  · linarith [h.1.1, h1.1]
  · linarith [h.1.2, h2.2]

/-- **A lens disc is in the closed lens.** -/
theorem IsLensDisc.mem {w : ℂ → ℝ × ℝ} (hw : IsLensDisc F n v w) (hv : v ∈ Ioo (0 : ℝ) n) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    (w z).2 ∈ Icc (fallHeight n v) (returnHeight n v) ∧ F.s₀ + bumpShift n (w z).2 ≤ (w z).1 ∧
      (w z).1 ≤ F.s₀ - 2 * π * v := by
  have hc := (isShift_bumpShift n).contDiff.continuous.comp (continuous_snd (X := ℝ))
  have hcl : IsClosed {p : ℝ × ℝ | p.2 ∈ Icc (fallHeight n v) (returnHeight n v) ∧
      F.s₀ + bumpShift n p.2 ≤ p.1 ∧ p.1 ≤ F.s₀ - 2 * π * v} :=
    (isClosed_Icc.preimage continuous_snd).inter
      ((isClosed_le (hc.const_add F.s₀) continuous_fst).inter
        (isClosed_le continuous_fst continuous_const))
  have h1 : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  exact hcl.closure_subset_iff.2 (fun p hp => ⟨Ioo_subset_Icc_self ((mem_lensRegion_iff hv).1 hp).1,
    hp.2.1.le, hp.2.2.le⟩)
    ((hw.mapsTo.mono_right Subset.rfl).closure_of_continuousOn (h1 ▸ hw.continuousOn) (h1 ▸ hz))

end RefinedNotions.OpenBookClass

end
