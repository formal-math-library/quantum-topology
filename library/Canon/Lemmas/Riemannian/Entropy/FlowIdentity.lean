/-
Perelman's pointwise identity along a Ricci flow in coordinates.
-/
import Canon.Lemmas.Riemannian.Coordinate.Evolution
import Canon.Lemmas.Riemannian.Coordinate.Frame
import Canon.Lemmas.Riemannian.Coordinate.Laplacian
import Canon.Lemmas.Riemannian.Entropy.CoordinateIdentity

/-!
# The pointwise identity along a Ricci flow

For a Ricci flow in coordinates and a positive solution `u` of the conjugate heat equation the
function `∂v + Δv − R v` is non-negative.
-/

open scoped ContDiff Topology
open Filter Set

namespace Riemannian.Entropy

open Coord

variable {n : ℕ} {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}
  {y : Space n} {u : ℝ → Space n → ℝ} {I : Set ℝ} {a t : ℝ}

/-- The potential of a density smooth in time and space is smooth in time and space. -/
theorem contDiffOn_potential_time
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => u p.1 p.2) (I ×ˢ U))
    (hpos : ∀ s ∈ I, ∀ z ∈ U, 0 < u s z) (ha : ∀ s ∈ I, s < a) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => potential (a - p.1) (u p.1) p.2) (I ×ˢ U) :=
  ((hu.log fun p hp => (hpos p.1 hp.1 p.2 hp.2).ne').neg).sub
    (contDiffOn_const.mul ((contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_fst)).log
      fun p hp => (mul_pos (by positivity) (sub_pos.2 (ha p.1 hp.1))).ne'))

/-- Along a Ricci flow `∂v + Δv − R v` is non-negative. -/
theorem exists_hasDerivWithinAt_densityV (hG : IsFlowOn G I U) (hI : I.OrdConnected)
    (hI' : I.Nontrivial)
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => u p.1 p.2) (I ×ˢ U))
    (hpos : ∀ s ∈ I, ∀ z ∈ U, 0 < u s z) (ha : ∀ s ∈ I, s < a) (ht : t ∈ I) (hy : y ∈ U)
    (heq : ∀ z ∈ U, HasDerivWithinAt (fun s => u s z)
      (-lap (G t) (u t) z + scal (G t) z * u t z) I t) :
    ∃ N : ℝ, 0 ≤ N ∧ HasDerivWithinAt (fun s => densityV (G s) (a - s) (u s) y)
      (N - lap (G t) (densityV (G t) (a - t) (u t)) y +
        scal (G t) y * densityV (G t) (a - t) (u t) y) I t := by
  have hm := hG.isMetricOn t
  have hf := contDiffOn_potential_time hu hpos ha
  have hut := contDiffOn_slice hu ht
  have hft : ContDiffOn ℝ ∞ (potential (a - t) (u t)) U := contDiffOn_potential hut (hpos t ht)
  have hf' : ∀ z ∈ U, HasDerivWithinAt (fun s => potential (a - s) (u s) z)
      (potentialRate (G t) (a - t) (potential (a - t) (u t)) z) I t := fun z hz =>
    hasDerivWithinAt_potential hm hut (hpos t ht) hz (ha t ht) (heq z hz)
  have hP : HasDerivWithinAt
      (fun s => gradInner (G s) (potential (a - s) (u s)) (potential (a - s) (u s)) y)
      (2 * tensorInner (G t) (ric (G t)) (fun i j z => pd i (potential (a - t) (u t)) z *
          pd j (potential (a - t) (u t)) z) y +
        2 * gradInner (G t) (potential (a - t) (u t))
          (potentialRate (G t) (a - t) (potential (a - t) (u t))) y) I t :=
    (hG.hasDerivWithinAt_gradInner hI hI' hf hf ht hy hf' hf').congr_deriv (by
      rw [gradInner_comm hm (potentialRate (G t) (a - t) (potential (a - t) (u t)))]
      ring)
  exact ⟨_, mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (sub_pos.2 (ha t ht)).le)
      (hpos t ht y hy).le) (tensorInner_self_nonneg hm hy _),
    hasDerivWithinAt_densityV (fun s _ => hG.isMetricOn s) (fun s hs => contDiffOn_slice hu hs) hpos ht hy
      (ha t ht) (heq y hy) (hG.hasDerivWithinAt_scal hI hI' ht hy)
      (hG.hasDerivWithinAt_lap hI hI' hf ht hy hf') hP (bochner hm hft hy)⟩

end Riemannian.Entropy
