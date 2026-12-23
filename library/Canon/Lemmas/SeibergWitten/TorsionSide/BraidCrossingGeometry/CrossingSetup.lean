/-
The link in the 3-sphere at a crossing, with its tube.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BoxAuxiliary
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BoxSphere
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.CircleTurn
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.CrossingFillings

/-!
# The link at a crossing

In the 3-sphere a link in space with a box, an auxiliary knot and the crossing circle of the box
form a link, and for every tube of it that preserves orientation a tube with the same solid tori
off the circle and that of the box at it, all thinned, meets the linking conditions of a crossing
and is turned once, in either sense, by the twist of the box, which carries the link to the
twisted one.

## Main results

* `Kirby.CrossingCircle.IsBox.exists_crossingLink`: the link with its tube and twist.
-/

open Knot SeibergWitten.TorsionSide
open scoped Manifold

noncomputable section

namespace Kirby.CrossingCircle.IsBox

/-- **Every crossing is changed by the turn of a crossing link's circle.** -/
theorem exists_crossingLink {m : ℕ} {L₀ L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {a b : Fin m} {Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (h : IsBox L₀ a b Φ)
    (hL₁ : ∀ j t, L₁ j t = twistMap Φ (L₀ j t)) :
    ∃ (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 2)) (s : ℤˣ) (k : ℤ),
      (∀ j t, L j.castSucc.castSucc t = L₀.toSphere j t) ∧
        (∀ j t, twistMap (stereoInv ∘ Φ) (L j.castSucc.castSucc t) = L₁.toSphere j t) ∧
        (∀ t : ℝ, L (Fin.last (m + 1)) t =
          stereoInv (Φ (0, 3 * Complex.exp (t * Complex.I)))) ∧
        ∀ T₀ : Tube L, T₀.PreservesOrientation (Manifold.sphereOrientation 3) →
          ∃ (T : Tube L) (q : ℤ) (ε : ℝ), 0 < ε ∧ IsCrossingLink T s k ∧ (q = 1 ∨ q = -1) ∧
            TubeTurn T (Manifold.sphereOrientation 3) q (twistMap (stereoInv ∘ Φ)) ∧
            (∀ t w, T (Fin.last (m + 1)) (t, w) = stereoInv (Φ (tubeCoord
              (t, ε • Clasper.discShrink (if q = 1 then w else (starRingEnd ℂ) w))))) ∧
            ∀ (j : Fin (m + 1)) t w,
              T j.castSucc (t, w) = T₀ j.castSucc (t, ε • Clasper.discShrink w) := by
  obtain ⟨K, τ, ν, hτ, hν, hK, hKc, -, hlk, hsum⟩ := h.exists_auxiliary
  rw [K.linkingNumber_symm] at hlk
  have hcirc : ∀ t : ℝ, K.toSphere (Fin.last (m + 1)) t =
      (stereoInv ∘ Φ) (0, 3 * Complex.exp (t * Complex.I)) := fun t => congrArg stereoInv (hKc t)
  have hlink : ∀ j t, K.toSphere j.castSucc.castSucc t = L₀.toSphere j t := fun j t =>
    congrArg stereoInv (hK j t)
  refine ⟨K.toSphere, (Int.isUnit_iff.2 hν).unit, τ, hlink, fun j t => ?_, hcirc, fun T₀ hT₀ => ?_⟩
  · rw [hlink, h.toSphere_twistedLink hL₁]
  · obtain ⟨T, q, ε, hε, hq, hor, hturn, hfr, htube, hrest⟩ :=
      exists_circleTurn h.toSphere T₀ hT₀ hcirc
    exact ⟨T, q, ε, hε, ⟨hor, hfr, h.sum_sphereLinkingNumber_circle hK hKc,
      (K.sphereLinkingNumber_toSphere _ _).trans hlk,
      (Finset.sum_congr rfl fun j _ => K.sphereLinkingNumber_toSphere _ _).trans hsum,
      by rcases hτ with rfl | rfl <;> norm_num⟩, hq, hturn, htube,
      hrest⟩

end Kirby.CrossingCircle.IsBox

end
