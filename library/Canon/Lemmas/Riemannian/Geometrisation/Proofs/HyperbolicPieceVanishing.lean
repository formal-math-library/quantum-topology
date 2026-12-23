/-
A hyperbolic piece makes the simplicial volume positive.
-/
import Canon.Lemmas.Hyperbolic.CentralCovolume
import Canon.Manifold3.GromovNorm.Proofs.Additivity.RelativeVolume
import Canon.Manifold3.GromovNorm.Proofs.KnotFormula.Pieces

/-!
# Pieces of a manifold without simplicial volume are not hyperbolic

A complete hyperbolic structure has positive volume, since it contains an embedded ball.  By
proportionality a compact connected 3-manifold whose interior has a complete hyperbolic structure
of finite volume has positive simplicial volume, hence positive simplicial volume with small
boundary.  So if the simplicial volume of a manifold vanishes and the simplicial volumes with
small boundary of some pieces add up to at most it, then none of the pieces is hyperbolic.

## Main results

* `Manifold3.completeStructure_volume_pos`: the volume of a structure is positive.
* `Manifold3.simplicialVolume_pos_of_completeStructure`: positivity of the simplicial volume.
* `Manifold3.not_exists_completeStructure_of_simplicialVolume_eq_zero`: no hyperbolic piece.
-/

open MeasureTheory Metric Set TopManifold
open scoped ENNReal

noncomputable section

universe u

namespace Manifold3

/-- The volume of a complete hyperbolic structure is positive: it contains an embedded ball. -/
theorem completeStructure_volume_pos {X : Type*} [TopologicalSpace X]
    (S : Hyperbolic.CompleteStructure X) : 0 < S.volume := by
  obtain ⟨r, hr, hball⟩ := Hyperbolic.exists_ball_disjoint_of_free S.free S.properlyDiscontinuous
    (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)
  exact (isOpen_ball.measure_pos volume ⟨_, mem_ball_self hr⟩).trans_le
    (le_iSup₂_of_le _ ⟨measurableSet_ball, hball⟩ le_rfl)

/-- A compact connected 3-manifold whose interior has a complete hyperbolic structure of finite
volume has positive simplicial volume. -/
theorem simplicialVolume_pos_of_completeStructure {P : Type u} [TopologicalSpace P]
    [CompactSpace P] [ConnectedSpace P] (hP : IsTopologicalManifold 3 P)
    (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 P)ᶜ)
    (S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ) (hS : S.volume ≠ ⊤) :
    0 < simplicialVolume μ := by
  have h := GromovThurston.toReal_volume_eq_v3_mul hP μ S hS
  have hpos : 0 < S.volume.toReal := ENNReal.toReal_pos (completeStructure_volume_pos S).ne' hS
  rw [h] at hpos
  exact pos_of_mul_pos_right hpos GromovThurston.v3_pos.le

/-- **No hyperbolic piece.**  If the simplicial volume of a manifold vanishes and the simplicial
volumes with small boundary of some compact connected pieces add up to at most it, then none of
these pieces has an interior with a complete hyperbolic structure of finite volume. -/
theorem not_exists_completeStructure_of_simplicialVolume_eq_zero {M : Type u} [TopologicalSpace M]
    {Ps : Type*} {Q : Ps → Type u} [∀ P, TopologicalSpace (Q P)]
    (μ : ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) M)ᶜ)
    (hμ : simplicialVolume μ = 0)
    (ν : ∀ P, ROrientation ℤ (2 + 1) ↥(TopManifold.boundary (2 + 1) (Q P))ᶜ)
    (hle : ∑' P, smallBoundaryVolume (ν P) ≤ ENNReal.ofReal (simplicialVolume μ)) (P : Ps)
    [CompactSpace (Q P)] [ConnectedSpace (Q P)] (hP : IsTopologicalManifold 3 (Q P)) :
    ¬∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 (Q P))ᶜ, S.volume ≠ ⊤ := by
  rintro ⟨S, hS⟩
  have hpos := simplicialVolume_pos_of_completeStructure hP (ν P) S hS
  have hle' : ENNReal.ofReal (simplicialVolume (ν P)) ≤ 0 :=
    calc ENNReal.ofReal (simplicialVolume (ν P)) ≤ smallBoundaryVolume (ν P) :=
          Additivity.ofReal_simplicialVolume_le _
      _ ≤ ∑' P, smallBoundaryVolume (ν P) := ENNReal.le_tsum P
      _ ≤ 0 := by simpa [hμ] using hle
  exact (ENNReal.ofReal_pos.2 hpos).not_ge hle'

end Manifold3
