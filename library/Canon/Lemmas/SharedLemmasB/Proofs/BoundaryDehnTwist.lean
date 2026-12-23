/-
The left boundary twist is the inverse of the Dehn twist about the middle of a collar.
-/
import Canon.Lemmas.Checks.Proofs.DehnTwistUnique
import Canon.Lemmas.StableMappingClass.BoundaryTwist.RightTwist

/-!
# Boundary twists are Dehn twists

`Surface.IsDehnTwist` is the right-handed Dehn twist about a curve, and
`StableMappingClass.IsLeftBoundaryTwist` is the left-handed twist along a boundary circle.  The
second is the inverse of the first for the curves parallel to a boundary circle.

## Main results

* `SharedLemmasB.isLeftBoundaryTwist_iff_isDehnTwist`: a mapping class is a left boundary twist
  exactly when its inverse is the Dehn twist about the middle circle of a collar.
-/

open scoped Manifold ContDiff
open Set Topology Surface StableMappingClass

namespace SharedLemmasB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-- A mapping class is a left boundary twist exactly when its inverse is the right-handed Dehn
twist about the middle circle of a collar of a boundary circle. -/
theorem isLeftBoundaryTwist_iff_isDehnTwist {t : Mod o (∅ : Set S)} :
    IsLeftBoundaryTwist o t ↔ ∃ a : Circle × Icc (0 : ℝ) 1 → S, IsEmbedding a ∧
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ a ∧
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a ∧
      a '' {p | (p.2 : ℝ) = 0} ⊆ I.boundary S ∧
      IsDehnTwist o ∅ (a '' {p | (p.2 : ℝ) = 1 / 2}) t⁻¹ := by
  rw [isLeftBoundaryTwist_iff_right]
  constructor
  · rintro ⟨a, f, ha, has, hor, hbd, hfa, hfo, hmk⟩
    exact ⟨a, ha, has, hor, hbd, a, f, ha, has, hor, disjoint_empty _, rfl, hfa, hfo, hmk⟩
  · rintro ⟨a, ha, has, hor, hbd, hD⟩
    obtain ⟨f, hfa, hfo⟩ := AnnulusExtension.exists_twist o ha.injective has
      (AnnulusExtension.bijective_mfderiv_of_preserves hor) (disjoint_empty (range a))
    exact ⟨a, f, ha, has, hor, hbd, hfa, hfo, Checks.eq_of_isDehnTwist
      ⟨a, f, ha, has, hor, disjoint_empty _, rfl, hfa, hfo, rfl⟩ hD⟩

end SharedLemmasB
