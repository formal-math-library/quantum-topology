/-
The left boundary twist through the right-handed twist of a collar.
-/
import Canon.StableMappingClass.BoundaryTwist

/-!
# The left boundary twist and the right-handed twist

The right-handed twist of a collar is inverse to the left one, so a class is a left boundary twist
exactly when its inverse is represented by the right-handed twist of a collar.

## Main results

* `StableMappingClass.isLeftBoundaryTwist_iff_right`.
-/

open scoped Manifold ContDiff
open Set Topology Surface.AnnulusTwist

namespace StableMappingClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-- A homeomorphism that is the twist by `s` turns on a collar and the identity off it has an
inverse that is the twist by `-s` turns there and the identity off it. -/
theorem inv_twist_of_twist {a : Circle × Icc (0 : ℝ) 1 → S}
    {f : Surface.diffeoGroup o (∅ : Set S)} {s : ℝ}
    (hfa : ∀ p, (f : S ≃ₜ S) (a p) = a (twist s p))
    (hfo : ∀ x, x ∉ range a → (f : S ≃ₜ S) x = x) :
    (∀ p, ((f⁻¹ : Surface.diffeoGroup o (∅ : Set S)) : S ≃ₜ S) (a p) = a (twist (-s) p)) ∧
      ∀ x, x ∉ range a → ((f⁻¹ : Surface.diffeoGroup o (∅ : Set S)) : S ≃ₜ S) x = x := by
  refine ⟨fun p => (Homeomorph.symm_apply_eq (f : S ≃ₜ S)).2 ?_,
    fun x hx => (Homeomorph.symm_apply_eq (f : S ≃ₜ S)).2 (hfo x hx).symm⟩
  rw [hfa, ← Homeomorph.mul_apply, ← twist_add, add_neg_cancel, twist_zero]
  rfl

/-- A class is a left boundary twist exactly when its inverse is represented by the right-handed
twist of a collar with its bottom in the boundary. -/
theorem isLeftBoundaryTwist_iff_right {t : Surface.Mod o (∅ : Set S)} :
    IsLeftBoundaryTwist o t ↔
      ∃ (a : Circle × Icc (0 : ℝ) 1 → S) (f : Surface.diffeoGroup o (∅ : Set S)),
        IsEmbedding a ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ a ∧
        (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o a ∧
        a '' {p | (p.2 : ℝ) = 0} ⊆ I.boundary S ∧
        (∀ p, (f : S ≃ₜ S) (a p) = a (twist 1 p)) ∧
        (∀ x, x ∉ range a → (f : S ≃ₜ S) x = x) ∧
        (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = t⁻¹ := by
  constructor
  · rintro ⟨a, f, ha, has, hor, hbd, hfa, hfo, hmk⟩
    obtain ⟨h1, h2⟩ := inv_twist_of_twist hfa hfo
    rw [neg_neg] at h1
    exact ⟨a, f⁻¹, ha, has, hor, hbd, h1, h2, by rw [QuotientGroup.mk_inv, hmk]⟩
  · rintro ⟨a, f, ha, has, hor, hbd, hfa, hfo, hmk⟩
    obtain ⟨h1, h2⟩ := inv_twist_of_twist hfa hfo
    exact ⟨a, f⁻¹, ha, has, hor, hbd, h1, h2, by rw [QuotientGroup.mk_inv, hmk, inv_inv]⟩

end StableMappingClass
