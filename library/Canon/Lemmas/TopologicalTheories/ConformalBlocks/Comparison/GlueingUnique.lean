/-
The glueing of a marked surface is unique.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.GlueingLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.MapPinch

/-!
# Uniqueness of the glued marked surface

Two glueings of one marked surface at one ordered pair of marked points, by the same or by two
different glueing maps, are the same marked surface: some diffeomorphism from one to the other
preserves the orientation, the marked points, their rays and the Lagrangian subgroups.  It lies over
a diffeomorphism of the surface which is isotopic to the identity.

## Main results

* `BordismB.MarkedSurface.Glueing.exists_markedDiffeo`: uniqueness of the glued marked surface.
-/

open BordismB BordismB.MarkedSurface
open scoped Manifold

noncomputable section

namespace BordismB.MarkedSurface.Glueing

variable {S S₁ S₂ : MarkedSurface} {p q : S.points}
  {c c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- **The glued marked surface is unique**: any two glueings of a marked surface at one ordered
pair of marked points differ by a diffeomorphism of marked surfaces which is glued from the
identity and carries one Lagrangian subgroup to the other.  The glueing maps may differ. -/
theorem exists_markedDiffeo (G₁ : S.Glueing p q c S₁) (G₂ : S.Glueing p q c₂ S₂) :
    ∃ f : Morphism.MarkedDiffeo S₁ S₂,
      G₁.IsGluedMorphism G₂ (Morphism.id S) ⟨Quot.mk _ f, 0⟩ ∧
        Morphism.push (Quot.mk _ f) S₁.lagrangian = S₂.lagrangian := by
  obtain ⟨f, hf⟩ := FarTopology.ConformalBlocks.exists_isGluedMorphism G₁ G₂
    ⟨Diffeomorph.refl (𝓡 2) S.surface.carrier _, Morphism.isMarkedDiffeo_refl S⟩ rfl rfl
  refine ⟨f, hf, ?_⟩
  obtain ⟨-, h, h', hh, hh', hp, hq, hc⟩ := hf
  have hone : Morphism.push (Morphism.invClass (Quot.mk _ h)) S.lagrangian = S.lagrangian := by
    rw [hh]
    exact Morphism.push_oneClass S.lagrangian
  have key : Morphism.push (Morphism.invClass (Quot.mk _ f)) S₂.lagrangian = S₁.lagrangian := by
    rw [G₁.lagrangian_eq, ← show Quot.mk _ h' = Quot.mk _ f from hh']
    rw [← hone]
    exact G₁.push_symm_lagrangian_eq G₂ h h' hp hq hc
  rw [← key, ← Morphism.push_compClass, Morphism.compClass_invClass, Morphism.push_oneClass]

end BordismB.MarkedSurface.Glueing
