/-
The decorated surface of the sphere with two marked poles.
-/
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PoleDiscs

/-!
# The decorated sphere with two marked poles

The sphere with its two poles marked becomes the sphere with two positive points, framed by
positive multiples of the images of `1` under the discs about the poles.

## Main results

* `QuantisationTheory.SkeinFunctor.exists_mark_twoSphere`: the points of the sphere.
-/

open BordismB BordismB.MarkedSurface DGGPR Set
open FarTopology.ConformalBlocks FarTopology.PoleDiscs
open FarTopology.RoundSphere (pos neg)
open scoped Manifold ContDiff

noncomputable section

universe u

namespace QuantisationTheory.SkeinFunctor

variable {C : Type u}

/-- **The sphere with two marked poles**: exactly two points, each at its pole, positive, with
its colour and framed by a positive multiple of the image of `1` under the disc about the
pole. -/
theorem exists_mark_twoSphere (δ : SurfaceDecoration twoSphere) (col : twoSphere.points → C) :
    (δ.decorate col univ).marks.ncard = 2 ∧
    (∃ m ∈ (δ.decorate col univ).marks, m.pt = poleDisc pos 0 ∧ m.positive = true ∧
      m.colour = col northPoint ∧ ∃ c : ℝ, 0 < c ∧ (m.vec : EuclideanSpace ℝ (Fin 2)) =
        c • mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc pos) 0 (1 : ℂ)) ∧
    (∃ m ∈ (δ.decorate col univ).marks, m.pt = poleDisc neg 0 ∧ m.positive = true ∧
      m.colour = col southPoint ∧ ∃ c : ℝ, 0 < c ∧ (m.vec : EuclideanSpace ℝ (Fin 2)) =
        c • mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc neg) 0 (1 : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · show (δ.mark col '' univ).ncard = 2
    rw [Set.ncard_image_of_injective _ fun p q h => Subtype.ext (congrArg MarkedPoint.pt h),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact (Finset.card_cons poleDisc_zero_notMem).trans
      (congrArg (· + 1) (Finset.card_singleton _))
  · obtain ⟨hv, e⟩ := (δ northPoint).2
    exact ⟨δ.mark col northPoint, ⟨_, mem_univ _, rfl⟩, rfl, rfl, rfl,
      ((ray_eq_iff hv (mfderiv_poleDisc_ne_zero pos)).1
        (e.trans (discRay_poleDisc pos))).exists_pos_right hv
          (mfderiv_poleDisc_ne_zero pos)⟩
  · obtain ⟨hv, e⟩ := (δ southPoint).2
    exact ⟨δ.mark col southPoint, ⟨_, mem_univ _, rfl⟩, rfl, rfl, rfl,
      ((ray_eq_iff hv (mfderiv_poleDisc_ne_zero neg)).1
        (e.trans (discRay_poleDisc neg))).exists_pos_right hv
          (mfderiv_poleDisc_ne_zero neg)⟩

end QuantisationTheory.SkeinFunctor

end
