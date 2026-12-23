import Canon.Bridge.Proofs.Surface.BirmanHilden.GenusTwoTop
import Canon.Surface.Wajnryb.Proofs.Relations.ModelRelations

/-!
# The half turn of the standard surface is the hyperelliptic involution

`Canon.StandardSurface.halfTurnHomeo g` is the half turn of the standard surface of genus `g` about
its axis. It is a hyperelliptic involution in the sense of `Surface.IsHyperellipticHomeomorph`, and
up to conjugation it is the only one: the hyperelliptic involutions of a closed oriented surface
are the maps that a homeomorphism from the standard surface carries the half turn to.

## Main results

* `Published3.Links.HalfTurn.isHyperellipticHomeomorph_halfTurn`
* `Published3.Links.HalfTurn.isHyperellipticHomeomorph_iff`
-/

open Function
open scoped Manifold

namespace Published3.Links.HalfTurn

open Canon.StandardSurface

/-- The half turn of the standard surface is a hyperelliptic involution. -/
theorem isHyperellipticHomeomorph_halfTurn (g : ℕ) :
    Surface.IsHyperellipticHomeomorph (leftOrientation g) g (halfTurnHomeo g) :=
  isHyperelliptic_halfTurnHomeo g

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ((⊤ : ℕ∞) : WithTop ℕ∞) S] {g : ℕ}

/-- **The hyperelliptic involutions are the conjugates of the half turn.** An orientation-preserving
homeomorphism of a closed oriented surface of genus `g` is a hyperelliptic involution exactly when
some homeomorphism from the standard surface carries the half turn to it. -/
theorem isHyperellipticHomeomorph_iff (Sg : Surface.ClosedOriented S g)
    (τ : Surface.homeoGroup Sg.orientation (∅ : Set S)) :
    Surface.IsHyperellipticHomeomorph Sg.orientation g τ ↔
      ∃ φ : Canon.HandlebodyProfile.Surface g ≃ₜ S, ∀ x,
        φ ((halfTurnHomeo g : Canon.HandlebodyProfile.Surface g ≃ₜ _) x) =
          (τ : S ≃ₜ S) (φ x) := by
  have h₀ := isHyperelliptic_halfTurnHomeo g
  constructor
  · intro h
    obtain ⟨q, hq, hfib⟩ := Surface.BirmanHilden.exists_isBranchedOver (closedOriented g) h₀
    obtain ⟨q', hq', hfib'⟩ := Surface.BirmanHilden.exists_isBranchedOver Sg h
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2))
      (Canon.HandlebodyProfile.Surface g)
    exact Surface.BirmanHilden.exists_homeomorph_intertwining (by omega) hq hfib hq' hfib'
  · rintro ⟨φ, hφ⟩
    refine ⟨fun y => ?_, ?_, Sg.isOfType⟩
    · obtain ⟨x, rfl⟩ := φ.surjective y
      rw [← hφ, ← hφ, h₀.1]
    · have hfix : fixedPoints (τ : S ≃ₜ S) = φ '' fixedPoints
          (halfTurnHomeo g : Canon.HandlebodyProfile.Surface g ≃ₜ _) := by
        ext y
        obtain ⟨x, rfl⟩ := φ.surjective y
        rw [φ.injective.mem_set_image, mem_fixedPoints_iff, mem_fixedPoints_iff, ← hφ,
          φ.injective.eq_iff]
      rw [hfix, Set.ncard_image_of_injective _ φ.injective, h₀.2.1]

end Published3.Links.HalfTurn
