/-
Small 3-manifolds, by surfaces that are injective on fundamental groups.
-/
import Canon.Lemmas.Links3.Proofs.ThreeManifold.Small

/-!
# Small 3-manifolds and fundamental groups

Culler and Shalen, on whom Bullock's theorem about small 3-manifolds rests, find surfaces whose
fundamental group injects. In a compact orientable 3-manifold these are the incompressible ones, by
the loop theorem, so smallness may be tested on them.

## Main result

* `Manifold3.isSmall_iff_forall_isPi1Injective`
-/

open Metric

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- **A compact orientable 3-manifold is small if and only if it contains no surface that is
injective on fundamental groups and not boundary parallel**; spheres that bound a ball and discs
that can be pushed into the boundary do not count. -/
theorem isSmall_iff_forall_isPi1Injective [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (o : TopManifold.Orientation 3 M) :
    IsSmall M ↔ ∀ S : Set M, TopManifold.IsProperSubmanifold 3 2 S → IsConnected S →
      IsTwoSided S → IsPi1Injective S →
      (Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ¬ BoundsBall S) →
      (Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) → ¬ IsIsotopicIntoBoundary S) →
      IsBoundaryParallel S := by
  have hor := Export.isOrientableManifold_three_of_orientation hM ⟨o⟩
  refine ⟨fun h S hp hc h2 hinj hb hd => by_contra fun hn =>
    h ⟨S, hp, hp.2.1.isCompact, hc, h2, ?_, hn⟩, ?_⟩
  · by_cases hs : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    · exact .inr ⟨hs, hb hs⟩
    have hp' := hp.isProperlyEmbeddedSurface h2 hM
    have h2' := h2.toOther hM (hp.isTopologicalManifold hM)
    have hself := fun x hx => hc.isPreconnected.connectedComponentIn (x := x) (F := S) hx
    have hS : Canon.IsIncompressible S := by
      refine ⟨hp', hinj, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;> rw [hself x hx]
      · exact ⟨fun e => hs ⟨e⟩⟩
      · exact h2'.isEmpty_homeomorph_projectivePlane hp'.isSurface hor
      · exact fun ⟨e⟩ h' => hd ⟨e.trans Complex.closedBallHomeomorphEuclidean.symm⟩
          (h'.isIsotopicIntoBoundary hM hp'.isSurface)
    exact .inl (hS.toManifold3 hM h2' hc hd)
  · rintro h ⟨S, hp, hK, hc, h2, hS | ⟨⟨e⟩, hb⟩, hn⟩
    · obtain ⟨x, hx⟩ := hc.nonempty
      have hself := hc.isPreconnected.connectedComponentIn hx
      exact hn (h S hp hc h2 (hS.toOther h2 hc).isPi1Injective
        (fun e => absurd (hself.symm ▸ e) (hS.2.2.2.2.2.1 x hx))
        fun e hi => hS.2.2.2.2.2.2.2.1 x hx (hself.symm ▸ ⟨e, hi⟩))
    · have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
      have : SimplyConnectedSpace S := e.toHomotopyEquiv.simplyConnectedSpace
      exact hn (h S hp hc h2 (fun x => Function.injective_of_subsingleton _) (fun _ => hb)
        fun ⟨f⟩ => (isEmpty_homeomorph_closedBall_sphere.false (f.symm.trans e)).elim)

end Manifold3
