/-
The mapping classes of a bordered surface on the stabiliser of the surface word.
-/
import Canon.Casson.Morita.Proofs.Core.Bridge
import Canon.HomologyCylinder.Surface
import Canon.Lemmas.HomologyCylinder.HoledTorusTwist
import Canon.Lemmas.HomologyCylinder.SurfaceTop

/-!
# The action on the fundamental group in a frame

Let a surface with one boundary circle carry a smooth structure.  A diffeomorphism that fixes the
boundary is a homeomorphism of the kind that the official action on the fundamental group at a
boundary point takes.  `FiniteTypeFoundations.MoritaCore.frameHom` is this action, read in a free
basis of the fundamental group in which the boundary is the surface word.

## Main results

* `Published3.Links.FrameHom.exists_piMap_eq_frameHom`.
-/

open AlgebraicTopology TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.FrameHom

open FiniteTypeFoundations.MoritaCore

variable {g : ℕ} (T : _root_.Surface.OneBoundary g) [ChartedSpace (EuclideanHalfSpace 2) T.carrier]
  [IsManifold (𝓡∂ 2) ∞ T.carrier] {o : Manifold.Orientation (𝓡∂ 2) T.carrier}

/-- A diffeomorphism that fixes the boundary preserves the fundamental class. -/
theorem mem_homeoGroup (f : _root_.Surface.diffeoGroup o (∅ : Set T.carrier)) :
    (f : T.carrier ≃ₜ T.carrier) ∈ T.homeoGroup := by
  have hfix : ∀ x ∈ T.boundary, (f : T.carrier ≃ₜ T.carrier) x = x := fun x hx =>
    f.2.1.2 x (boundary_eq_modelBoundary (n := 2) (X := T.carrier) ▸ hx)
  exact ⟨hfix, relativeHomology.map_apply_eq_self_of_eqOn
    ((subsingleton_homology_univ_iff 2).2 T.subsingleton_homology_two) _ _
      (fun x hx => hfix x hx) T.fundamentalClass⟩

/-- **The mapping classes read in a frame** act as the official action on the fundamental group. -/
theorem exists_piMap_eq_frameHom (hx₀ : T.basepoint ∈ (𝓡∂ 2).boundary T.carrier)
    (E : FundamentalGroup T.carrier T.basepoint ≃* FreeGroup (Fin g ⊕ Fin g))
    (γ : Path T.basepoint T.basepoint) (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary T.carrier)
    (hE : E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      _root_.Surface.surfaceRelator g)
    (f : _root_.Surface.diffeoGroup o (∅ : Set T.carrier)) :
    ∃ φ : T.homeoGroup, (φ : T.carrier ≃ₜ T.carrier) = f ∧ ∀ x : FreeGroup (Fin g ⊕ Fin g),
      (frameHom o hx₀ E γ hγ hE (QuotientGroup.mk f) : Aut g) x =
        E ((T.piMap (T.mappingClass φ)).1 (E.symm x)) :=
  ⟨⟨f, mem_homeoGroup T f⟩, rfl, fun _ => rfl⟩

end Published3.Links.FrameHom
