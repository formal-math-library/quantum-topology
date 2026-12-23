import Canon.Bridge.Proofs.Export.Waldhausen.CompactOrientable
import Canon.Bridge.Proofs.Manifold3.BoundsBall
import Canon.Bridge.Proofs.Manifold3.Incompressible
import Canon.Bridge.Proofs.Manifold3.InnermostDisc
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Topology.NotHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.Closed
import Canon.Other.Proofs.Manifold.ThreeManifold.Small
import Canon.Topology.ThreeManifold.Small

/-!
# Small 3-manifolds

The proofs call a surface of a 3-manifold incompressible when it is injective on fundamental groups
and no sphere bounding a ball, and ask that all of them be parallel to the boundary. Officially the
surfaces are the incompressible ones and the spheres that bound no ball. By the loop theorem the
proofs have, besides these, only two-sided projective planes, which an orientable manifold does not
contain, and discs that are isotopic into the boundary. So the two notions agree in closed
orientable 3-manifolds, and in compact orientable ones up to a clause on such discs.

## Main results

* `Published3.Links.boundsBall_iff_boundsBall`, `Published3.Links.isBoundaryParallel_iff`
* `Published3.Links.isSmall_of_hasOnlyBoundaryParallelIncompressibleSurfaces`
* `Published3.Links.hasOnlyBoundaryParallelIncompressibleSurfaces_iff_isSmall_and_forall_disc`
* `Published3.Links.hasOnlyBoundaryParallelIncompressibleSurfaces_iff_isSmall`
-/

open Set Topology Metric

namespace Published3.Links

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- In a 3-manifold the inside of an embedded ball is open, so the two ways to bound a ball
agree. -/
theorem boundsBall_iff_boundsBall (hM : TopManifold.IsTopologicalManifold 3 M) :
    Canon.BoundsBall S ↔ Manifold3.BoundsBall S := by
  refine ⟨fun ⟨f, hf, hfS⟩ => ⟨f, hf, ?_, hfS⟩, fun h => h.toOther⟩
  classical
  let F : EuclideanSpace ℝ (Fin 3) → M := fun v =>
    if hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 then f ⟨v, hv⟩ else f ⟨0, by simp⟩
  have hF : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, F p = f p := fun p => dif_pos p.2
  have hball : f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} =
      F '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, mem_ball_zero_iff.2 hp, hF p⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, (hF _).symm⟩
  rw [hball]
  refine (Canon.isOpen_image_and_subset_manifoldInterior hM.toOther isOpen_ball ?_ ?_).1
  · have hc : Continuous ((closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).domRestrict F) :=
      hf.continuous.congr fun p => (hF p).symm
    exact (continuousOn_iff_continuous_domRestrict.2 hc).mono ball_subset_closedBall
  · intro v hv w hw hvw
    rw [hF ⟨v, ball_subset_closedBall hv⟩, hF ⟨w, ball_subset_closedBall hw⟩] at hvw
    exact congrArg Subtype.val (hf.injective hvw)

/-- On compact properly embedded surfaces the two notions of boundary parallel agree. -/
theorem isBoundaryParallel_iff (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : Canon.IsProperlyEmbeddedSurface S) (hK : IsCompact S) :
    Canon.IsBoundaryParallel S ↔ Manifold3.IsBoundaryParallel S := by
  have := hM.t2Space
  have := isCompact_iff_compactSpace.1 hK
  unfold Manifold3.IsBoundaryParallel Manifold3.IsBoundaryParallelRel Canon.IsBoundaryParallel
  rw [hM.boundary_eq_other]
  exact ⟨fun ⟨h, hh, h0, h1, hs⟩ => ⟨h, hh.isEmbedding, h0, h1, fun x hx =>
      hs x ((hS.mem_boundary_iff x).2 hx)⟩,
    fun ⟨h, hh, h0, h1, hs⟩ => ⟨h, hh.continuous.isClosedEmbedding hh.injective, h0, h1,
      fun x hx => hs x ((hS.mem_boundary_iff x).1 hx)⟩⟩

/-- A 3-manifold whose incompressible surfaces in the sense of the proofs are boundary parallel is
small. -/
theorem isSmall_of_hasOnlyBoundaryParallelIncompressibleSurfaces
    (hM : TopManifold.IsTopologicalManifold 3 M)
    (h : Canon.HasOnlyBoundaryParallelIncompressibleSurfaces M) : ThreeManifold.IsSmall M := by
  refine ⟨hM, fun S ⟨hp, hK, hc, h2, hS⟩ => ?_⟩
  have hp' := hp.isProperlyEmbeddedSurface h2 hM
  have h2' := h2.toOther hM (hp.isTopologicalManifold hM)
  refine (isBoundaryParallel_iff hM hp' hK).1 ?_
  rcases hS with hi | ⟨⟨e⟩, hb⟩
  · have hi' := hi.toOther h2 hc
    obtain ⟨x, hx⟩ := hc.nonempty
    refine h S hp' hK hc h2' hi'.isPi1Injective fun ⟨e⟩ => ?_
    have := hi'.not_sphere x hx
    rw [hc.isPreconnected.connectedComponentIn hx] at this
    exact (this.false e).elim
  · have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have : SimplyConnectedSpace S := e.toHomotopyEquiv.simplyConnectedSpace
    exact h S hp' hK hc h2' (fun x => Function.injective_of_subsingleton _) fun _ h' =>
      hb ((boundsBall_iff_boundsBall hM).1 h')

/-- In a compact orientable 3-manifold the notion of the proofs is smallness together with the
clause that the discs isotopic into the boundary are boundary parallel. -/
theorem hasOnlyBoundaryParallelIncompressibleSurfaces_iff_isSmall_and_forall_disc
    [CompactSpace M] (hM : TopManifold.IsTopologicalManifold 3 M) (o : TopManifold.Orientation 3 M) :
    Canon.HasOnlyBoundaryParallelIncompressibleSurfaces M ↔ ThreeManifold.IsSmall M ∧
      ∀ D : Set M, TopManifold.IsProperSubmanifold 3 2 D → Manifold3.IsTwoSided D →
        Nonempty (D ≃ₜ closedBall (0 : ℂ) 1) → Manifold3.IsIsotopicIntoBoundary D →
          Manifold3.IsBoundaryParallel D := by
  have hor := Export.isOrientableManifold_three_of_orientation hM ⟨o⟩
  refine ⟨fun h => ⟨isSmall_of_hasOnlyBoundaryParallelIncompressibleSurfaces hM h,
    fun D hp h2 ⟨e⟩ _ => ?_⟩, fun ⟨h, hD⟩ S hp hK hc h2 hinj hb => ?_⟩
  · have := e.symm.compactSpace
    have hp' := hp.isProperlyEmbeddedSurface h2 hM
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    have : ContractibleSpace D := e.contractibleSpace
    have : ConnectedSpace D := e.symm.surjective.connectedSpace e.symm.continuous
    refine (isBoundaryParallel_iff hM hp' (isCompact_iff_compactSpace.2 inferInstance)).1
      (h D hp' (isCompact_iff_compactSpace.2 inferInstance)
        (isConnected_iff_connectedSpace.2 inferInstance)
        (h2.toOther hM (hp.isTopologicalManifold hM))
        (fun x => Function.injective_of_subsingleton _)
        fun ⟨f⟩ => (isEmpty_homeomorph_closedBall_sphere.false (e.symm.trans f)).elim)
  · refine (isBoundaryParallel_iff hM hp hK).2 ?_
    have h2' := h2.toManifold3
    by_cases hs : Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    · exact h.2 S ⟨hp.isProperSubmanifold, hK, hc, h2', .inr ⟨hs, fun h' => hb hs h'.toOther⟩⟩
    by_cases hd : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) ∧ Manifold3.IsIsotopicIntoBoundary S
    · exact hD S hp.isProperSubmanifold h2' hd.1 hd.2
    have hself := fun x hx => hc.isPreconnected.connectedComponentIn (x := x) (F := S) hx
    have hS : Canon.IsIncompressible S := by
      refine ⟨hp, hinj, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;> rw [hself x hx]
      · exact ⟨fun e => hs ⟨e⟩⟩
      · exact h2.isEmpty_homeomorph_projectivePlane hp.isSurface hor
      · exact fun ⟨e⟩ h' => hd ⟨⟨e.trans Complex.closedBallHomeomorphEuclidean.symm⟩,
          h'.isIsotopicIntoBoundary hM hp.isSurface⟩
    exact h.2 S ⟨hp.isProperSubmanifold, hK, hc, h2', .inl
      (hS.toManifold3 hM h2 hc fun e hi => hd ⟨e, hi⟩)⟩

/-- In a closed orientable 3-manifold the notion of the proofs is smallness. -/
theorem hasOnlyBoundaryParallelIncompressibleSurfaces_iff_isSmall [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (o : TopManifold.Orientation 3 M)
    (hb : TopManifold.boundary 3 M = ∅) :
    Canon.HasOnlyBoundaryParallelIncompressibleSurfaces M ↔ ThreeManifold.IsSmall M := by
  rw [hasOnlyBoundaryParallelIncompressibleSurfaces_iff_isSmall_and_forall_disc hM o]
  refine and_iff_left fun D _ _ ⟨e⟩ hi => ?_
  rw [Manifold3.isIsotopicIntoBoundary_iff_eq_empty_of_boundary_eq_empty hb] at hi
  exact absurd hi (nonempty_iff_ne_empty.1 ⟨_, (e.symm ⟨0, by simp⟩).2⟩)

end Published3.Links
