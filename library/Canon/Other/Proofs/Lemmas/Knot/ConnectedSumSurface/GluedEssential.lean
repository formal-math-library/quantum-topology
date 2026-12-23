import Canon.Other.Proofs.Lemmas.Knot.CableSurface.GluedInjective
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.Essential
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.SeamedBoundary
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.SeamedSurface
import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComponentInheritance
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover

/-!
# Glued line surfaces in knot exteriors

In the exterior of a tube a line surface that is injective on fundamental groups and boundary
injective is line injective, by the universal covering. A component of a surface glued from two of
these that meets the boundary torus in curves of one slope has that boundary slope.

## Main results

* `Canon.ConnectedSumSurface.LineSurface.isLineInjective_of_isTube`
* `Canon.ConnectedSumSurface.SeamedLines.exists_hasBoundarySlope`
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon.ConnectedSumSurface

variable {τ : SolidTorus → SphereThree}

/-- In the exterior of a tube an injective, boundary injective line surface is line injective. -/
theorem LineSurface.isLineInjective_of_isTube (hτ : IsTube τ)
    (P : LineSurface (knotExterior τ)) (hS : IsTopologicalManifoldWithBoundary 2 P.carrier)
    (hinj : IsPi1Injective P.carrier) (hb : P.IsBoundaryInjective) : P.IsLineInjective := by
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : PreconnectedSpace SphereThree := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0 1)
  have := hτ.pathConnectedSpace_knotExterior
  have := hτ.locallyPathConnectedSpace_knotExterior
  have := hS.locallyPathConnectedSpace
  obtain ⟨E, _, p, hp, hsurj, _, _⟩ := exists_simplyConnected_covering
    (CableSurface.exists_nullLoops_nhds_knotExterior manifoldInterior_eq_univ_of_chartedSpace hτ)
  exact P.isLineInjective hp hsurj hb hinj

variable {M : Bool → Type} [∀ s, TopologicalSpace (M s)] (hτ : IsTube τ)
  (S : SeamedLines M (knotExterior τ))
  (houter : ∀ z, S.outer z = hτ.isTubeFamily.boundaryTorus () z)
  (hincl : ∀ (s : Bool) {a b : M s} (γ δ : Path a b),
    (γ.map (S.incl s).continuous).Homotopic (δ.map (S.incl s).continuous) → γ.Homotopic δ)
  (hline : ∀ s, (S.surface s).IsLineInjective)
  (hmer : ∀ (s : Bool) {a b : M s} (γ γ' : Path a b) (L L' : C(I, ℝ × ℝ)), L 0 = L' 0 →
    (∀ t, (S.surface s).plane (L t) = γ t) → (∀ t, (S.surface s).plane (L' t) = γ' t) →
    γ.Homotopic γ' → (L 1).2 = (L' 1).2)
  (hinj : ∀ s, IsPi1Injective (S.surface s).carrier)
  (hsurf : ∀ s, IsTopologicalManifoldWithBoundary 2 (S.surface s).carrier)
  (hbd : ∀ s, manifoldBoundary 3 (M s) = range (S.surface s).torus)
  (hreach : ∀ s, 1 ≤ (S.surface s).reach)
  (hspeed : ∀ z, 0 ≤ seamSign true z → (S.surface true).torus z ∈ (S.surface true).carrier →
    (S.surface true).speed z = (S.surface false).speed (seamFlip z))
  (hmeet : ∀ s, ∀ a ∈ (S.surface s).carrier,
    ∃ z, (S.surface s).torus z ∈ connectedComponentIn (S.surface s).carrier a)
  {c : S.seam × Ioo (-1 : ℝ) 1 → knotExterior τ} (hc : IsOpenEmbedding c)
  (hc0 : ∀ x : S.seam, c (x, ⟨0, by simp⟩) = x)
  (hside : ∀ s, ∀ z ∈ range c,
    z ∈ S.half s ↔ 0 ≤ SeamPaths.sideSign s * TwoSidedLift.height c z)

include hτ houter hincl hline hmer hinj hsurf hbd hreach hspeed hmeet hc hc0 hside in
/-- A component of the glued surface has the slope of the curves in which it meets the torus. -/
theorem SeamedLines.exists_hasBoundarySlope {r : OnePoint ℚ} (hne : S.glued.Nonempty)
    (hrep : ∀ z ∈ S.outer ⁻¹' S.glued,
      (Slope.ofRat r).IsRepresentedBy (connectedComponentIn (S.outer ⁻¹' S.glued) z)) :
    ∃ C : Set (knotExterior τ), IsConnected C ∧ IsTwoSided C ∧ IsBoundaryPi1Injective C ∧
      HasBoundarySlope hτ C (Slope.ofRat r) := by
  set T := hτ.isTubeFamily.boundaryTorus ()
  have hT : ⇑S.outer = T := funext houter
  rw [hT] at hrep
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : PreconnectedSpace SphereThree := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0 1)
  have := hτ.pathConnectedSpace_knotExterior
  have := hτ.locallyPathConnectedSpace_knotExterior
  have := fun s => (hsurf s).locallyPathConnectedSpace
  obtain ⟨hglued, h2, -⟩ := S.isProperlyEmbeddedSurface_glued hsurf hbd hreach hspeed
  have hF := hglued.isSurface
  have hX : manifoldBoundary 3 (knotExterior τ) = range S.outer := by
    rw [hT]
    exact hτ.manifoldBoundary_knotExterior manifoldInterior_eq_univ_of_chartedSpace
  obtain ⟨E, _, p, hp, hsurj, _, _⟩ := exists_simplyConnected_covering
    (CableSurface.exists_nullLoops_nhds_knotExterior manifoldInterior_eq_univ_of_chartedSpace hτ)
  have hnull : ∀ z : S.glued, ∃ N ∈ 𝓝 z, ∀ (a : S.glued) (l : Path a a),
      range l ⊆ N → l.Homotopic (Path.refl a) := fun z => by
    obtain ⟨U, -, hU, hzU, hs⟩ := hF.exists_isSimplyConnected_nhds z univ Filter.univ_mem
    have := hs.simplyConnectedSpace
    refine ⟨U, hU.mem_nhds hzU, fun a l hl => ?_⟩
    let l' : Path (⟨a, hl ⟨0, l.source⟩⟩ : U) ⟨a, hl ⟨0, l.source⟩⟩ :=
      { toFun := fun t => ⟨l t, hl ⟨t, rfl⟩⟩
        source' := Subtype.ext l.source
        target' := Subtype.ext l.target }
    exact (SimplyConnectedSpace.paths_homotopic l' (Path.refl _)).map
      ⟨Subtype.val, continuous_subtype_val⟩
  have h1 := S.isPi1Injective_glued hincl hline hnull hp hsurj hc hc0 hside hinj
  have hb := S.isBoundaryPi1Injective_glued hsurf hbd hreach hspeed hX fun _ _ α β hβ h =>
    S.exists_path_homotopic_outer hincl hline hmer hnull hp hsurj hc hc0 hside α β hβ h
  obtain ⟨x, hx⟩ := hne
  set C := connectedComponentIn S.glued x
  have hC := hF.connectedComponentIn hx
  have hC2 := h2.connectedComponentIn hF hx
  obtain ⟨_, hy, z, rfl⟩ := S.connectedComponentIn_glued_meets_outer hmeet hx
  have hz : T z ∈ C := hT ▸ hy
  refine ⟨C, ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩, hC2,
    hb.connectedComponentIn hF hx, HasBoundarySlope.of_isPi1Injective hτ
      (h2.isProperlyEmbeddedSurface_connectedComponentIn hF S.isClosed_glued hx)
      ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
      (h1.connectedComponentIn x) (hb.connectedComponentIn hF hx) ⟨z, hz⟩ (fun w hw => ?_)
      fun p hp => hC2.exists_flat_chart hC hp⟩
  have hsub : C ⊆ S.glued := connectedComponentIn_subset _ _
  have heq : connectedComponentIn (T ⁻¹' C) w = connectedComponentIn (T ⁻¹' S.glued) w := by
    refine subset_antisymm (connectedComponentIn_mono _ (preimage_mono hsub)) ?_
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (hsub hw)) fun v hv => ?_
    show T v ∈ C
    rw [show C = connectedComponentIn S.glued (T w) from connectedComponentIn_eq hw]
    refine (isPreconnected_connectedComponentIn.image _
      ((hT ▸ S.outer.continuous : Continuous T)).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn (hsub hw)))
      (image_subset_iff.2 (connectedComponentIn_subset _ _)) (mem_image_of_mem _ hv)
  rw [heq]
  exact hrep w (hsub hw)

end Canon.ConnectedSumSurface

end
