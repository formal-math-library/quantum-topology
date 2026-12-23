/-
Surgery presentations and results of surgery.
-/
import Canon.Export.CGP.SpherePresentation
import Canon.Lemmas.Kirby.SurgeryOriented
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Surgery presentations and results of surgery

An oriented 3-manifold is the result of surgery on a framed link of the 3-sphere in two senses.
For `Kirby.IsSurgery` it is the boundary of the 4-ball with 2-handles attached, up to a
homeomorphism that is smooth away from the handles.  For `Export.SurgeryPresentation` a map of the
sphere is given that makes it the complement of the link with solid tori glued in smoothly.  The
two agree: the framed links with the first property are those of the presentations.

## Main results

* `SharedLemmasB.isSurgery_iff_exists_isSurgeryAlong`: the result of surgery is given by a map.
* `SharedLemmasB.isSurgery_iff_exists_surgeryPresentation`: a framed link belongs to a presentation
  of the manifold exactly when the manifold is the result of surgery on it.
* `SharedLemmasB.isSurgery_surgeryPresentation`: the manifold of a presentation is the result of
  surgery on its link.
-/

open Metric Set Topology
open scoped Manifold ContDiff

namespace SharedLemmasB

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- An oriented 3-manifold is the boundary of the trace of a framed link exactly when some map of
the sphere exhibits it as the complement of the link with solid tori glued in. -/
theorem isSurgery_iff_exists_isSurgeryAlong :
    Kirby.IsSurgery L M o ↔ ∃ (T : Knot.Tube L.toLink)
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M), Export.IsSurgeryAlong L T o g := by
  constructor
  · intro h
    obtain ⟨T, hT, hlk⟩ :=
      Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
    have hdet : ∀ i : Fin n, (fun _ : Fin n => (0 : ℤ)) i * (fun _ : Fin n => (0 : ℤ)) i -
        (fun _ : Fin n => (1 : ℤ)) i * (fun _ : Fin n => (-1 : ℤ)) i = 1 := fun _ => by norm_num
    obtain ⟨oN, hs⟩ :=
      Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) T hT hdet
    have hN : Kirby.IsSurgery L _ oN := ⟨inferInstance, T, hlk,
      Kirby.Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery hs⟩
    obtain ⟨g, hg⟩ :=
      (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ T _ _ oN).1 hs
    have := hs.1
    have := hN.compactSpace
    have := hN.connectedSpace
    obtain ⟨e, U, hU, ⟨y, hy⟩, he, ho⟩ := hN.exists_homeomorph_contMDiffOn_preservesAt h
    obtain ⟨C, hC, hCc, hCU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hy)
    obtain ⟨Φ, hΦ, -⟩ := Manifold3.SmoothUniqueness.exists_diffeomorph_eqOn_homotopic e hCc
      fun z hz => (ho z (hCU hz)).isLocalDiffeomorphAt (BoundarylessManifold.isInteriorPoint' z)
        (Filter.eventually_of_mem (hU.mem_nhds (hCU hz)) fun w hw =>
          he.contMDiffAt (hU.mem_nhds hw))
    exact ⟨T, _, hlk, hg.comp_diffeomorph Φ fun z =>
      Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (by simp)
        isPreconnected_univ (fun x _ => Φ.isLocalDiffeomorph x) (mem_univ y)
        ((ho y hy).congr_of_eventuallyEq (Filter.eventually_of_mem hC fun w hw => (hΦ hw).symm))
        (mem_univ z)⟩
  · rintro ⟨T, g, hlk, hg⟩
    exact ⟨inferInstance, T, hlk,
      Kirby.Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery hg.isOrientedDehnSurgery⟩

/-- The manifold of a surgery presentation is the result of surgery on the link. -/
theorem isSurgery_surgeryPresentation (P : Export.SurgeryPresentation o) :
    Kirby.IsSurgery P.link M o :=
  isSurgery_iff_exists_isSurgeryAlong.2
    (P.exists_isSurgeryAlong.imp fun _ h => ⟨P.glue, h⟩)

/-- **Results of surgery and surgery presentations.**  An oriented 3-manifold is the result of
surgery on a framed link exactly when it has a surgery presentation with this link. -/
theorem isSurgery_iff_exists_surgeryPresentation :
    Kirby.IsSurgery L M o ↔ ∃ P : Export.SurgeryPresentation o,
      (⟨P.components, P.link⟩ : Σ k, Knot.IntFramedLink (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) = ⟨n, L⟩ := by
  constructor
  · intro h
    obtain ⟨T, g, hg⟩ := isSurgery_iff_exists_isSurgeryAlong.1 h
    exact ⟨⟨n, L, g, T, hg⟩, rfl⟩
  · rintro ⟨⟨k, K, g, hg⟩, h⟩
    cases h
    exact isSurgery_surgeryPresentation (o := o) ⟨k, K, g, hg⟩

end SharedLemmasB
