/-
Good levels of a gluing meet essentially.
-/
import Canon.Lemmas.Links5.Proofs.LevelGraph.Graphs
import Canon.Lemmas.Links5.Proofs.LevelGraph.Inessential
import Canon.Lemmas.Links5.Proofs.LevelGraph.Innermost
import Canon.Lemmas.Links5.Proofs.LevelGraph.Symm

/-!
# Good levels meet essentially

Two transverse sphere levels, one in each manifold of a gluing, have no trivial arcs exactly when
their meridional surfaces meet essentially.

## Main results

* `Links5.LevelGraph.meetEssentially`: the meridional surfaces of good levels meet essentially.
* `Links5.LevelGraph.exists_goodLevels`: levels whose meridional surfaces meet essentially are
  good.

This file contains auxiliary lemmas only.
-/

open Set Topology Metric Function
open Canon (coreCircle)
open Canon.SpherePair (Gluing SphereLevel)
open Published5 (MeridionalSurface)
open Published5.MeridionalSurface (component MeetEssentially)
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

noncomputable section

namespace Links5.LevelGraph

variable {X : Type*} [TopologicalSpace X]

/-- A disc that a set cuts off is cut off by every larger set. -/
theorem IsCutOff.mono {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {f : Circle × ℂ → M} {L : SphereLevel f} {A B : Set M}
    {D : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (h : IsCutOff L A D) (hAB : A ⊆ B) :
    IsCutOff L B D :=
  ⟨h.continuousOn, h.injOn, h.mem_tube_iff, fun w hw hw' => hAB (h.upper w hw hw')⟩

/-- The open arc that cuts off a disc lies in the exterior. -/
theorem IsCutOff.exists_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {f : Circle × ℂ → M} {L : SphereLevel f}
    {e : X → M} {P : MeridionalSurface (halfTube f) X} (hP : IsPunctured e L P) {A : Set M}
    {D : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hD : IsCutOff L A D) {w : ℂ}
    (hw : ‖w‖ = 1) (hw' : 0 < w.im) : ∃ x, e x = L.collar (D w, 0) := by
  refine hP.range_eq.superset fun h => ?_
  obtain ⟨z, v, hv, h⟩ := mem_openTube_halfTube.1 h
  exact hw'.not_ge ((hD.mem_tube_iff w (mem_closedBall_zero_iff.2 hw.le)).1
    ⟨(z, v), ⟨mem_univ _, mem_closedBall_zero_iff.2 hv.le⟩, h⟩).2

/-- The component of the intersection does not depend on the order of the surfaces. -/
theorem component_comm {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {ν : Circle × ℂ → M}
    {ν' : Circle × ℂ → M'} (P : MeridionalSurface ν X) (Q : MeridionalSurface ν' X) (x : X) :
    component P Q x = component Q P x := by
  rw [component, component, inter_comm]

variable {S : Gluing} {e : X → S.source.carrier} {P : MeridionalSurface (halfTube S.tube) X}
  {Q : MeridionalSurface (halfTube S.dualTube) X}

/-- The punctured exterior has no points of the knot. -/
theorem IsPunctured.notMem_coreCircle {L : SphereLevel S.tube} (hP : IsPunctured e L P) (x : X) :
    e x ∉ coreCircle S.tube := fun h =>
  hP.range_eq.subset (mem_range_self x) (coreCircle_subset h)

/-- **The meridional surfaces of good levels meet essentially.** -/
theorem meetEssentially (L : S.GoodLevels) (hP : IsPunctured e L.level P)
    (hQ : IsPunctured (fun x => S.map (e x)) L.dualLevel Q) : MeetEssentially P Q where
  isTransverse := isTransverse S L.level L.dualLevel L.transverse hP hQ
  essential x hx := by
    obtain ⟨D⟩ := L.nonempty_drawing
    have h := winding D hP hQ
    obtain ⟨d, rfl⟩ := (h.range_endpoint (Int.natAbs_neg S.framing)).symm.subset hx
    have hd : h.endpoint d = arc D d P 0 := (arc_zero D d hP).symm
    rw [hd, component_eq D d hP hQ]
    have harc := fun t ht => arc_mem_boundary_iff D d hP (t := t) ht
    constructor
    · intro hin
      obtain ⟨E, hE⟩ := exists_isCutOff S.tube_isOpenEmbedding hP
        (continuous_arc D d P).continuousOn (injOn_arc D d hP)
        (fun t ht => arc_mem_surface D d hP ht) harc hin
      refine not_isCutOff L E (hE.mono ?_)
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨hP.notMem_coreCircle _, (hQ.mem_surface_iff _).1 (arc_mem_surface' D d hP hQ ht)⟩
    · intro hin
      obtain ⟨E, hE⟩ := exists_isCutOff S.dualTube_isOpenEmbedding hQ
        (continuous_arc D d P).continuousOn (injOn_arc D d hP)
        (fun t ht => arc_mem_surface' D d hP hQ ht) harc hin
      refine not_isCutOff (symm L) E (hE.mono ?_)
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have hc := hP.notMem_coreCircle (arc D d P t)
      refine ⟨S.image_map.subset ⟨_, hc, rfl⟩, ?_⟩
      show L.level.side (S.invMap (S.map (e (arc D d P t)))) = 0
      rw [S.invMap_map hc]
      exact (hP.mem_surface_iff _).1 (arc_mem_surface D d hP ht)

section Converse

variable {L : SphereLevel S.tube} {L' : SphereLevel S.dualTube} (hP : IsPunctured e L P)
  (hQ : IsPunctured (fun x => S.map (e x)) L' Q) (hPQ : MeetEssentially P Q)

include hP hQ hPQ

/-- If the meridional surfaces meet essentially, then no arc cuts off a disc from the first
sphere. -/
theorem not_isCutOff_of_meetEssentially (D) :
    ¬ IsCutOff L ((coreCircle S.tube)ᶜ ∩ {x | L'.side (S.map x) = 0}) D := fun hD => by
  have hcut : IsCutOff L (e '' Q.surface) D := by
    refine ⟨hD.continuousOn, hD.injOn, hD.mem_tube_iff, fun w hw hw' => ?_⟩
    obtain ⟨x, hx⟩ := hD.exists_eq hP hw hw'
    exact ⟨x, (hQ.mem_surface_iff x).2 (hx ▸ (hD.upper w hw hw').2), hx⟩
  obtain ⟨x, hx, hin⟩ := exists_isInessential S.tube_isOpenEmbedding hP hPQ.isTransverse hcut
  exact (hPQ.essential x hx).1 hin

/-- If the meridional surfaces meet essentially, then no arc cuts off a disc from the second
sphere. -/
theorem not_isCutOff_of_meetEssentially' (D) :
    ¬ IsCutOff L' (S.map '' ((coreCircle S.tube)ᶜ ∩ {x | L.side x = 0})) D := fun hD => by
  have hcut : IsCutOff L' ((fun x => S.map (e x)) '' P.surface) D := by
    refine ⟨hD.continuousOn, hD.injOn, hD.mem_tube_iff, fun w hw hw' => ?_⟩
    obtain ⟨y, ⟨hc, h0⟩, hy⟩ := hD.upper w hw hw'
    obtain ⟨x, hx⟩ := hD.exists_eq hQ hw hw'
    refine ⟨x, (hP.mem_surface_iff x).2 ?_, hx⟩
    rwa [S.injOn_map (hP.notMem_coreCircle x) hc (hx.trans hy.symm)]
  obtain ⟨x, hx, hin⟩ := exists_isInessential S.dualTube_isOpenEmbedding hQ hPQ.isTransverse.symm
    hcut
  rw [component_comm] at hin
  exact (hPQ.essential x ⟨hx.1.symm, hx.2⟩).2 hin

/-- **Transverse levels whose meridional surfaces meet essentially are good.** -/
theorem exists_goodLevels
    (h : ∀ x ∉ coreCircle S.tube, L.side x = 0 → L'.side (S.map x) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (L.side y, L'.side (S.map y))) x)) :
    ∃ G : S.GoodLevels, G.level = L ∧ G.dualLevel = L' :=
  ⟨⟨L, L', h,
    fun D hD => not_isCutOff_of_meetEssentially hP hQ hPQ D
      ⟨hD.continuousOn, hD.injOn, hD.mem_tube_iff, hD.upper⟩,
    fun D hD => not_isCutOff_of_meetEssentially' hP hQ hPQ D
      ⟨hD.continuousOn, hD.injOn, hD.mem_tube_iff, hD.upper⟩⟩, rfl, rfl⟩

end Converse

end Links5.LevelGraph

end
