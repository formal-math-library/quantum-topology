/-
Boundary patterns on the sphere.
-/
import Canon.Lemmas.Surface.CurveFlat
import Canon.Lemmas.Surface.SphereSchoenflies
import Canon.Models.Published5.PatternImage
import Canon.Models.Published5.TrivialSide

/-!
# Boundary patterns on the sphere

A simple closed curve on a sphere is a useful boundary pattern for every 3-manifold that the sphere
bounds, and so is a graph with two vertices all of whose closed curves run through one of them.  A
pattern of two closed curves on different sides of a disc is not useful.

## Main results

* `Published5.isUseful_of_isSimpleClosedCurve`
* `Published5.isUseful_of_forall_mem`
* `Published5.not_isUseful_of_separated`
-/

open Metric Set Topology MarkedSurface

namespace Published5

variable {S : Type*} [TopologicalSpace S] [T2Space S] {P B C T : Set S}

/-- A simple closed curve on a surface is a boundary pattern. -/
theorem isBoundaryPattern_of_isSimpleClosedCurve
    (hS : ∀ x : S, ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source)
    (hP : Surface.IsSimpleClosedCurve P) : IsBoundaryPattern P :=
  ⟨hP.isCompact, fun _ hx => Or.inl (hP.planarAt hS hx)⟩

/-- On the sphere every simple closed curve that crosses a given one at most three times has a
trivial side. -/
theorem exists_isTrivialSide_sphere {P C : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hP : Surface.IsSimpleClosedCurve P) (hC : Surface.IsSimpleClosedCurve C)
    (hPC : Transverse ∅ P C) (hcard : (P ∩ C).encard ≤ 3) : ∃ E, IsTrivialSide P C E := by
  have hPJ : Jordan.IsJordanCurve P := hP.imp fun γ h => ⟨h.1.continuous, h.1.injective, h.2⟩
  have hCJ : Jordan.IsJordanCurve C := hC.imp fun γ h => ⟨h.1.continuous, h.1.injective, h.2⟩
  rcases (P ∩ C).eq_empty_or_nonempty with h0 | hne
  · -- the side of `C` off `P`
    obtain ⟨p, hp⟩ := hP.isConnected.nonempty
    have hd : Disjoint P C := disjoint_iff_inter_eq_empty.2 h0
    obtain ⟨B, hB, hpB⟩ := exists_isDisk_sphere hCJ (disjoint_left.1 hd hp)
    have hPB : ∀ x ∈ B, x ∉ P := fun x hxB hxP => hpB (subset_disk_of_isPreconnected hB
      (isOpen_diff_of_isDisk exists_chart_sphere hB) hP.isConnected.isPreconnected hd
      ⟨x, hxP, hxB⟩ hp)
    obtain ⟨f, hf, rfl, hfC⟩ := hB
    refine ⟨range f, f, ∅, hf, rfl, hfC, by simp, Set.ext fun z => ?_⟩
    exact iff_of_false (hPB _ (mem_range_self z)) (by simp [MarkedSurface.star])
  · obtain ⟨f, hf, hfC⟩ := hC.boundsDisk_sphere
    have hB : IsDisk (range f) C := ⟨f, hf, rfl, hfC⟩
    have hBo := isOpen_diff_of_isDisk exists_chart_sphere hB
    refine ⟨range f, isTrivialSide_of_subsingleton_vertices
      (isBoundaryPattern_of_isSimpleClosedCurve exists_chart_sphere hP) hB hBo hPC hcard
      (fun J hJ hJ' => ?_) fun x hx => absurd (hP.planarAt exists_chart_sphere hx.1.1) hx.1.2⟩
    have := eq_of_isJordanCurve_subset hPJ hJ' fun x hx => (hJ hx).1
    exact not_subset_of_transverse hB hBo hPC hne fun x hx => (hJ (this ▸ hx)).2

/-- **One circle on a sphere.**  A simple closed curve on a sphere is a useful boundary pattern for
every 3-manifold that the sphere bounds. -/
theorem isUseful_of_isSimpleClosedCurve {X : Type*} [TopologicalSpace X]
    (h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ TopManifold.boundary 3 X)
    {P : Set (TopManifold.boundary 3 X)} (hP : Surface.IsSimpleClosedCurve P) : IsUseful P := by
  obtain ⟨P, rfl⟩ := h.surjective.image_surjective P
  rw [Surface.isSimpleClosedCurve_image_homeomorph] at hP
  refine (isUseful_image_iff h).2 ⟨isBoundaryPattern_of_isSimpleClosedCurve exists_chart_sphere hP,
    fun D hD hPC hcard => exists_isTrivialSide_sphere hP ?_ hPC hcard⟩
  rw [← Surface.isSimpleClosedCurve_image_homeomorph h]
  exact (h.image_preimage (Subtype.val ⁻¹' D)).symm ▸
    Manifold3.IsProperDiscRel.isSimpleClosedCurve_preimage hD

/-- **Two vertices on a sphere.**  On a sphere, let all closed curves in a boundary pattern run
through a vertex `v`, and let the pattern have at most one other vertex.  Then it is useful for
every 3-manifold that the sphere bounds. -/
theorem isUseful_of_forall_mem {X : Type*} [TopologicalSpace X]
    (h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ TopManifold.boundary 3 X)
    {P : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hP : IsBoundaryPattern P) (hv : v ∈ vertices P)
    (hv' : (vertices P \ {v}).Subsingleton) (hJ : ∀ J ⊆ P, Jordan.IsJordanCurve J → v ∈ J) :
    IsUseful (h '' P) := by
  refine (isUseful_image_iff h).2 ⟨hP, fun D hD hPC hcard => ?_⟩
  have hC : Surface.IsSimpleClosedCurve {x | (h x : X) ∈ D} := by
    rw [← Surface.isSimpleClosedCurve_image_homeomorph h]
    exact (h.image_preimage (Subtype.val ⁻¹' D)).symm ▸
      Manifold3.IsProperDiscRel.isSimpleClosedCurve_preimage hD
  -- the side of the disc without the vertex
  obtain ⟨B, hB, hvB⟩ := exists_isDisk_sphere
    (hC.imp fun γ h => ⟨h.1.continuous, h.1.injective, h.2⟩)
    fun hvC => notMem_vertices_of_transverse hPC hvC hv
  refine ⟨B, isTrivialSide_of_subsingleton_vertices hP hB
    (isOpen_diff_of_isDisk exists_chart_sphere hB) hPC hcard (fun J hJB hJ' => hvB ?_)
    (hv'.anti fun x hx => ⟨hx.1, fun hxv => hvB (hxv ▸ hx.2)⟩)⟩
  exact (hJB (hJ J (fun x hx => (hJB hx).1) hJ')).2

/-- A pattern on the boundary of the ball is not useful if it misses the equator and has parts on
both sides of it. -/
theorem not_isUseful_of_separated
    {P : Set (TopManifold.boundary 3 (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))}
    (h0 : ∀ x ∈ P, (x.1 : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0)
    (hu : ∃ x ∈ P, 0 < (x.1 : EuclideanSpace ℝ (Fin 3)) 2)
    (hl : ∃ x ∈ P, (x.1 : EuclideanSpace ℝ (Fin 3)) 2 < 0) : ¬ IsUseful P := by
  obtain ⟨P, rfl⟩ := ballBoundary.surjective.image_surjective P
  simp only [forall_mem_image, exists_mem_image] at h0 hu hl
  intro h
  let C : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := {x | x.1 2 = 0}
  have hd : P ∩ C = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => h0 hx.1 hx.2
  obtain ⟨E, hE⟩ : ∃ E, IsTrivialSide P C E := ((isUseful_image_iff ballBoundary).1 h).2 _
    isProperDisc_equator ⟨fun x hx => absurd hx (hd ▸ notMem_empty x), fun _ _ hx => hx.elim⟩
    (le_of_eq_of_le (congrArg encard hd) (by simp))
  have hPE := hE.disjoint (disjoint_iff_inter_eq_empty.2 hd)
  obtain ⟨e, -, he, hE', hC, -⟩ := hE
  have hB : IsDisk E C := ⟨e, he, hE', hC⟩
  -- the hemisphere of the centre of the disc lies in the disc
  let x := e ⟨0, mem_closedBall_self zero_le_one⟩
  have hx0 : (x : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := fun hx => by
    obtain ⟨z, hz, hzx⟩ := hC.ge (show x ∈ C from hx)
    have : ‖(z : ℂ)‖ = 1 := hz
    rw [he.injective hzx, norm_zero] at this
    exact zero_ne_one this
  have hsub := subset_disk_of_isPreconnected hB (isOpen_diff_of_isDisk exists_chart_sphere hB)
    (isPreconnected_hemisphere ((x : EuclideanSpace ℝ (Fin 3)) 2))
    (disjoint_left.2 fun y hy hyC => by
      have hy' : 0 < (x : EuclideanSpace ℝ (Fin 3)) 2 * (y : EuclideanSpace ℝ (Fin 3)) 2 := hy
      rw [show (y : EuclideanSpace ℝ (Fin 3)) 2 = 0 from hyC, mul_zero] at hy'
      exact hy'.false)
    ⟨x, mul_self_pos.2 hx0, hE' ▸ mem_range_self _⟩
  rcases hx0.lt_or_gt with hx | hx
  · obtain ⟨y, hy, hy'⟩ := hl
    exact disjoint_left.1 hPE hy (hsub (mul_pos_of_neg_of_neg hx hy'))
  · obtain ⟨y, hy, hy'⟩ := hu
    exact disjoint_left.1 hPE hy (hsub (mul_pos hx hy'))

end Published5
