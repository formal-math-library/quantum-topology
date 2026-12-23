/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.NormalParam
import Canon.Lemmas.QuantumTrace.FaceTrace
import Canon.Lemmas.Skein.StateSum
import Canon.Lemmas.Skein.TriangleCut
import Canon.Lemmas.Skein.Wall.EndOrder

/-!
# Counting the cut points of a normal curve system on the sides of a face

A normal curve system of a triangulated surface is read in every face as a family of arcs of the
model triangle (`Skein.IsNormalParam`).  This file counts: the ends of the arcs of the face `f`
on the side `i` of the model triangle correspond, under the characteristic map of the face, to
the points of the curves on the edge of the surface on which that side lies.

## Main statements

* `Skein.IsNormalParam.image_ends`, `Skein.IsNormalParam.injOn_ends`: the characteristic map of
  the face `f` sends the ends of the arcs on the side `i` bijectively onto the points of the
  curves on the edge `lam.side f i`.
* `Skein.IsNormalParam.finite_inter_edgeSet`: the curves meet the edges in finitely many points.
* `Skein.IsNormalParam.stateSum_eq`: the state sum, on the side `i`, of the family of vertical
  arcs with all states `+` over the arcs of the face `f` is the number of points of the curves
  on the edge `lam.side f i`.
-/

open scoped Manifold ContDiff
open Set Surface

universe u v t

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F : Type v} {E : Type t} {lam : IdealTriangulation S F E}
  {χ : F → ModelTriangle.{u} → S} {n : ℕ} {γ : Fin n → ℝ → S} {m : F → ℕ}
  {α : ∀ f, Fin (m f) → ℝ → ModelTriangle.{u}}

namespace IsNormalParam

/-- A point of an arc of a face which lies on a side of the model triangle is an end of the
arc. -/
theorem exists_endParam_eq_of_mem_edgeSet (hN : IsNormalParam lam χ γ α) {f : F}
    {j : Fin (m f)} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {i : Fin 3}
    (hi : α f j t ∈ ModelTriangle.triangulation.{u}.edgeSet i) : ∃ b, endParam b = t := by
  have hb : α f j t ∈ (𝓡∂ 2).boundary ModelTriangle.{u} :=
    IdealTriangulation.edgeSet_subset_boundary (IdealTriangulation.isBoundaryEdge_unit _ i) hi
  rcases (hN.arc_mem_boundary_iff f j t ht).1 hb with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- The characteristic map of the face `f` sends the ends of the arcs of the face which lie on
the side `i` of the model triangle onto the points of the curves on the edge of the surface on
which the side `i` of the face lies. -/
theorem image_ends (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hN : IsNormalParam lam χ γ α) (f : F) (i : Fin 3) :
    (fun e : Fin (m f) × Bool => χ f (α f e.1 (endParam e.2))) ''
        {e | α f e.1 (endParam e.2) ∈ ModelTriangle.triangulation.{u}.edgeSet i} =
      (⋃ k, range (γ k)) ∩ lam.edgeSet (lam.side f i) := by
  have himg : χ f '' ModelTriangle.triangulation.{u}.edgeSet i = lam.edgeSet (lam.side f i) :=
    hχ.image_edgeSet f i
  ext p
  constructor
  · rintro ⟨e, he, rfl⟩
    have hmem : α f e.1 (endParam e.2) ∈ χ f ⁻¹' ⋃ k, range (γ k) := by
      rw [hN.preimage_eq f]
      exact mem_iUnion.2 ⟨e.1, mem_image_of_mem _ (endParam_mem_Icc e.2)⟩
    exact ⟨hmem, himg ▸ mem_image_of_mem _ he⟩
  · rintro ⟨hp, hpe⟩
    rw [← himg] at hpe
    obtain ⟨x, hx, rfl⟩ := hpe
    have hx' : x ∈ χ f ⁻¹' ⋃ k, range (γ k) := hp
    rw [hN.preimage_eq f] at hx'
    obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx'
    obtain ⟨b, rfl⟩ := hN.exists_endParam_eq_of_mem_edgeSet ht hx
    exact ⟨(j, b), hx, rfl⟩

/-- Different ends of the arcs of the face `f` on the side `i` of the model triangle give
different points of the surface. -/
theorem injOn_ends (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hN : IsNormalParam lam χ γ α) (f : F) (i : Fin 3) :
    InjOn (fun e : Fin (m f) × Bool => χ f (α f e.1 (endParam e.2)))
      {e | α f e.1 (endParam e.2) ∈ ModelTriangle.triangulation.{u}.edgeSet i} := by
  intro e he e' he' hee
  have h1 : α f e.1 (endParam e.2) = α f e'.1 (endParam e'.2) :=
    hχ.injOn_edgeSet f i he he' hee
  obtain ⟨h2, h3⟩ := hN.arc_eq_imp f e.1 e'.1 _ (endParam_mem_Icc e.2) _
    (endParam_mem_Icc e'.2) h1
  exact Prod.ext h2 (endParam_injective h3)

/-- **The cut points of a normal system are finitely many**: every point of the curves on an
edge is the image of an end of an arc of a face. -/
theorem finite_inter_edgeSet (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hN : IsNormalParam lam χ γ α) : ((⋃ i, range (γ i)) ∩ ⋃ e, lam.edgeSet e).Finite := by
  have : Finite F := lam.finite_faces
  refine (finite_range fun q : (f : F) × (Fin (m f) × Bool) =>
    χ q.1 (α q.1 q.2.1 (endParam q.2.2))).subset ?_
  rintro p ⟨hp, hpe⟩
  obtain ⟨e, he⟩ := mem_iUnion.1 hpe
  obtain ⟨f, i, rfl⟩ := lam.side_surjective e
  have hmem : p ∈ (⋃ k, range (γ k)) ∩ lam.edgeSet (lam.side f i) := ⟨hp, he⟩
  rw [← hN.image_ends hχ f i] at hmem
  obtain ⟨q, -, rfl⟩ := hmem
  exact ⟨⟨f, q⟩, rfl⟩

/-- **The state sums of the pieces of a normal system.**  The state sum, on the side `i` of the
model triangle, of the family of vertical arcs with all states `+` over the arcs of the face `f`
is the number of points of the curves on the edge of the surface on which the side `i` of the
face lies. -/
theorem stateSum_eq (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hN : IsNormalParam lam χ γ α) (f : F)
    {T : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}} {η : Fin (m f) → ℝ → ℝ} {r : ℝ}
    (hT : IsPlusArcFamily T (α f) η r) (i : Fin 3) :
    T.stateSum (ModelTriangle.triangulation.{u}.edgeSet i) =
      (((⋃ i, range (γ i)) ∩ lam.edgeSet (lam.side f i)).ncard : ℤ) := by
  classical
  have : T2Space ModelTriangle.{u} := ModelTriangle.triangulation.{u}.t2Space
  obtain ⟨-, -, -, -, -, hpar, rfl⟩ := hT
  have hA : {e : Fin (m f) × Bool |
      α f e.1 (endParam e.2) ∈ ModelTriangle.triangulation.{u}.edgeSet i} =
      ↑(Finset.univ.filter fun e : Fin (m f) × Bool =>
        α f e.1 (endParam e.2) ∈ ModelTriangle.triangulation.{u}.edgeSet i) := by
    ext e
    simp
  rw [StatedTangle.stateSum_eq _ hpar (σ := fun _ _ => 1) rfl, ← hN.image_ends hχ f i,
    (hN.injOn_ends hχ f i).ncard_image, hA, ncard_coe_finset, Finset.card_filter]
  unfold paramStateSum
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [verticalBand]

end IsNormalParam

end Skein
