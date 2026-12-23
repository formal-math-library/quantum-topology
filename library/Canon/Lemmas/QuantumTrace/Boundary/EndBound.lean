/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Boundary.Degree
import Canon.Lemmas.Skein.Closure.PlusNormalCount

/-!
# The ends of the plus normal tangles of an expansion

Let the class of a stated tangle `T` of a triangulated surface be a linear combination of
classes of plus normal stated tangles of pairwise different types.  The leading terms of the
plus normal tangles in the triangular decomposition of the stated skein algebra
(`Skein.IsTriangularDecomposition.tot_le_of_apply_eq_sum_mk`) bound their numbers of points on
the sides of the faces by those of a position of `T` transverse to the inner edges.  On a
boundary edge these numbers are the numbers of the ends, which do not change under isotopy:
every plus normal tangle of the combination has at most as many ends as `T` on every boundary
edge.

## Main statements

* `Skein.IsTriangularDecomposition.tot_le_endCount_of_sum_eq_mk`: the bound of the numbers of
  the ends on the boundary edges.
-/

open scoped Manifold ContDiff TensorProduct
open Set Surface

universe u v t

namespace Skein

variable {R : Type*} [CommRing R] {S : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {F : Type v} {E : Type t} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : IdealTriangulation S F E}

/-- **The ends of the plus normal tangles of an expansion.**  Let `ρ` be the triangular
decomposition of the stated skein algebra of a triangulated surface, with the faces read on the
model triangle, and `x i` plus normal stated tangles of pairwise different types `ν i`.  If a
linear combination of the classes of the `x i` is the class of a stated tangle `T`, then every
`x i` with a nonzero coefficient has at most as many ends as `T` on every boundary edge `e`:
the sum of the two components of `ν i` at `e` is at most the number of the ends of `T`
on `e`. -/
theorem IsTriangularDecomposition.tot_le_endCount_of_sum_eq_mk [Fintype F] {w : Rˣ}
    {ρ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hρ : IsTriangularDecomposition lam ModelTriangle.triangulation.{u} ρ)
    {χ : F → ModelTriangle.{u} → S}
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    {ι : Type*} (x : ι → StatedSurfaceTangle (𝓡∂ 2) S) (ν : ι → E → ℕ × ℕ)
    (hν : Function.Injective ν) (hx : ∀ i, IsPlusNormal lam χ (x i) (ν i))
    (a : ι →₀ R) (T : StatedSurfaceTangle (𝓡∂ 2) S)
    (hsum : (a.sum fun i r => r • StatedSkein.mk o R w⁻¹ (x i)) = StatedSkein.mk o R w⁻¹ T)
    {i : ι} (hi : a i ≠ 0) {e : E} (he : lam.IsBoundaryEdge e) :
    (ν i e).1 + (ν i e).2 ≤ T.endCount (lam.edgeSet e) := by
  classical
  have := lam.t2Space
  -- a position of the tangle transverse to the inner edges, and a lift of it to the faces
  obtain ⟨T', hiso, htr⟩ :=
    StatedTangle.exists_isotopicB_isJointlyVerticallyTransverse_interiorEdges hρ.1 T
  obtain ⟨-, ⟨L, hL⟩, hj⟩ := hρ.tot_le_of_apply_eq_sum_mk hχ hρ hχ LinearMap.id (fun _ => rfl)
    x ν hν hx a (fun _ : Unit => T') (fun _ => htr)
    (by
      rw [LinearMap.id_apply, hsum, Fintype.sum_unique]
      exact StatedSkein.mk_eq_of_isotopic hiso) hi
  obtain ⟨f, k, rfl⟩ := lam.side_surjective e
  -- the piece in the face and the tangle, with all states `+`
  obtain ⟨Q, hQ, hplus⟩ := (L f).exists_eq_fst_and_snd_eq_empty
  obtain ⟨X, hX, hXplus⟩ := T'.exists_eq_fst_and_snd_eq_empty
  have h1 := hj f Q (hQ.trans (hL.1 f)) hplus k
  have h2 : Q.stateSum (ModelTriangle.triangulation.{u}.edgeSet k) =
      X.stateSum (lam.edgeSet (lam.side f k)) := by
    refine StatedTangle.stateSum_edgeSet_eq_of_eq_preimage hχ he
      (by rw [hQ, hL.1 f, hX]) fun l p hpi hp => ?_
    have hpb : χ f p.1 ∈ (𝓡∂ 2).boundary S := IdealTriangulation.edgeSet_subset_boundary he
      (hχ.image_edgeSet f k ▸ mem_image_of_mem _ hpi)
    have hp1 : (χ f p.1, p.2) ∈ X.1.1 := by
      have := (Q.ends_subset_inter_boundary l hp).1
      rw [hQ, hL.1 f, ← hX] at this
      exact this
    obtain ⟨l', hl'⟩ := X.exists_mem_ends hp1 hpb
    have hl1 : l = 1 := by
      rcases Int.units_eq_one_or l with h | h
      · exact h
      · rw [h, hplus] at hp
        exact absurd hp (notMem_empty _)
    rcases Int.units_eq_one_or l' with h | h
    · rw [hl1, ← h]
      exact hl'
    · rw [h, hXplus] at hl'
      exact absurd hl' (notMem_empty _)
  rw [h2, X.stateSum_eq_endCount hXplus, StatedTangle.endCount_congr hX,
    ← hiso.endCount_eq fun z hz hze =>
      lam.connectedComponentIn_boundary_subset_edgeSet _ hz hze] at h1
  exact_mod_cast h1

end Skein
