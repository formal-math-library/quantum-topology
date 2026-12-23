/-
A one-tetrahedron gluing that is no 3-sphere and has only links as normal spheres.
-/
import Canon.Lemmas.NormalSurface.Gluing.LinkCoordinates
import Canon.Lemmas.NormalSurface.Gluing.Parts
import Canon.Lemmas.NormalSurfaces.Cocycle.Exact
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSphere
import Canon.Lemmas.Topology.TetrahedralGluing.EndPair
import Canon.Lemmas.Topology.TetrahedralGluing.OffRoots
import Mathlib.Data.ZMod.Basic

/-!
# The fallback gluing

One tetrahedron, its face 0 glued to the face 1 by the cycle `0 → 1 → 2 → 3` and its face 2 to
the face 3 by the cycle `0 → 2 → 3 → 1`, is a triangulation of a lens space with fundamental group
of order five.  It has one vertex and two edges, the matching equations allow only multiples of
the vertex link, and a cocycle of order five on its edges is not exact.

## Main results

* `NormalSurfaces.fallbackGluing`, `forall_normalSphere_fallbackGluing`,
  `isEmpty_fallbackGluing_homeomorph_sphere`.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv Metric TetrahedralGluing NormalSurface

namespace NormalSurfaces

/-- The partner of each face of the fallback gluing. -/
def fallbackFace : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- The relabelling at each face of the fallback gluing. -/
def fallbackMap (a : Fin 4) : Perm (Fin 4) where
  toFun := ![![1, 2, 3, 0], ![3, 0, 1, 2], ![2, 0, 3, 1], ![1, 3, 0, 2]] a
  invFun := ![![3, 0, 1, 2], ![1, 2, 3, 0], ![1, 3, 0, 2], ![2, 0, 3, 1]] a
  left_inv := by revert a; decide
  right_inv := by revert a; decide

/-- A gluing of one tetrahedron whose space is a lens space. -/
def fallbackGluing : TetrahedralGluing (Fin 1) where
  partner f := (0, fallbackFace f.2)
  vertexMap f := fallbackMap f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by
    rintro ⟨t, a⟩
    revert t a
    decide

/-- The glued space is connected. -/
theorem connectedSpace_fallbackGluing : ConnectedSpace fallbackGluing.space := by
  have : PathConnectedSpace (stdSimplex ℝ (Fin 4)) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_stdSimplex ℝ (Fin 4)).isPathConnected ⟨_, single_mem_stdSimplex ℝ 0⟩)
  refine (Function.Surjective.connectedSpace (f := fun x => Quot.mk fallbackGluing.Glued ⟨0, x⟩)
    (fun z => ?_) (continuous_quot_mk.comp continuous_sigmaMk))
  obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep z
  obtain rfl : t = 0 := Subsingleton.elim t 0
  exact ⟨x, rfl⟩

/-- The five classes of end pairs, by a representative. -/
def fallbackRep (i j : Fin 4) : Fin 4 × Fin 4 :=
  ![![(0, 0), (0, 1), (0, 2), (0, 3)], ![(0, 2), (0, 0), (1, 2), (0, 1)],
    ![(0, 1), (0, 3), (0, 0), (1, 2)], ![(1, 2), (0, 2), (0, 3), (0, 0)]] i j

/-- Glued end pairs have one representative. -/
theorem fallbackRep_glued : ∀ a i j : Fin 4, a ≠ i → a ≠ j →
    fallbackRep (fallbackMap a i) (fallbackMap a j) = fallbackRep i j := by
  decide

/-- Classes are told apart by the representatives. -/
theorem fallbackRep_eq_of_endPair_eq {s t : Fin 1} {i j k l : Fin 4}
    (h : fallbackGluing.endPair (s, i, j) = fallbackGluing.endPair (t, k, l)) :
    fallbackRep i j = fallbackRep k l :=
  congrArg (Quot.lift (fun x : Fin 1 × Fin 4 × Fin 4 => fallbackRep x.2.1 x.2.2) fun x y hxy => by
    obtain ⟨a, hi, hj, rfl⟩ := hxy
    exact (fallbackRep_glued a _ _ hi hj).symm) h

/-- An end pair is in the class of its representative. -/
theorem endPair_fallbackRep (i j : Fin 4) :
    fallbackGluing.endPair (0, i, j) =
      fallbackGluing.endPair (0, (fallbackRep i j).1, (fallbackRep i j).2) := by
  have step : ∀ a i j : Fin 4, a ≠ i → a ≠ j →
      fallbackGluing.endPair (0, fallbackMap a i, fallbackMap a j) =
        fallbackGluing.endPair (0, i, j) := fun a i j hi hj =>
    fallbackGluing.endPair_map (t := 0) hi hj
  have v3 := step 1 0 0 (by decide) (by decide)
  have v2 := step 2 0 0 (by decide) (by decide)
  have v1 := step 0 1 1 (by decide) (by decide)
  have a1 := step 2 0 1 (by decide) (by decide)
  have a2 := step 3 0 1 (by decide) (by decide)
  have c1 := step 3 0 2 (by decide) (by decide)
  have c2 := step 1 0 2 (by decide) (by decide)
  have b1 := step 1 0 3 (by decide) (by decide)
  have b2 := step 2 0 3 (by decide) (by decide)
  have d1 := step 0 1 2 (by decide) (by decide)
  have d2 := step 3 1 2 (by decide) (by decide)
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | exact v3 | exact v2 | exact v1.symm.trans v2
      | exact a1 | exact a2 | exact c1 | exact c2 | exact b1 | exact b2 | exact d1 | exact d2

/-- There is no reversed edge. -/
theorem hasNoReversedEdge_fallbackGluing : fallbackGluing.HasNoReversedEdge := fun _ i j hij h =>
  (by decide : ∀ i j : Fin 4, i ≠ j → fallbackRep i j ≠ fallbackRep j i) i j hij
    (fallbackRep_eq_of_endPair_eq h)

/-- The one vertex is spherical: four corners and four edge ends. -/
theorem isSphericalVertex_fallbackGluing {v : fallbackGluing.EndPair}
    (hv : fallbackGluing.tail v = v) : fallbackGluing.IsSphericalVertex v := by
  obtain ⟨⟨t, i, j⟩, rfl⟩ := fallbackGluing.exists_endPair v
  obtain rfl : t = 0 := Subsingleton.elim t 0
  have h0 : ∀ k, fallbackGluing.endPair (0, k, k) = fallbackGluing.endPair (0, 0, 0) := fun k => by
    rw [endPair_fallbackRep, show fallbackRep k k = (0, 0) by revert k; decide]
  have hv0 : fallbackGluing.endPair (0, i, j) = fallbackGluing.endPair (0, 0, 0) := by
    rw [← hv]
    exact h0 i
  rw [hv0]
  let reps : Fin 4 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2)]
  have hC : Nat.card (fallbackGluing.CornerAt (fallbackGluing.endPair (0, 0, 0))) = 4 := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun c => by
      rw [Subsingleton.elim c.1 0]
      exact h0 c.2)]
    simp
  have hE : Nat.card (fallbackGluing.EdgeFrom (fallbackGluing.endPair (0, 0, 0))) = 4 := by
    refine (Nat.card_congr (Equiv.ofBijective
      (fun k => (⟨fallbackGluing.endPair (0, (reps k).1, (reps k).2), h0 _, fun h => ?_⟩ :
        fallbackGluing.EdgeFrom (fallbackGluing.endPair (0, 0, 0))))
            ⟨fun k l h => ?_, ?_⟩)).symm.trans
      (Nat.card_fin 4)
    · exact (by decide : ∀ k, fallbackRep (reps k).1 (reps k).2 ≠ fallbackRep 0 0) k
        (fallbackRep_eq_of_endPair_eq h)
    · exact (by decide : ∀ k l, fallbackRep (reps k).1 (reps k).2 =
          fallbackRep (reps l).1 (reps l).2 → k = l) k l
        (fallbackRep_eq_of_endPair_eq (congrArg Subtype.val h))
    · rintro ⟨e, -, hne⟩
      obtain ⟨⟨t, k, l⟩, rfl⟩ := fallbackGluing.exists_endPair e
      obtain rfl : t = 0 := Subsingleton.elim t 0
      obtain ⟨m, hm⟩ : ∃ m, reps m = fallbackRep k l := by
        have hkl : fallbackRep k l ≠ (0, 0) := fun he => hne (by rw [endPair_fallbackRep, he])
        exact (by decide : ∀ k l, fallbackRep k l ≠ (0, 0) → ∃ m, reps m = fallbackRep k l) k l hkl
      exact ⟨m, Subtype.ext (by simp only [hm]; exact (endPair_fallbackRep k l).symm)⟩
  rw [IsSphericalVertex, hE, hC]

/-- The tetrahedron has a sign. -/
theorem hasSigns_fallbackGluing : HasSigns fallbackGluing :=
  ⟨fun _ => 0, by unfold IsSigning; decide⟩

/-- All corners are at one vertex. -/
theorem vertex_fallbackGluing (i : Fin 4) :
    fallbackGluing.vertex 0 i = fallbackGluing.vertex 0 0 := by
  have step : ∀ a i : Fin 4, a ≠ i →
      fallbackGluing.vertex 0 i = fallbackGluing.vertex 0 (fallbackMap a i) := fun a i hai =>
    Quot.sound ⟨a, by simp [hai], rfl, fun c => by simp [fallbackGluing, Pi.single_apply]⟩
  fin_cases i
  · rfl
  · exact (step 0 1 (by decide)).trans (step 2 0 (by decide)).symm
  · exact (step 2 0 (by decide)).symm
  · exact (step 1 0 (by decide)).symm

/-- Every normal 2-sphere is a vertex link. -/
theorem forall_normalSphere_fallbackGluing :
    ∀ S : Set fallbackGluing.space, fallbackGluing.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        ∃ v, fallbackGluing.IsVertexLink v S := by
  refine (forall_normalSphere_isVertexLink_iff_coordinates hasNoReversedEdge_fallbackGluing).2
    fun x hx hc ho hcon _ => ⟨fallbackGluing.vertex 0 0, ?_⟩
  have h := (fallbackGluing.solvesAll_matchingEquations_iff x).1 hx
  have h7 : ∀ k : Fin 10, 7 ≤ k.val → x (0, k) = 0 := apply_eq_zero_of_octagonCount ho 0
  have e := fun a b => h (0, a) b
  have e01 := e 0 1
  have e02 := e 0 2
  have e03 := e 0 3
  have e20 := e 2 0
  have e21 := e 2 1
  have o7 := h7 7 (by decide)
  have o8 := h7 8 (by decide)
  have o9 := h7 9 (by decide)
  simp [arcSum, Fin.sum_univ_succ, arcNumber, fallbackGluing, fallbackFace, fallbackMap]
    at e01 e02 e03 e20 e21
  have c45 := hc 0 4 5 (by simp [IsMiddleType]) (by simp [IsMiddleType]) (by decide)
  have c46 := hc 0 4 6 (by simp [IsMiddleType]) (by simp [IsMiddleType]) (by decide)
  have c56 := hc 0 5 6 (by simp [IsMiddleType]) (by simp [IsMiddleType]) (by decide)
  refine eq_linkCoordinates_of_connected _ ⟨0, 0, rfl⟩ hcon ?_
  obtain ⟨⟨⟨t, k⟩, hp⟩, -⟩ := hcon
  rintro ⟨s, l⟩
  obtain rfl : t = 0 := Subsingleton.elim t 0
  obtain rfl : s = 0 := Subsingleton.elim s 0
  by_cases hl : l.val < 4
  · simp only [linkCoordinates, dif_pos hl, vertex_fallbackGluing, if_true]
    fin_cases k <;> fin_cases l <;> simp at hp hl ⊢ <;> omega
  · simp [linkCoordinates, dif_neg hl]

/-- A cocycle of order five on the edges. -/
def fallbackCocycle (_ : Fin 1) (i j : Fin 4) : ZMod 5 :=
  (![0, 1, 4, 2] : Fin 4 → ZMod 5) j - (![0, 1, 4, 2] : Fin 4 → ZMod 5) i

/-- The fallback gluing is no 3-sphere. -/
theorem isEmpty_fallbackGluing_homeomorph_sphere :
    IsEmpty (fallbackGluing.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  refine ⟨fun e => ?_⟩
  have hc : IsEdgeCocycle fallbackGluing fallbackCocycle :=
    ⟨fun t i j k => by simp [fallbackCocycle], by
      rintro ⟨t, a⟩ i j hi hj
      revert t a i j
      decide⟩
  obtain ⟨u, hu, huc⟩ :=
    hc.isExactCocycle_of_homeomorph_sphere hasNoReversedEdge_fallbackGluing e
  have h1 : u 0 3 = u 0 0 := hu (0, 1) 0 (by decide)
  have h2 : u 0 2 = u 0 0 := hu (0, 2) 0 (by decide)
  have h3 : u 0 2 = u 0 1 := hu (0, 0) 1 (by decide)
  have := huc 0 0 1
  rw [← h2, ← h3, sub_self] at this
  exact absurd this (by decide)

end NormalSurfaces
