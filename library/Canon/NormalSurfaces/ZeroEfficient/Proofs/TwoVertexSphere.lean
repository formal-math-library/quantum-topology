/-
A 0-efficient triangulation of the 3-sphere by one tetrahedron.
-/
import Canon.Lemmas.NormalSurface.Gluing.SphereSearch
import Canon.NormalSurfaces.Manifold.Proofs.SphericalGluing
import Canon.NormalSurfaces.ZeroEfficient.Proofs.AlmostNormalGivesSphere
import Canon.NormalSurfaces.ZeroEfficient.Proofs.TwoVertices
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSphere
import Canon.Lemmas.NormalSurfaces.Orientation.SignOrientation

/-!
# A 3-sphere whose normal spheres link vertices

One tetrahedron, its face 0 glued to the face 1 by the transposition of the corners 0 and 1 and
its face 2 to the face 3 by that of the corners 2 and 3.  It has two vertices and three edges.  The
matching equations allow only the two links and multiples of one square, which is a torus, so the
links are its only normal spheres; the two links with a tube are an almost normal sphere, and the
space is the 3-sphere.

## Main results

* `NormalSurfaces.sphereModelGluing`, `NormalSurfaces.sphereModelGluing_spec`: the hypotheses of
  the criterion of Rubinstein and Thompson and both sides of it hold for this gluing.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv Metric TetrahedralGluing NormalSurface

namespace NormalSurfaces

/-- The partner of each face of the model. -/
def sphereModelFace : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- The relabelling at each face of the model. -/
def sphereModelMap : Fin 4 → Perm (Fin 4) := ![swap 0 1, swap 0 1, swap 2 3, swap 2 3]

/-- A gluing of one tetrahedron with two vertices, whose space is the 3-sphere. -/
def sphereModelGluing : TetrahedralGluing (Fin 1) where
  partner f := (0, sphereModelFace f.2)
  vertexMap f := sphereModelMap f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The model is connected. -/
theorem connectedSpace_sphereModelGluing : ConnectedSpace sphereModelGluing.space := by
  have : PathConnectedSpace (stdSimplex ℝ (Fin 4)) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_stdSimplex ℝ (Fin 4)).isPathConnected ⟨_, single_mem_stdSimplex ℝ 0⟩)
  refine (Function.Surjective.connectedSpace
    (f := fun x => Quot.mk sphereModelGluing.Glued ⟨0, x⟩)
    (fun z => ?_) (continuous_quot_mk.comp continuous_sigmaMk))
  obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep z
  obtain rfl : t = 0 := Subsingleton.elim t 0
  exact ⟨x, rfl⟩

/-- The eight classes of end pairs, by a representative. -/
def sphereModelRep (i j : Fin 4) : Fin 4 × Fin 4 :=
  ![![(0, 0), (0, 1), (0, 2), (0, 2)], ![(1, 0), (0, 0), (0, 2), (0, 2)],
    ![(2, 0), (2, 0), (2, 2), (2, 3)], ![(2, 0), (2, 0), (3, 2), (2, 2)]] i j

/-- Glued end pairs have one representative. -/
theorem sphereModelRep_glued : ∀ a i j : Fin 4, a ≠ i → a ≠ j →
    sphereModelRep (sphereModelMap a i) (sphereModelMap a j) = sphereModelRep i j := by
  decide

/-- Classes are told apart by the representatives. -/
theorem sphereModelRep_eq_of_endPair_eq {s t : Fin 1} {i j k l : Fin 4}
    (h : sphereModelGluing.endPair (s, i, j) = sphereModelGluing.endPair (t, k, l)) :
    sphereModelRep i j = sphereModelRep k l :=
  congrArg (Quot.lift (fun x : Fin 1 × Fin 4 × Fin 4 => sphereModelRep x.2.1 x.2.2)
    fun x y hxy => by
      obtain ⟨a, hi, hj, rfl⟩ := hxy
      exact (sphereModelRep_glued a _ _ hi hj).symm) h

/-- An end pair is in the class of its representative. -/
theorem endPair_sphereModelRep (i j : Fin 4) :
    sphereModelGluing.endPair (0, i, j) =
      sphereModelGluing.endPair (0, (sphereModelRep i j).1, (sphereModelRep i j).2) := by
  have step : ∀ a i j : Fin 4, a ≠ i → a ≠ j →
      sphereModelGluing.endPair (0, sphereModelMap a i, sphereModelMap a j) =
        sphereModelGluing.endPair (0, i, j) := fun a i j hi hj =>
    sphereModelGluing.endPair_map (t := 0) hi hj
  have u := step 1 0 0 (by decide) (by decide)
  have w := step 3 2 2 (by decide) (by decide)
  have a := step 1 0 2 (by decide) (by decide)
  have b := step 1 0 3 (by decide) (by decide)
  have c := step 3 0 2 (by decide) (by decide)
  have a' := step 1 2 0 (by decide) (by decide)
  have b' := step 1 3 0 (by decide) (by decide)
  have c' := step 3 2 0 (by decide) (by decide)
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | exact u | exact w | exact a | exact c | exact b.trans c
      | exact a' | exact c' | exact b'.trans c'

/-- There is no reversed edge. -/
theorem hasNoReversedEdge_sphereModelGluing : sphereModelGluing.HasNoReversedEdge :=
  fun _ i j hij h =>
    (by decide : ∀ i j : Fin 4, i ≠ j → sphereModelRep i j ≠ sphereModelRep j i) i j hij
      (sphereModelRep_eq_of_endPair_eq h)

/-- Representatives of the three edge ends at each vertex. -/
def sphereModelEnds (r : Fin 4) : Fin 3 → Fin 4 × Fin 4 :=
  if r = 0 then ![(0, 1), (1, 0), (0, 2)] else ![(2, 3), (3, 2), (2, 0)]

/-- They start at the vertex, are edges, differ and are all the edge ends there. -/
theorem sphereModelEnds_spec : ∀ i r, sphereModelRep i i = (r, r) →
    (∀ k, sphereModelRep (sphereModelEnds r k).1 (sphereModelEnds r k).1 = (r, r)) ∧
      (∀ k, sphereModelRep (sphereModelEnds r k).1 (sphereModelEnds r k).2 ≠
        sphereModelRep r r) ∧
      (∀ k l, sphereModelRep (sphereModelEnds r k).1 (sphereModelEnds r k).2 =
        sphereModelRep (sphereModelEnds r l).1 (sphereModelEnds r l).2 → k = l) ∧
      ∀ k l, sphereModelRep k k = (r, r) → sphereModelRep k l ≠ (r, r) →
        ∃ m, sphereModelEnds r m = sphereModelRep k l := by
  decide

/-- Both vertices are spherical: two corners and three edge ends each. -/
theorem isSphericalVertex_sphereModelGluing {v : sphereModelGluing.EndPair}
    (hv : sphereModelGluing.tail v = v) : sphereModelGluing.IsSphericalVertex v := by
  obtain ⟨⟨t, i, j⟩, rfl⟩ := sphereModelGluing.exists_endPair v
  obtain rfl : t = 0 := Subsingleton.elim t 0
  obtain ⟨r, hr⟩ : ∃ r, sphereModelRep i i = (r, r) :=
    ⟨_, Prod.ext rfl ((by decide : ∀ i, (sphereModelRep i i).2 = (sphereModelRep i i).1) i)⟩
  have hv0 : sphereModelGluing.endPair (0, i, j) = sphereModelGluing.endPair (0, r, r) := by
    rw [← hv]
    exact (endPair_sphereModelRep i i).trans (by rw [hr])
  rw [hv0]
  have hmem : ∀ k, sphereModelGluing.endPair (0, k, k) = sphereModelGluing.endPair (0, r, r) ↔
      sphereModelRep k k = (r, r) := fun k =>
    ⟨fun h => (sphereModelRep_eq_of_endPair_eq h).trans
      ((by decide : ∀ i r, sphereModelRep i i = (r, r) → sphereModelRep r r = (r, r)) i r hr),
      fun h => (endPair_sphereModelRep k k).trans (by rw [h])⟩
  have hC : Nat.card (sphereModelGluing.CornerAt (sphereModelGluing.endPair (0, r, r))) = 2 := by
    refine (Nat.card_congr (Equiv.ofBijective
      (fun c : {k : Fin 4 // sphereModelRep k k = (r, r)} =>
        (⟨(0, c.1), (hmem c.1).2 c.2⟩ : sphereModelGluing.CornerAt _))
      ⟨fun k l h => Subtype.ext (congrArg (fun c => c.1.2) h), ?_⟩)).symm.trans ?_
    · rintro ⟨⟨t, k⟩, hk⟩
      obtain rfl : t = 0 := Subsingleton.elim t 0
      exact ⟨⟨k, (hmem k).1 hk⟩, rfl⟩
    · rw [Nat.card_eq_fintype_card]
      exact (by decide : ∀ i r, sphereModelRep i i = (r, r) →
        Fintype.card {k : Fin 4 // sphereModelRep k k = (r, r)} = 2) i r hr
  obtain ⟨htail, hnot, hinj, hall⟩ := sphereModelEnds_spec i r hr
  have hE : Nat.card (sphereModelGluing.EdgeFrom (sphereModelGluing.endPair (0, r, r))) = 3 := by
    refine (Nat.card_congr (Equiv.ofBijective
      (fun k => (⟨sphereModelGluing.endPair (0, (sphereModelEnds r k).1, (sphereModelEnds r k).2),
          (hmem _).2 (htail k), fun h => hnot k (sphereModelRep_eq_of_endPair_eq h)⟩ :
        sphereModelGluing.EdgeFrom (sphereModelGluing.endPair (0, r, r))))
          ⟨fun k l h => hinj k l (sphereModelRep_eq_of_endPair_eq (congrArg Subtype.val h)),
            ?_⟩)).symm.trans (Nat.card_fin 3)
    rintro ⟨e, he, hne⟩
    obtain ⟨⟨t, k, l⟩, rfl⟩ := sphereModelGluing.exists_endPair e
    obtain rfl : t = 0 := Subsingleton.elim t 0
    have hkl : sphereModelRep k l ≠ (r, r) := fun hrep =>
      hne (by rw [endPair_sphereModelRep k l, hrep])
    obtain ⟨m, hm⟩ := hall k l ((hmem k).1 he) hkl
    exact ⟨m, Subtype.ext (by
      change sphereModelGluing.endPair (0, (sphereModelEnds r m).1, (sphereModelEnds r m).2) = _
      rw [hm]
      exact (endPair_sphereModelRep k l).symm)⟩
  rw [IsSphericalVertex, hE, hC]

/-- The model is a closed 3-manifold. -/
theorem isClosedManifold_sphereModelGluing :
    TopManifold.IsClosedManifold 3 sphereModelGluing.space :=
  isClosedManifold_of_isSphericalVertex sphereModelGluing hasNoReversedEdge_sphereModelGluing
    fun _ => isSphericalVertex_sphereModelGluing

/-- The two corners 0 and 1 are at one vertex, as are the corners 2 and 3. -/
theorem vertex_sphereModelGluing :
    sphereModelGluing.vertex 0 1 = sphereModelGluing.vertex 0 0 ∧
      sphereModelGluing.vertex 0 3 = sphereModelGluing.vertex 0 2 :=
  ⟨vertex_vertexMap sphereModelGluing (t := 0) (i := 1) (a := 0) (by decide),
    vertex_vertexMap sphereModelGluing (t := 0) (i := 3) (a := 2) (by decide)⟩

/-- The two vertices differ. -/
theorem vertex_sphereModelGluing_ne :
    sphereModelGluing.vertex 0 0 ≠ sphereModelGluing.vertex 0 2 := fun h =>
  (by decide : sphereModelRep 0 0 ≠ sphereModelRep 2 2)
    (sphereModelRep_eq_of_endPair_eq ((sphereModelGluing.vertex_eq_vertex_iff (0, 0) (0, 2)).1 h))

/-- One copy of the square that separates the corners 0 and 1 from 2 and 3. -/
def sphereModelSquare (p : Fin 1 × Fin 10) : ℕ := if p.2 = 4 then 1 else 0

/-- Every normal 2-sphere of the model is the link of one of the two vertices. -/
theorem forall_normalSphere_sphereModelGluing :
    ∀ S : Set sphereModelGluing.space, sphereModelGluing.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        ∃ v, sphereModelGluing.IsVertexLink v S := by
  refine (forall_normalSphere_isVertexLink_iff_coordinates hasNoReversedEdge_sphereModelGluing).2
    fun x hx hc ho hcon hχ => ?_
  have h := (sphereModelGluing.solvesAll_matchingEquations_iff x).1 hx
  have h7 : ∀ k : Fin 10, 7 ≤ k.val → x (0, k) = 0 := apply_eq_zero_of_octagonCount ho 0
  have o7 := h7 7 (by decide)
  have o8 := h7 8 (by decide)
  have o9 := h7 9 (by decide)
  have e01 := h (0, 0) 1
  have e02 := h (0, 0) 2
  have e23 := h (0, 2) 3
  simp [arcSum, Fin.sum_univ_succ, arcNumber, sphereModelGluing, sphereModelFace, sphereModelMap,
    Equiv.swap_apply_def] at e01 e02 e23
  have c56 := hc 0 5 6 (by simp [IsMiddleType]) (by simp [IsMiddleType]) (by decide)
  obtain ⟨hv1, hv3⟩ := vertex_sphereModelGluing
  have hlink : ∀ r : Fin 4, (r = 0 ∨ r = 2) → 0 < x (0, r.castLE (by norm_num)) →
      x = sphereModelGluing.linkCoordinates (sphereModelGluing.vertex 0 r) := by
    intro r hr hpos
    refine eq_linkCoordinates_of_connected _ ⟨0, r, rfl⟩ hcon ?_
    rintro ⟨s, l⟩
    obtain rfl : s = 0 := Subsingleton.elim s 0
    by_cases hl : l.val < 4
    · simp only [linkCoordinates, dif_pos hl]
      rcases hr with rfl | rfl <;> split_ifs with hv <;> try exact Nat.zero_le _
      all_goals
        fin_cases l <;> simp [hv1, hv3, vertex_sphereModelGluing_ne,
          vertex_sphereModelGluing_ne.symm] at hpos hl hv ⊢ <;> omega
    · simp [linkCoordinates, dif_neg hl]
  by_cases h0 : 0 < x (0, 0)
  · exact ⟨_, hlink 0 (Or.inl rfl) h0⟩
  by_cases h2 : 0 < x (0, 2)
  · exact ⟨_, hlink 2 (Or.inr rfl) h2⟩
  exfalso
  have hxc : ∀ p, x p = x (0, 4) * sphereModelSquare p := by
    rintro ⟨s, k⟩
    obtain rfl : s = 0 := Subsingleton.elim s 0
    fin_cases k <;> simp [sphereModelSquare] <;> omega
  have hsq : ∀ f b, arcSum sphereModelSquare f b =
      arcSum sphereModelSquare (sphereModelGluing.partner f) (sphereModelGluing.vertexMap f b) := by
    decide
  have h1 : sphereModelGluing.HasEulerCharacteristic sphereModelSquare 0 := by
    rw [HasEulerCharacteristic, sphereModelGluing.coordinateWeight_eq
      ((sphereModelGluing.solvesAll_matchingEquations_iff _).2 hsq)]
    decide
  have hall : ∀ c : ℕ, 0 < c →
      sphereModelGluing.HasEulerCharacteristic (fun p => c * sphereModelSquare p) 0 := by
    intro c hc0
    induction c with
    | zero => omega
    | succ c ih =>
      rcases Nat.eq_zero_or_pos c with rfl | hp
      · simpa using h1
      · have heq : (fun p => (c + 1) * sphereModelSquare p) =
            sphereModelSquare + fun p => c * sphereModelSquare p := by
          funext p
          simp only [Pi.add_apply]
          ring
        rw [heq]
        simpa using h1.add (g := sphereModelGluing) hasNoReversedEdge_sphereModelGluing hsq (ih hp)
  have hc0 : 0 < x (0, 4) := by
    obtain ⟨⟨p, hp⟩, -⟩ := hcon
    rw [hxc p] at hp
    exact Nat.pos_of_ne_zero fun e => by simp [e] at hp
  rw [show x = fun p => x (0, 4) * sphereModelSquare p from funext hxc] at hχ
  exact absurd (hχ.unique (g := sphereModelGluing) (hall _ hc0)) (by norm_num)

/-- The model satisfies the hypotheses of the criterion of Rubinstein and Thompson, contains an
almost normal sphere and is the 3-sphere. -/
theorem sphereModelGluing_spec :
    ConnectedSpace sphereModelGluing.space ∧
      TopManifold.IsClosedManifold 3 sphereModelGluing.space ∧
      Nonempty (TopManifold.Orientation 3 sphereModelGluing.space) ∧
      (∀ S : Set sphereModelGluing.space, sphereModelGluing.IsNormalSurface S →
        Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
          ∃ v, sphereModelGluing.IsVertexLink v S) ∧
      (∃ S : Set sphereModelGluing.space, sphereModelGluing.IsAlmostNormalSurface S ∧
        ¬ sphereModelGluing.HasParallelTube S ∧
        Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      Nonempty (sphereModelGluing.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨ε, hε⟩ : HasSigns sphereModelGluing := ⟨fun _ => 0, by unfold IsSigning; decide⟩
  have := connectedSpace_sphereModelGluing
  have hM := isClosedManifold_sphereModelGluing
  have hO := nonempty_orientation_of_isSigning hM hε
  have hS := exists_almostNormal_sphere_of_vertex_ne sphereModelGluing hM
    vertex_sphereModelGluing_ne
  exact ⟨this, hM, hO, forall_normalSphere_sphereModelGluing, hS,
    homeomorph_sphere_of_almostNormal_sphere_proved sphereModelGluing hM hO
      forall_normalSphere_sphereModelGluing hS⟩

end NormalSurfaces
