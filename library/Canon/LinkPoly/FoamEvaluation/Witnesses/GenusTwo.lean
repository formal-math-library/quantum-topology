import Canon.LinkPoly.FoamEvaluation.Foam
import Canon.LinkPoly.FoamEvaluation.Witnesses.Foams
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# A closed foam with negative Euler characteristic

* `GlFoam.Witness.genusTwo`: a closed surface of genus two, one facet of thickness `1`.
-/

namespace GlFoam.Witness

open Triangulation FiniteCheck

/-- Two tori of seven vertices with a triangle taken out of each, glued along its boundary: a
closed surface of genus two. -/
def genusTwoVertex : Fin 26 → Fin 3 → Fin 11 :=
  ![![0, 3, 2], ![1, 2, 4], ![1, 4, 3], ![2, 3, 5], ![2, 5, 4], ![3, 4, 6], ![3, 6, 5],
    ![4, 5, 0], ![4, 0, 6], ![5, 6, 1], ![5, 1, 0], ![6, 0, 2], ![6, 2, 1], ![0, 1, 7],
    ![3, 7, 8], ![3, 8, 1], ![7, 1, 9], ![7, 9, 8], ![1, 8, 10], ![1, 10, 9], ![8, 9, 0],
    ![8, 0, 10], ![9, 10, 3], ![9, 3, 0], ![10, 0, 7], ![10, 7, 3]]

/-- The successor of a dart around its end in the surface of genus two. -/
def genusTwoSucc (d : (Fin 26 × Fin 3) × Bool) : (Fin 26 × Fin 3) × Bool :=
  dartOfIndex (([18, 69, 68, 141, 140, 19, 28, 13, 12, 75, 74, 29, 30, 95, 94, 11, 10, 31, 40, 25, 24, 3, 2,
    41, 42, 9, 8, 23, 22, 43, 52, 37, 36, 15, 14, 53, 54, 21, 20, 35, 34, 55, 64, 49, 48, 27,
    26, 65, 66, 33, 32, 47, 46, 67, 76, 61, 60, 39, 38, 77, 78, 45, 44, 59, 58, 79, 4, 73, 72,
    51, 50, 5, 6, 57, 56, 71, 70, 7, 96, 147, 146, 63, 62, 97, 106, 91, 90, 153, 152, 107, 108,
    17, 16, 89, 88, 109, 118, 103, 102, 81, 80, 119, 120, 87, 86, 101, 100, 121, 130, 115, 114,
    93, 92, 131, 132, 99, 98, 113, 112, 133, 142, 127, 126, 105, 104, 143, 144, 111, 110, 125,
    124, 145, 154, 139, 138, 117, 116, 155, 0, 123, 122, 137, 136, 1, 82, 151, 150, 129, 128,
    83, 84, 135, 134, 149, 148, 85] : List ℕ).getD (dartIndex d) 0)

/-- The first dart of the region of a dart in the surface of genus two. -/
def genusTwoRegion (d : (Fin 26 × Fin 3) × Bool) : ℕ :=
  ([0, 1, 2, 3, 4, 5, 2, 7, 8, 5, 10, 11, 8, 7, 0, 11, 10, 3, 0, 5, 20, 3, 2, 23, 20, 5, 8, 23,
    2, 11, 8, 3, 32, 11, 0, 35, 32, 3, 20, 35, 0, 23, 20, 11, 4, 23, 8, 1, 4, 11, 32, 1, 8, 35,
    32, 23, 10, 35, 20, 7, 10, 23, 4, 7, 20, 1, 4, 35, 2, 1, 32, 5, 2, 35, 10, 5, 32, 7, 10, 1,
    80, 7, 4, 83, 80, 3, 86, 83, 0, 89, 86, 3, 10, 89, 0, 7, 10, 83, 98, 7, 80, 101, 98, 83, 86,
    101, 80, 89, 86, 7, 110, 89, 10, 113, 110, 7, 98, 113, 10, 101, 98, 89, 4, 101, 86, 1, 4,
    89, 110, 1, 86, 113, 110, 101, 0, 113, 98, 3, 0, 101, 4, 3, 98, 1, 4, 113, 80, 1, 110, 83,
    80, 113, 0, 83, 110, 3] : List ℕ).getD (dartIndex d) 0

/-- A connected graph in which two edges meet at every point is a link of an interior point. -/
theorem interior_of_circle {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n : ℕ) (a : V) (hconn : reach G.Adj n a = Finset.univ)
    (hdeg : ∀ w, (Finset.univ.filter fun x => G.Adj w x).card = 2) : IsInteriorLink G := by
  have two : ∀ w, (G.neighborSet w).ncard = 2 := fun w => by
    rw [ncard_neighborSet]
    exact hdeg w
  have none : branchPoints G = ∅ := Set.eq_empty_iff_forall_notMem.2 fun w hw => by
    have h3 : (G.neighborSet w).ncard = 3 := hw
    have := two w
    omega
  refine ⟨?_, fun w => Or.inl (two w), ?_, Or.inl (by rw [none, Set.ncard_empty]), ?_⟩
  · have : Nonempty V := ⟨a⟩
    refine SimpleGraph.Connected.mk fun x y => ?_
    exact (reachable_of_mem_reach G (hconn ▸ Finset.mem_univ x)).symm.trans
      (reachable_of_mem_reach G (hconn ▸ Finset.mem_univ y))
  · intro e he
    induction e with
    | h x y =>
      rw [SimpleGraph.isBridge_iff, not_not]
      exact SimpleGraph.IsCycles.reachable_deleteEdges he (fun w _ => two w)
  · intro u hu
    exact absurd hu (by rw [none]; exact Set.notMem_empty u)

/-- Every edge of the surface of genus two lies on two triangles. -/
theorem genusTwo_sides : ∀ s, (sidesAlong genusTwoVertex s).card = 2 := by
  decide +kernel

/-- The surface of genus two has no binding. -/
theorem genusTwo_not_binding (s : Fin 26 × Fin 3) : ¬ IsBinding genusTwoVertex s := fun h =>
  absurd ((genusTwo_sides s).symm.trans h) (by decide)

/-- The regions are respected by the turns. -/
theorem genusTwoRegion_turns : ∀ a b, dartPoint genusTwoVertex a = dartPoint genusTwoVertex b →
    TurnsTo genusTwoVertex id (otherCorner a) b → genusTwoRegion a = genusTwoRegion b := by
  decide +kernel

/-- The successor is a turn. -/
theorem genusTwoSucc_turns : ∀ a,
    dartPoint genusTwoVertex (genusTwoSucc a) = dartPoint genusTwoVertex a ∧
      TurnsTo genusTwoVertex id (otherCorner a) (genusTwoSucc a) := by
  decide +kernel

/-- Each region is one orbit of the successor. -/
theorem genusTwoRegion_orbit : ∀ a b, dartPoint genusTwoVertex a = dartPoint genusTwoVertex b →
    genusTwoRegion a = genusTwoRegion b → ∃ j : Fin 10, genusTwoSucc^[j] a = b := by
  decide +kernel

/-- Euler's formula at every vertex of the surface of genus two. -/
theorem genusTwo_euler : ∀ v,
    ((Finset.univ.filter fun d => dartPoint genusTwoVertex d = v).image genusTwoRegion).card +
      (Finset.univ.filter fun w => w ∈ neighbours genusTwoVertex v).card =
        (Finset.univ.filter fun t => ∃ k, genusTwoVertex t k = v).card + 2 := by
  decide +kernel

/-- The links of the surface of genus two are circles. -/
theorem genusTwo_links : ∀ v, ∃ a, reach (linkGraph genusTwoVertex v).Adj 5 a = Finset.univ ∧
    ∀ w, (Finset.univ.filter fun x => (linkGraph genusTwoVertex v).Adj w x).card = 2 := by
  decide +kernel

set_option maxRecDepth 4000 in
/-- The surface of genus two as a foam with one facet of thickness `1`. -/
def genusTwo : Foam (Fin 11) where
  numTriangles := 26
  vertex := genusTwoVertex
  prev := id
  vertex_injective := by decide +kernel
  triangle_injective := by decide +kernel
  sides_le s := le_of_eq_of_le (genusTwo_sides s) (by decide)
  regular_opposite := by decide +kernel
  prev_of_not_binding _ _ := rfl
  prev_of_binding s h := absurd h (genusTwo_not_binding s)
  exists_thick s h := absurd h (genusTwo_not_binding s)
  thickness _ := 1
  thickness_pos _ := Nat.one_pos
  flow s h := absurd h.1 (genusTwo_not_binding s)
  link v _ := Or.inl <| by
    obtain ⟨a, h1, h2⟩ := genusTwo_links v
    exact interior_of_circle _ 5 a h1 h2
  compatible v _ := isCompatibleAt_of_certificate _ _ genusTwoSucc genusTwoRegion 10
    genusTwoRegion_turns genusTwoSucc_turns genusTwoRegion_orbit v (genusTwo_euler v)

/-- The surface of genus two is closed. -/
theorem genusTwo_isClosed : genusTwo.IsClosed := fun s h =>
  absurd ((genusTwo_sides s).symm.trans h) (by decide)

/-- The surface of genus two has one facet. -/
theorem genusTwo_one_facet : Subsingleton (Facet genusTwoVertex) := by
  have key : reach (RegularAdj genusTwoVertex) 8 0 = Finset.univ := by decide +kernel
  have one : ∀ t, Quot.mk (RegularAdj genusTwoVertex) 0 = Quot.mk (RegularAdj genusTwoVertex) t :=
    fun t => Quot.eqvGen_sound (eqvGen_of_mem_reach _ (n := 8) (key ▸ Finset.mem_univ t))
  refine ⟨?_⟩
  rintro ⟨a⟩ ⟨b⟩
  exact (one a).symm.trans (one b)

end GlFoam.Witness
