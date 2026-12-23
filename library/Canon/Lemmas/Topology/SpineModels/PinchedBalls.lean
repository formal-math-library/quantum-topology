/-
Two balls with one common corner.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Connected
import Canon.Lemmas.Topology.SpineModels.EulerSums
import Canon.Lemmas.Topology.SpineModels.ToggleCollapse

/-!
# Two balls with one common corner

On eight labels: the cone with apex `4` over the boundary of the tetrahedron on `0, 1, 2, 3`, and
the tetrahedron on `0, 5, 6, 7`.  The union is no manifold at the corner `0`, but it collapses onto
the apex, which lies off its boundary.

This file contains lemmas and auxiliary definitions.
-/

noncomputable section

open Set Geometry

namespace SpineModels.PinchedBalls

/-- The tetrahedra: four at the apex and the one beyond the common corner. -/
def tetrahedron : Fin 5 → Fin 4 → Fin 8 :=
  ![![0, 1, 2, 4], ![0, 1, 3, 4], ![0, 2, 3, 4], ![1, 2, 3, 4], ![0, 5, 6, 7]]

/-- The two balls. -/
def whole : PreAbstractSimplicialComplex (Fin 8) where
  faces := {a | a.Nonempty ∧ ∃ i, a ⊆ Finset.univ.image (tetrahedron i)}
  isRelLowerSet_faces := fun _ ha => ⟨ha.1, fun _ hba hb => ⟨hb, ha.2.imp fun _ => hba.trans⟩⟩

/-- Their boundaries. -/
def spheres : PreAbstractSimplicialComplex (Fin 8) where
  faces := {a | a ∈ whole.faces ∧ 4 ∉ a ∧ a.card ≤ 3}
  isRelLowerSet_faces := fun _ ha => ⟨ha.1.1, fun _ hba hb =>
    ⟨(whole.isRelLowerSet_faces ha.1).2 hba hb, fun h => ha.2.1 (hba h),
      (Finset.card_le_card hba).trans ha.2.2⟩⟩

/-- The apex alone. -/
def apex : PreAbstractSimplicialComplex (Fin 8) where
  faces := {a | a.Nonempty ∧ a ⊆ {4}}
  isRelLowerSet_faces := fun _ ha => ⟨ha.1, fun _ hba hb => ⟨hb, hba.trans ha.2⟩⟩

/-- The labels of a tetrahedron differ, and no two tetrahedra have the same labels. -/
theorem tetrahedron_injective : (∀ i, Function.Injective (tetrahedron i)) ∧
    Function.Injective fun i => Finset.univ.image (tetrahedron i) := by
  decide +kernel

/-- A triangle lies in a second tetrahedron exactly when it contains the apex. -/
theorem exists_other_iff : ∀ i, ∀ b : Finset (Fin 4), b.card = 3 →
    ((∃ j, i ≠ j ∧ b.image (tetrahedron i) ⊆ Finset.univ.image (tetrahedron j)) ↔
      4 ∈ b.image (tetrahedron i)) := by
  decide +kernel

/-- A proper part of a tetrahedron without the apex lies in such a triangle. -/
theorem exists_triangle : ∀ i, ∀ b : Finset (Fin 4), 4 ∉ b.image (tetrahedron i) → b.card ≤ 3 →
    ∃ c : Finset (Fin 4), b ⊆ c ∧ c.card = 3 ∧ 4 ∉ c.image (tetrahedron i) := by
  decide +kernel

/-- The free part of the two balls is formed by their boundaries. -/
theorem freePart_whole : freePart whole 3 = spheres := by
  have hcard : ∀ i, ∀ b : Finset (Fin 4), (b.image (tetrahedron i)).card = b.card := fun i b =>
    Finset.card_image_of_injective _ (tetrahedron_injective.1 i)
  have hface : ∀ i, Finset.univ.image (tetrahedron i) ∈ whole.faces := fun i =>
    ⟨Finset.univ_nonempty.image _, i, subset_rfl⟩
  refine PreAbstractSimplicialComplex.ext (Set.ext fun a => ⟨?_, ?_⟩)
  · rintro ⟨ha, u, ⟨-, i, hi⟩, hau, hc, w, -, hw⟩
    refine ⟨ha, fun h4 => ?_, hc ▸ Finset.card_le_card hau⟩
    obtain ⟨b, -, rfl⟩ := Finset.subset_image_iff.1 hi
    obtain ⟨j, hij, hj⟩ := (exists_other_iff i b (hcard i b ▸ hc)).2 (hau h4)
    exact hij (tetrahedron_injective.2 ((hw _ ⟨hface i, hi, hcard i _⟩).trans
      (hw _ ⟨hface j, hj, hcard j _⟩).symm))
  · rintro ⟨⟨hne, i, hi⟩, h4, hc⟩
    obtain ⟨b, -, rfl⟩ := Finset.subset_image_iff.1 hi
    obtain ⟨c, hbc, hc, h4⟩ := exists_triangle i b h4 (hcard i b ▸ hc)
    have hsub := Finset.image_subset_image (f := tetrahedron i) (Finset.subset_univ c)
    refine ⟨⟨hne, i, hi⟩, _, ⟨hne.mono (Finset.image_subset_image hbc), i, hsub⟩,
      Finset.image_subset_image hbc, (hcard i c).trans hc, _, ⟨hface i, hsub, hcard i _⟩, ?_⟩
    rintro w ⟨⟨-, j, hj⟩, hw, hwc⟩
    obtain rfl := Finset.eq_of_subset_of_card_le hj (by rw [hwc, hcard]; rfl)
    by_contra hij
    exact h4 ((exists_other_iff i c hc).1 ⟨j, fun h => hij (h ▸ rfl), hw⟩)

/-- The boundary of the two balls, in space. -/
theorem boundary_whole : (realise whole).boundary 3 = realise spheres := by
  rw [boundary_realise, freePart_whole]

/-- Whether a face has a corner of the second ball other than the common one. -/
def level (s : Finset (Fin 8)) : ℕ := if Disjoint s {5, 6, 7} then 0 else 1

/-- The label to which a face is pushed: the apex in the first ball, the common corner in the
second. -/
def push (s : Finset (Fin 8)) : Fin 8 := if Disjoint s {5, 6, 7} then 4 else 0

/-- The two balls collapse onto the apex. -/
theorem polyhedronCollapses_whole :
    SimplicialComplex.PolyhedronCollapses (realise whole).space (realise apex).space := by
  refine ⟨realise whole, realise apex, finite_faces_realise _, rfl, rfl,
    reflTransGen_collapse_realise ?_ push level ?_ ?_ fun s _ t _ _ _ hst => ?_⟩
  · simp only [whole, apex, mem_ofPred_eq, Set.subset_def]
    decide +kernel
  · simp only [whole, apex, mem_ofPred_eq]
    decide +kernel
  · simp only [whole, apex, mem_ofPred_eq]
    decide +kernel
  · have h : Disjoint t {5, 6, 7} → Disjoint s {5, 6, 7} := fun h => h.mono_left hst
    unfold level push
    split_ifs <;> simp_all

/-- The apex as a point. -/
theorem space_apex : (realise apex).space = {corner 4} := by
  refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2
    ((realise apex).convexHull_subset_space (image_corner_mem_faces_iff.2
      (show ({4} : Finset (Fin 8)) ∈ apex.faces from ⟨by simp, subset_rfl⟩))
        (subset_convexHull ℝ _ (by simp))))
  obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨a, ha, rfl⟩ := mem_faces_realise_iff.1 hs
  obtain rfl : a = {4} := (Finset.Nonempty.subset_singleton_iff ha.1).1 ha.2
  simpa using hx

/-- The two balls are connected. -/
theorem isConnected_whole : IsConnected (realise whole).space :=
  (HandleCalculus.isConnected_iff_of_polyhedronCollapses polyhedronCollapses_whole).2
    (space_apex ▸ isConnected_singleton)

/-- The two balls have a boundary, and the apex lies off it. -/
theorem space_apex_subset : ((realise whole).boundary 3).space.Nonempty ∧
    (realise apex).space ⊆ (realise whole).space \ ((realise whole).boundary 3).space := by
  rw [boundary_whole]
  refine ⟨⟨corner 0, (realise _).convexHull_subset_space (image_corner_mem_faces_iff.2
    (show ({0} : Finset (Fin 8)) ∈ spheres.faces from
      ⟨⟨by simp, 0, by decide +kernel⟩, by decide⟩)) (subset_convexHull ℝ _ (by simp))⟩, ?_⟩
  intro x hx
  obtain ⟨h0, h1, hs⟩ := mem_space_realise_iff.1 hx
  refine ⟨mem_space_realise_iff.2 ⟨h0, h1, hs.1, 0, hs.2.trans (by decide +kernel)⟩, fun h => ?_⟩
  obtain ⟨v, hv⟩ := hs.1
  exact (mem_space_realise_iff.1 h).2.2.2.1 (Finset.mem_singleton.1 (hs.2 hv) ▸ hv)

/-- The two balls have Euler characteristic one and their boundaries three. -/
theorem euler_sum_whole_spheres :
    ∑ s ∈ (finite_faces_realise whole).toFinset, (-1 : ℤ) ^ (s.card - 1) = 1 ∧
      ∑ s ∈ (finite_faces_realise spheres).toFinset, (-1 : ℤ) ^ (s.card - 1) = 3 := by
  rw [euler_sum_realise whole
      (Finset.univ.filter fun a => a.Nonempty ∧ ∃ i, a ⊆ Finset.univ.image (tetrahedron i))
      fun a => by simp [whole], euler_sum_realise spheres (Finset.univ.filter fun a =>
        (a.Nonempty ∧ ∃ i, a ⊆ Finset.univ.image (tetrahedron i)) ∧ 4 ∉ a ∧ a.card ≤ 3)
      fun a => by simp [spheres, whole]]
  decide +kernel

end SpineModels.PinchedBalls

end
