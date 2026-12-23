/-
A ball around a solid tetrahedron.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Connected
import Canon.Lemmas.Topology.SpineModels.AbstractLinks
import Canon.Lemmas.Topology.SpineModels.ToggleCollapse

/-!
# A solid tetrahedron inside a larger one

The labels `0` to `3` are the corners of the larger tetrahedron and `4` to `7` those of the smaller
one inside it.  The room between the two is filled by a prism over each triangle, made of three
tetrahedra.  The larger tetrahedron collapses onto the smaller one.

This file contains lemmas and auxiliary definitions.
-/

noncomputable section

open Set Geometry

namespace SpineModels.SolidCore

/-- The tetrahedra: three in each prism, and the smaller tetrahedron. -/
def tetrahedron : Fin 13 → Fin 4 → Fin 8 :=
  ![![0, 4, 5, 6], ![0, 1, 5, 6], ![0, 1, 2, 6], ![0, 4, 5, 7], ![0, 1, 5, 7], ![0, 1, 3, 7],
    ![0, 4, 6, 7], ![0, 2, 6, 7], ![0, 2, 3, 7], ![1, 5, 6, 7], ![1, 2, 6, 7], ![1, 2, 3, 7],
    ![4, 5, 6, 7]]

/-- The larger tetrahedron. -/
def whole : PreAbstractSimplicialComplex (Fin 8) where
  faces := {a | a.Nonempty ∧ ∃ i, a ⊆ Finset.univ.image (tetrahedron i)}
  isRelLowerSet_faces := fun _ ha => ⟨ha.1, fun _ hba hb => ⟨hb, ha.2.imp fun _ => hba.trans⟩⟩

/-- The smaller tetrahedron. -/
def core : PreAbstractSimplicialComplex (Fin 8) where
  faces := {a | a.Nonempty ∧ ∀ v ∈ a, 4 ≤ v}
  isRelLowerSet_faces := fun _ ha => ⟨ha.1, fun _ hba hb => ⟨hb, fun v hv => ha.2 v (hba hv)⟩⟩

/-- The smaller tetrahedron is a part of the larger one. -/
theorem core_subset : core.faces ⊆ whole.faces := fun a ha =>
  ⟨ha.1, 12, fun v hv => (by decide +kernel : ∀ v : Fin 8, 4 ≤ v →
    v ∈ Finset.univ.image (tetrahedron 12)) v (ha.2 v hv)⟩

/-- The largest label on the outside. -/
def level (s : Finset (Fin 8)) : ℕ := (s.filter (· < 4)).sup fun v => v

/-- The label inside that belongs to it. -/
def push (s : Finset (Fin 8)) : Fin 8 := Fin.ofNat 8 (level s + 4)

/-- A face with a label on the outside lies in one that contains the label pushed to. -/
theorem exists_insert_push : ∀ i, ∀ b : Finset (Fin 4),
    ¬(∀ v ∈ b.image (tetrahedron i), 4 ≤ v) → 4 ≤ push (b.image (tetrahedron i)) ∧
      ∃ j, insert (push (b.image (tetrahedron i))) (b.image (tetrahedron i)) ⊆
        Finset.univ.image (tetrahedron j) := by
  decide +kernel

/-- A triangle with a label inside lies in two tetrahedra. -/
theorem exists_other : ∀ i, ∀ b : Finset (Fin 4), b.card = 3 → (∃ v ∈ b, 4 ≤ tetrahedron i v) →
    ∃ j, i ≠ j ∧ b.image (tetrahedron i) ⊆ Finset.univ.image (tetrahedron j) := by
  decide +kernel

/-- The labels of a tetrahedron differ, and no two tetrahedra have the same labels. -/
theorem tetrahedron_injective : (∀ i, Function.Injective (tetrahedron i)) ∧
    Function.Injective fun i => Finset.univ.image (tetrahedron i) := by
  decide +kernel

/-- The larger tetrahedron is a manifold with boundary. -/
theorem isCombinatorialManifoldWithBoundary_whole :
    (realise whole).IsCombinatorialManifoldWithBoundary 3 :=
  isCombinatorialManifoldWithBoundary_realise (Equiv.refl _)
    (Q := List.ofFn fun i => List.ofFn fun k => (tetrahedron i k : ℕ))
    (fun a => by simp only [whole, mem_ofPred_eq, Finset.subset_iff, Finset.mem_image,
      Finset.mem_univ, true_and, List.mem_ofFn, Fin.ext_iff, exists_exists_eq_and,
      Equiv.refl_apply])
    (by decide +kernel) (by decide +kernel)

/-- **The larger tetrahedron collapses onto the smaller one.** -/
theorem polyhedronCollapses_whole :
    SimplicialComplex.PolyhedronCollapses (realise whole).space (realise core).space := by
  have hpush : ∀ s ∈ whole.faces, s ∉ core.faces →
      4 ≤ push s ∧ insert (push s) s ∈ whole.faces := by
    rintro s ⟨hne, i, hi⟩ hs
    obtain ⟨b, -, rfl⟩ := Finset.subset_image_iff.1 hi
    obtain ⟨h, h'⟩ := exists_insert_push i b fun h => hs ⟨hne, h⟩
    exact ⟨h, Finset.insert_nonempty _ _, h'⟩
  have hlevel : ∀ s t : Finset (Fin 8), s.filter (· < 4) = t.filter (· < 4) →
      push s = push t ∧ level s = level t := fun s t h => by simp only [push, level, h, and_self]
  refine ⟨realise whole, realise core, finite_faces_realise _, rfl, rfl,
    reflTransGen_collapse_realise core_subset push level (fun s hs hs' => ?_)
      (fun s hs hs' _ => ?_) fun s _ t _ _ _ hst =>
        ⟨Finset.sup_mono (Finset.filter_subset_filter _ hst), fun h => by rw [push, push, h]⟩⟩
  · obtain ⟨h, h'⟩ := hpush s hs hs'
    exact ⟨h', hlevel _ _ (by simp [Finset.filter_insert, h])⟩
  · have h := (hpush s hs hs').1
    have he : (s.erase (push s)).filter (· < 4) = s.filter (· < 4) := by
      rw [Finset.filter_erase]
      exact Finset.erase_eq_of_notMem fun h' => (Finset.mem_filter.1 h').2.not_ge h
    obtain ⟨v, hv, hvm⟩ : ∃ v ∈ s, ¬4 ≤ v := by
      by_contra! hall
      exact hs' ⟨hs.1, hall⟩
    have hv' : v ∈ s.erase (push s) := Finset.mem_erase.2 ⟨fun e => hvm (e ▸ h), hv⟩
    exact ⟨(whole.isRelLowerSet_faces hs).2 (Finset.erase_subset _ _) ⟨v, hv'⟩,
      fun hc => hvm (hc.2 v hv'), hlevel _ _ he⟩

/-- The larger tetrahedron has a boundary, and the smaller one misses it. -/
theorem boundary_whole : ((realise whole).boundary 3).space.Nonempty ∧
    (realise core).space ⊆ (realise whole).space \ ((realise whole).boundary 3).space := by
  have hcard : ∀ i, (Finset.univ.image (tetrahedron i)).card = 4 := fun i =>
    (Finset.card_image_of_injective _ (tetrahedron_injective.1 i)).trans (by simp)
  have htop : ∀ w ∈ whole.faces, w.card = 3 + 1 → ∃ i, w = Finset.univ.image (tetrahedron i) :=
    fun w hw hc => hw.2.imp fun i hi => Finset.eq_of_subset_of_card_le hi (by rw [hc, hcard])
  have hface : ∀ i, Finset.univ.image (tetrahedron i) ∈ whole.faces := fun i =>
    ⟨Finset.univ_nonempty.image _, i, subset_rfl⟩
  rw [boundary_realise]
  constructor
  · refine ⟨corner 0, (realise _).convexHull_subset_space (image_corner_mem_faces_iff.2
      (show ({0} : Finset (Fin 8)) ∈ (freePart whole 3).faces from
        ⟨⟨by simp, 0, by decide +kernel⟩, {0, 1, 2}, ⟨by simp, 2, by decide +kernel⟩, by simp, rfl,
          _, ⟨hface 2, by decide +kernel, hcard 2⟩, fun w hw => ?_⟩))
      (subset_convexHull ℝ _ (by simp))⟩
    obtain ⟨i, rfl⟩ := htop w hw.1 hw.2.2
    have key : ∀ i, {0, 1, 2} ⊆ Finset.univ.image (tetrahedron i) → i = 2 := by decide +kernel
    rw [key i hw.2.1]
  · intro x hx
    obtain ⟨h0, h1, hs⟩ := mem_space_realise_iff.1 hx
    refine ⟨mem_space_realise_iff.2 ⟨h0, h1, core_subset hs⟩, fun h => ?_⟩
    obtain ⟨-, u, ⟨-, i, hi⟩, hau, hc, w, -, hw⟩ := (mem_space_realise_iff.1 h).2.2
    obtain ⟨b, -, rfl⟩ := Finset.subset_image_iff.1 hi
    obtain ⟨v, hv⟩ := hs.1
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (hau hv)
    obtain ⟨j, hij, hj⟩ := exists_other i b
      (by rwa [Finset.card_image_of_injective _ (tetrahedron_injective.1 i)] at hc)
      ⟨k, hk, hs.2 _ hv⟩
    exact hij (tetrahedron_injective.2 ((hw _ ⟨hface i, hi, hcard i⟩).trans
      (hw _ ⟨hface j, hj, hcard j⟩).symm))

/-- The polyhedron of the smaller tetrahedron is the convex hull of its four corners. -/
theorem space_core : (realise core).space =
    convexHull ℝ (↑(({4, 5, 6, 7} : Finset (Fin 8)).image corner) : Set (Fin 8 → ℝ)) := by
  have key : ∀ v : Fin 8, 4 ≤ v ↔ v ∈ ({4, 5, 6, 7} : Finset (Fin 8)) := by decide +kernel
  refine Subset.antisymm (fun x hx => ?_) ((realise core).convexHull_subset_space
    (image_corner_mem_faces_iff.2 ⟨by simp, fun v hv => (key v).2 hv⟩))
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨a, ha, rfl⟩ := mem_faces_realise_iff.1 hs
  exact convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image fun v hv =>
    (key v).1 (ha.2 v hv))) hxs

/-- The larger tetrahedron is connected. -/
theorem isConnected_whole : IsConnected (realise whole).space := by
  refine (HandleCalculus.isConnected_iff_of_polyhedronCollapses polyhedronCollapses_whole).2 ?_
  rw [space_core]
  exact ⟨convexHull_nonempty_iff.2 (by simp), (convex_convexHull ℝ _).isPreconnected⟩

end SpineModels.SolidCore

end
