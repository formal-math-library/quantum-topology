/-
The sides and the boundary chain of a list read on the set of its sorted tetrahedra.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Signs

/-!
# Counting the tetrahedra over a triangle

Three increasing labels are a side exactly when one tetrahedron of the list lies over them.  The
coefficient of a triangle in the boundary chain is a sum over the tetrahedra over it, and is a
unit when there is one only.

## Main definitions and results

* `LowDimensionalTopology.ListedGroup.membersOver`, `mem_sideList_iff`.
* `LowDimensionalTopology.ListedGroup.faceCoeff_eq_sum`, `faceCoeff_tetraFaces_eq_or`.
-/

open Manifold3 (IsTetrahedronList)
open NormalSurfaces (tetraList mem_tetraList nodup_tetraList)
open NormalSurfaces.Haken (isSide isQuadOver)

namespace LowDimensionalTopology.ListedGroup

variable {c : ℕ × List (List ℕ)}

/-- The tetrahedra over given labels. -/
def membersOver (c : ℕ × List (List ℕ)) (u : List ℕ) : Finset (List ℕ) :=
  (tetraList c).toFinset.filter fun l => u ⊆ l

theorem mem_membersOver {u l : List ℕ} : l ∈ membersOver c u ↔ l ∈ tetraList c ∧ u ⊆ l := by
  simp [membersOver]

/-- Increasing lists with the same entries are equal. -/
theorem eq_of_pairwise_lt {u v : List ℕ} (hu : u.Pairwise (· < ·)) (hv : v.Pairwise (· < ·))
    (h : ∀ a, a ∈ u ↔ a ∈ v) : u = v :=
  ((List.perm_ext_iff_of_nodup (hu.imp fun h => h.ne) (hv.imp fun h => h.ne)).2 h).eq_of_pairwise
    (fun _ _ _ _ h h' => absurd h' h.not_gt) hu hv

/-- **Sides have exactly one tetrahedron over them.** -/
theorem mem_sideList_iff (hc : IsTetrahedronList c) {u : List ℕ} :
    u ∈ sideList c ↔ u.Pairwise (· < ·) ∧ u.length = 3 ∧ (∀ a ∈ u, a ≤ c.1) ∧
      (membersOver c u).card = 1 := by
  have key : ∀ a b e : ℕ,
      NormalSurface.sumBelow (tetraList c).length
          (fun i => bif isQuadOver (tetraList c) i a b e then 1 else 0) =
        (membersOver c [a, b, e]).card := by
    intro a b e
    rw [NormalSurface.sumBelow_eq]
    have hite : ∀ q : Bool, (bif q then (1 : ℕ) else 0) = if q then 1 else 0 := by decide
    simp only [hite]
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij (fun i _ => (tetraList c).getD i []) (fun i hi => ?_)
      (fun i hi j hj h => ?_) fun l hl => ?_
    · obtain ⟨hi, hp⟩ := Finset.mem_filter.1 hi
      rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 hi)]
      refine mem_membersOver.2 ⟨List.getElem_mem _, ?_⟩
      simp only [isQuadOver, List.getD_eq_getElem _ _ (Finset.mem_range.1 hi), Bool.and_eq_true,
        decide_eq_true_eq, List.idxOf_lt_length_iff] at hp
      simp [hp.2.1, hp.2.2.1, hp.2.2.2]
    · have hi' := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
      have hj' := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
      rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at h
      exact (nodup_tetraList c).getElem_inj_iff.1 h
    · obtain ⟨hl, hsub⟩ := mem_membersOver.1 hl
      obtain ⟨-, -, -, -, h4⟩ := exists_member_of_mem_tetraList hc hl
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
      refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, ?_⟩, List.getD_eq_getElem _ _ hi⟩
      simp only [isQuadOver, List.getD_eq_getElem _ _ hi, List.idxOf_lt_length_iff]
      simp only [List.cons_subset] at hsub
      simp [h4, hsub.1, hsub.2.1, hsub.2.2.1]
  rw [mem_sideList]
  constructor
  · rintro ⟨a, b, e, ⟨ha, hb, he⟩, hs, rfl⟩
    simp only [isSide, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, key] at hs
    obtain ⟨hab, hbe, h1⟩ := hs
    exact ⟨by simp [hab, hbe, hab.trans hbe], rfl, by simp [ha, hb, he], h1⟩
  · rintro ⟨hu, h3, hle, h1⟩
    obtain ⟨a, b, e, rfl⟩ : ∃ a b e, u = [a, b, e] := by
      match u, h3 with
      | [a, b, e], _ => exact ⟨a, b, e, rfl⟩
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hu
    refine ⟨a, b, e, ⟨hle a (by simp), hle b (by simp), hle e (by simp)⟩, ?_, rfl⟩
    simp only [isSide, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, key]
    exact ⟨hu.1.1, hu.2.1, h1⟩

/-- The coefficient of the faces of one tetrahedron at a triangle not in it. -/
theorem faceCoeff_tetraFaces_of_not_subset {l u : List ℕ} (hl : l.Pairwise (· < ·))
    (h4 : l.length = 4) (hu : u.Pairwise (· < ·)) (h3 : u.length = 3) (h : ¬ u ⊆ l) (σ : Bool) :
    faceCoeff (tetraFaces l σ) u = 0 := by
  rw [tetraFaces_eq, faceCoeff, List.map_map]
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  have : faceWithout l j ≠ u := fun e => h ((exists_faceWithout_iff hl h4 hu h3).1 ⟨j, e⟩)
  simp [this]

/-- **The coefficient of a tetrahedron at a face of it is a unit.** -/
theorem faceCoeff_tetraFaces_eq_or {l u : List ℕ} (hl : l.Pairwise (· < ·))
    (h4 : l.length = 4) (hu : u.Pairwise (· < ·)) (h3 : u.length = 3) (h : u ⊆ l) (σ : Bool) :
    faceCoeff (tetraFaces l σ) u = 1 ∨ faceCoeff (tetraFaces l σ) u = -1 := by
  obtain ⟨j, hj⟩ := (exists_faceWithout_iff hl h4 hu h3).2 h
  rw [tetraFaces_eq, faceCoeff, List.map_map,
    ← List.sum_toFinset _ (List.nodup_finRange 4), List.toFinset_finRange,
    Finset.sum_eq_single j (fun k _ hk => by
      have : faceWithout l k ≠ u := fun e => hk (faceWithout_injective hl h4 (e.trans hj.symm))
      simp [this]) fun h => absurd (Finset.mem_univ j) h]
  simp only [Function.comp_apply, decide_eq_true hj, cond_true, paritySign]
  split_ifs <;> simp

/-- **The coefficient of a triangle is a sum over the tetrahedra over it.** -/
theorem faceCoeff_eq_sum (hc : IsTetrahedronList c) {u : List ℕ} (hu : u.Pairwise (· < ·))
    (h3 : u.length = 3) (s : List Bool) :
    faceCoeff (signedFaces (tetraList c) s) u = ∑ l ∈ membersOver c u,
      faceCoeff (tetraFaces l (s.getD ((tetraList c).idxOf l) false)) u := by
  have happ : ∀ A B : List (List ℕ × ℤ), faceCoeff (A ++ B) u = faceCoeff A u + faceCoeff B u :=
    fun A B => by simp [faceCoeff]
  have hflat : ∀ L : List ℕ,
      faceCoeff (L.flatMap fun i => tetraFaces ((tetraList c).getD i []) (s.getD i false)) u =
        (L.map fun i =>
          faceCoeff (tetraFaces ((tetraList c).getD i []) (s.getD i false)) u).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons i L ih => rw [List.flatMap_cons, happ, ih, List.map_cons, List.sum_cons]
  have hmap : ((List.range (tetraList c).length).map fun i =>
      faceCoeff (tetraFaces ((tetraList c).getD i []) (s.getD i false)) u) =
      (tetraList c).map fun l =>
        faceCoeff (tetraFaces l (s.getD ((tetraList c).idxOf l) false)) u := by
    refine List.ext_getElem (by simp) fun i hi hi' => ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi,
      (nodup_tetraList c).idxOf_getElem i hi]
  rw [signedFaces, hflat, hmap, ← List.sum_toFinset _ (nodup_tetraList c), membersOver]
  refine (Finset.sum_filter_of_ne fun l hl hne => ?_).symm
  by_contra h
  obtain ⟨-, -, -, hinc, h4⟩ := exists_member_of_mem_tetraList hc (List.mem_toFinset.1 hl)
  exact hne (faceCoeff_tetraFaces_of_not_subset hinc h4 hu h3 h _)

end LowDimensionalTopology.ListedGroup
