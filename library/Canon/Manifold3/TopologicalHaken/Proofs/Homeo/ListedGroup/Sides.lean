/-
The sublist of the sides of a listed manifold.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryTest.ListedBoundary

/-!
# The boundary sublist

The sides of a list make a list with the same bound on the labels, every member of it in a member
of the list; when the space of the list is a manifold, the space of the sides is the boundary.

## Main definitions and results

* `LowDimensionalTopology.ListedGroup.sideList`, `primrec_sideList`.
* `LowDimensionalTopology.ListedGroup.exists_superset_of_mem_sideList`.
* `LowDimensionalTopology.ListedGroup.tetrahedraSpace_sideList`: its space is the boundary.
-/

open Set
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Haken (isSide isQuadOver quadSets mem_boundaryTriangles_quadSets)

namespace LowDimensionalTopology.ListedGroup

variable {c : ℕ × List (List ℕ)}

/-- The sides of a list, each as its three labels in increasing order. -/
def sideList (c : ℕ × List (List ℕ)) : List (List ℕ) :=
  (List.range (c.1 + 1)).flatMap fun a => (List.range (c.1 + 1)).flatMap fun b =>
    (List.range (c.1 + 1)).flatMap fun e => bif isSide c a b e then [[a, b, e]] else []

theorem mem_sideList {u : List ℕ} : u ∈ sideList c ↔ ∃ a b e, (a ≤ c.1 ∧ b ≤ c.1 ∧ e ≤ c.1) ∧
    isSide c a b e = true ∧ u = [a, b, e] := by
  simp only [sideList, List.mem_flatMap, List.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨a, ha, b, hb, e, he, hu⟩
    cases hs : isSide c a b e <;> simp [hs] at hu
    exact ⟨a, b, e, ⟨ha, hb, he⟩, hs, hu⟩
  · rintro ⟨a, b, e, ⟨ha, hb, he⟩, hs, rfl⟩
    exact ⟨a, ha, b, hb, e, he, by simp [hs]⟩

/-- The sides are computed from the list primitive recursively. -/
theorem primrec_sideList : Primrec sideList := by
  have hn : Primrec fun c : ℕ × List (List ℕ) => List.range (c.1 + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp Primrec.fst)
  have h : Primrec fun q : (((ℕ × List (List ℕ)) × ℕ) × ℕ) × ℕ =>
      bif isSide q.1.1.1 q.1.1.2 q.1.2 q.2 then [[q.1.1.2, q.1.2, q.2]] else [] := by
    have ha := Primrec.snd.comp (Primrec.fst.comp
      (Primrec.fst (α := ((ℕ × List (List ℕ)) × ℕ) × ℕ) (β := ℕ)))
    have hb := Primrec.snd.comp (Primrec.fst (α := ((ℕ × List (List ℕ)) × ℕ) × ℕ) (β := ℕ))
    exact Primrec.cond (NormalSurfaces.Haken.primrec_isSide
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) ha hb Primrec.snd)
      (Primrec.list_cons.comp (Primrec.list_cons.comp ha (Primrec.list_cons.comp hb
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))) (Primrec.const []))
      (Primrec.const [])
  exact Primrec.list_flatMap hn (Primrec.list_flatMap (hn.comp Primrec.fst)
    (Primrec.list_flatMap (hn.comp (Primrec.fst.comp Primrec.fst)) h.to₂).to₂).to₂

/-- A side lies in a member. -/
theorem exists_superset_of_mem_sideList {u : List ℕ} (hu : u ∈ sideList c) :
    ∃ M ∈ c.2, u ⊆ M := by
  obtain ⟨a, b, e, -, hs, rfl⟩ := mem_sideList.1 hu
  simp only [isSide, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨i, hi, hq⟩ : ∃ i < (NormalSurfaces.tetraList c).length,
      isQuadOver (NormalSurfaces.tetraList c) i a b e = true := by
    by_contra! hno
    rw [NormalSurface.sumBelow_eq, Finset.sum_eq_zero fun i hi => by
      simp [hno i (Finset.mem_range.1 hi)]] at hs
    exact zero_ne_one hs.2.2
  obtain ⟨k, hk, hks⟩ := NormalSurfaces.mem_tetraList.1 (List.getElem_mem hi)
  simp only [isQuadOver, Bool.and_eq_true, decide_eq_true_eq, List.idxOf_lt_length_iff,
    List.getD_eq_getElem _ _ hi, ← hks, NormalSurfaces.mem_sortLabels] at hq
  exact ⟨k, hk, by simp [hq.2.1.2, hq.2.2.1.2, hq.2.2.2.2]⟩

/-- **The space of the sides is the boundary.** -/
theorem tetrahedraSpace_sideList (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c)) :
    tetrahedraSpace (c.1, sideList c) =
      Subtype.val '' TopManifold.boundary 3 (tetrahedraSpace c) := by
  classical
  rw [NormalSurfaces.Haken.image_boundary_eq_sideSpace hM, NormalSurfaces.space_spanComplex]
  have hset : ∀ a b e : Fin (c.1 + 1),
      (Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ [(a : ℕ), b, e]) = {a, b, e} :=
    fun a b e => by ext v; simp [Fin.ext_iff]
  ext x
  simp only [tetrahedraSpace, mem_iUnion, Finset.mem_coe, mem_boundaryTriangles_quadSets,
    exists_prop, mem_sideList]
  constructor
  · rintro ⟨_, ⟨a, b, e, ⟨ha, hb, he⟩, hs, rfl⟩, hx⟩
    refine ⟨_, ⟨⟨a, Nat.lt_succ_of_le ha⟩, ⟨b, Nat.lt_succ_of_le hb⟩, ⟨e, Nat.lt_succ_of_le he⟩,
      hs, rfl⟩, ?_⟩
    rwa [← hset]
  · rintro ⟨_, ⟨a, b, e, hs, rfl⟩, hx⟩
    exact ⟨_, ⟨a, b, e, ⟨Nat.lt_succ_iff.1 a.isLt, Nat.lt_succ_iff.1 b.isLt,
      Nat.lt_succ_iff.1 e.isLt⟩, hs, rfl⟩, by rw [hset]; exact hx⟩

end LowDimensionalTopology.ListedGroup
