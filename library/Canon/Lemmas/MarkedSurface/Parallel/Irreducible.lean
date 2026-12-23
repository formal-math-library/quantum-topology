/-
A finite union of irreducible diagrams that meet only in marked points.
-/
import Canon.Lemmas.MarkedSurface.Numbering.Hom
import Canon.Lemmas.MarkedSurface.Parallel.Product
import Canon.Lemmas.MarkedSurface.ResolutionCharts

/-!
# Unions of irreducible diagrams that meet only in marked points

Let finitely many irreducible diagrams on a marked surface meet one another at most in marked
points.  Their union is irreducible (`MarkedSurface.isIrreducible_iUnion`):

* it is a curve diagram (`MarkedSurface.isCurveDiagram_biUnion`);
* near a point that is not marked the union is one of the diagrams, so it has no crossing;
* a loop of the union without marked points is connected, so it lies on one of the diagrams, and
  a disc that it bounds and that misses the rest of the union misses the rest of that diagram
  (`MarkedSurface.IsLoopRemoval.exists_of_iUnion`);
* the boundary circle of a monogon of the union, without its marked point, is connected, so the
  circle lies on one of the diagrams, of which the disc is a monogon
  (`MarkedSurface.HasMonogon.exists_of_iUnion`).

The diagrams need not be connected.
-/

open Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- The boundary circle of a closed disc is preconnected. -/
theorem IsDisk.isPreconnected_circle {B C : Set S} (hD : IsDisk B C) : IsPreconnected C := by
  obtain ⟨f, hf, rfl, rfl⟩ := hD
  have h0 : f ⟨0, by simp⟩ ∉ f '' {z | ‖(z : ℂ)‖ = 1} := by
    rintro ⟨z, hz, h⟩
    rw [hf.injective h] at hz
    simp at hz
  have h := IsDisk.isPreconnected_circle_diff ⟨f, hf, rfl, rfl⟩ (f ⟨0, by simp⟩)
  rwa [sdiff_singleton_eq_self h0] at h

/-- A preconnected set that is covered by finitely many closed sets, no two of which have a
common point on it, lies in each of these sets that it meets. -/
theorem subset_of_isPreconnected_of_subset_iUnion {ι : Type*} [Finite ι] {s : Set S}
    (hs : IsPreconnected s) {Q : ι → Set S} (hQ : ∀ a, IsClosed (Q a)) (hcov : s ⊆ ⋃ a, Q a)
    (hdisj : ∀ a b, a ≠ b → s ∩ (Q a ∩ Q b) = ∅) {a : ι} (ha : (s ∩ Q a).Nonempty) :
    s ⊆ Q a := by
  obtain ⟨c, hcs, hca⟩ := ha
  have hv : IsClosed (⋃ b ∈ {b | b ≠ a}, Q b) :=
    (Set.toFinite _).isClosed_biUnion fun b _ => hQ b
  have hcov' : s ⊆ Q a ∪ ⋃ b ∈ {b | b ≠ a}, Q b := by
    intro x hx
    obtain ⟨b, hb⟩ := mem_iUnion.1 (hcov hx)
    by_cases hba : b = a
    · exact Or.inl (hba ▸ hb)
    · exact Or.inr (mem_iUnion₂.2 ⟨b, hba, hb⟩)
  have hmeet : ∀ x ∈ s, x ∈ Q a → x ∉ ⋃ b ∈ {b | b ≠ a}, Q b := by
    intro x hxs hxa hxv
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hxv
    have hmem : x ∈ s ∩ (Q a ∩ Q b) := ⟨hxs, hxa, hxb⟩
    rw [hdisj a b (Ne.symm hb)] at hmem
    exact hmem
  have hempty : s ∩ (Q a ∩ ⋃ b ∈ {b | b ≠ a}, Q b) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hxs, hxa, hxv⟩
    exact hmeet x hxs hxa hxv
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hs _ _ (hQ a) hv hcov' hempty with h | h
  · exact h
  · exact absurd (h hcs) (hmeet c hcs hca)

/-- If a loop can be removed from a finite union of closed sets that meet one another only in
marked points, it lies on one of them and can be removed from it: the disc that it bounds
misses the rest of that set. -/
theorem IsLoopRemoval.exists_of_iUnion {ι : Type*} [Finite ι] {Q : ι → Set S}
    (hcl : ∀ a, IsClosed (Q a)) (hd : ∀ a b, a ≠ b → Q a ∩ Q b ⊆ M) {K' P : Set S}
    (h : IsLoopRemoval M (⋃ a, Q a) K' P) : ∃ a, IsLoopRemoval M (Q a) (Q a ∩ K') P := by
  obtain ⟨B, C, hD, hK, hBK, hBM, hPC⟩ := h
  have hCB : C ⊆ B := hD.boundary_subset
  have hCM : ∀ x ∈ C, x ∉ M := by
    intro x hxC hxM
    have hmem : x ∈ P ∩ C := ⟨hBM ▸ ⟨hCB hxC, hxM⟩, hxC⟩
    rw [hPC] at hmem
    exact hmem
  obtain ⟨c, hc⟩ := SkeinAlgebra.nonempty_of_isDisk hD
  have hCK : C ⊆ ⋃ a, Q a := hK ▸ subset_union_right
  obtain ⟨a, hca⟩ := mem_iUnion.1 (hCK hc)
  have hCa : C ⊆ Q a := by
    refine subset_of_isPreconnected_of_subset_iUnion hD.isPreconnected_circle hcl hCK
      (fun a b hab => ?_) ⟨c, hc, hca⟩
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hxC, hxab⟩
    exact hCM x hxC (hd a b hab hxab)
  refine ⟨a, B, C, hD, ?_, ?_, hBM, hPC⟩
  · ext x
    constructor
    · intro hx
      have hx' : x ∈ K' ∪ C := hK ▸ mem_iUnion.2 ⟨a, hx⟩
      exact hx'.imp (fun h => ⟨hx, h⟩) id
    · rintro (⟨hx, -⟩ | hx)
      exacts [hx, hCa hx]
  · rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hxB, -, hxK'⟩
    have hmem : x ∈ B ∩ K' := ⟨hxB, hxK'⟩
    rw [hBK] at hmem
    exact hmem

variable [T2Space S]

/-- If a finite union of closed sets that meet one another only in marked points has a monogon,
the boundary circle of the monogon lies on one of the sets, which has this monogon. -/
theorem HasMonogon.exists_of_iUnion {ι : Type*} [Finite ι] {Q : ι → Set S}
    (hcl : ∀ a, IsClosed (Q a)) (hd : ∀ a b, a ≠ b → Q a ∩ Q b ⊆ M)
    (h : HasMonogon M (⋃ a, Q a)) : ∃ a, HasMonogon M (Q a) := by
  obtain ⟨B, C, K', p, hD, hK'cl, hK, hBK, hBM, hpC⟩ := h
  have hCB : C ⊆ B := hD.boundary_subset
  have hCM : ∀ x ∈ C \ {p}, x ∉ M := by
    rintro x ⟨hxC, hxp⟩ hxM
    have hmem : x ∈ B ∩ M := ⟨hCB hxC, hxM⟩
    rw [hBM] at hmem
    exact hxp hmem
  obtain ⟨c, hc⟩ := hD.nonempty_circle_diff p
  have hCK : C ⊆ ⋃ a, Q a := hK ▸ subset_union_right
  obtain ⟨a, hca⟩ := mem_iUnion.1 (hCK hc.1)
  -- the circle without the marked point lies on one of the sets
  have hCa' : C \ {p} ⊆ Q a := by
    refine subset_of_isPreconnected_of_subset_iUnion (hD.isPreconnected_circle_diff p) hcl
      (sdiff_subset.trans hCK) (fun a b hab => ?_) ⟨c, hc, hca⟩
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hxC, hxab⟩
    exact hCM x hxC (hd a b hab hxab)
  -- the marked point is a limit of other points of the circle
  have hpcl : p ∈ closure (C \ {p}) := by
    by_contra hp
    have hcov : C ⊆ closure (C \ {p}) ∪ {p} := by
      intro x hx
      by_cases hxp : x = p
      · exact Or.inr hxp
      · exact Or.inl (subset_closure ⟨hx, hxp⟩)
    have hempty : C ∩ (closure (C \ {p}) ∩ {p}) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨-, hx1, hx2⟩
      rw [mem_singleton_iff] at hx2
      exact hp (hx2 ▸ hx1)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hD.isPreconnected_circle _ _
      isClosed_closure isClosed_singleton hcov hempty with h | h
    · exact hp (h hpC)
    · exact hc.2 (h hc.1)
  have hCa : C ⊆ Q a := by
    intro x hx
    by_cases hxp : x = p
    · rw [hxp]
      exact (hcl a).closure_subset_iff.2 hCa' hpcl
    · exact hCa' ⟨hx, hxp⟩
  refine ⟨a, B, C, Q a ∩ K', p, hD, (hcl a).inter hK'cl, ?_, ?_, hBM, hpC⟩
  · ext x
    constructor
    · intro hx
      have hx' : x ∈ K' ∪ C := hK ▸ mem_iUnion.2 ⟨a, hx⟩
      exact hx'.imp (fun h => ⟨hx, h⟩) id
    · rintro (⟨hx, -⟩ | hx)
      exacts [hx, hCa hx]
  · rintro x ⟨hxB, -, hxK'⟩
    exact hBK ⟨hxB, hxK'⟩

/-- **Unions of irreducible diagrams.**  A finite union of irreducible diagrams that meet one
another only in marked points is irreducible. -/
theorem isIrreducible_iUnion {ι : Type*} [Finite ι] {Q : ι → Set S}
    (hQ : ∀ a, IsIrreducible M (Q a)) (hd : ∀ a b, a ≠ b → Q a ∩ Q b ⊆ M) :
    IsIrreducible M (⋃ a, Q a) := by
  have hcl : ∀ a, IsClosed (Q a) := fun a => (hQ a).1.isCompact.isClosed
  have hcd : IsCurveDiagram M (⋃ a, Q a) := by
    cases nonempty_fintype ι
    simpa using isCurveDiagram_biUnion Finset.univ (fun a _ => (hQ a).1) fun a _ b _ => hd a b
  refine ⟨hcd, ?_, ?_, ?_, ?_⟩
  · -- near a point that is not marked the union is one of the diagrams
    intro p hp hpM
    obtain ⟨a, hpa⟩ := mem_iUnion.1 hp
    have hv : IsClosed (⋃ b ∈ {b | b ≠ a}, Q b) :=
      (Set.toFinite _).isClosed_biUnion fun b _ => hcl b
    refine ((hQ a).2.1 p hpa hpM).of_inter_eq hv.isOpen_compl ?_ ?_
    · intro hpv
      obtain ⟨b, hb, hpb⟩ := mem_iUnion₂.1 hpv
      exact hpM (hd a b (Ne.symm hb) ⟨hpa, hpb⟩)
    · ext x
      constructor
      · rintro ⟨hxa, hxU⟩
        exact ⟨mem_iUnion.2 ⟨a, hxa⟩, hxU⟩
      · rintro ⟨hx, hxU⟩
        obtain ⟨b, hxb⟩ := mem_iUnion.1 hx
        by_cases hba : b = a
        · exact ⟨hba ▸ hxb, hxU⟩
        · exact absurd (mem_iUnion₂.2 ⟨b, hba, hxb⟩) hxU
  · intro K' h
    obtain ⟨a, h'⟩ := h.exists_of_iUnion hcl hd
    exact (hQ a).2.2.1 _ h'
  · intro K' p h
    obtain ⟨a, h'⟩ := h.exists_of_iUnion hcl hd
    exact (hQ a).2.2.2.1 _ p h'
  · intro h
    obtain ⟨a, h'⟩ := h.exists_of_iUnion hcl hd
    exact (hQ a).2.2.2.2 h'

end MarkedSurface
