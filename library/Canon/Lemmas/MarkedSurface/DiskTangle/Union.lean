/-
Loops and monogons of one of two transverse diagrams, crossed by the other.
-/
import Canon.Lemmas.MarkedSurface.StateSum.DiskTangle
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts

/-!
# Loops and monogons in a transverse union

Let `K` and `L` be curve diagrams in transverse position whose union is a curve diagram.  A loop
of `L` that bounds a disc off the rest of `L`, or a monogon of `L`, is in general crossed by
strands of `K`, so that the relations (U), (P), (M) of a state sum do not apply to `K ∪ L` as
they stand.  The local moves of a state sum in a disc extend the three relations to a loop that
the rest of the diagram crosses; this file derives from these extensions, taken as hypotheses,
the values of a state sum on `K ∪ L`.

## Main results

* `MarkedSurface.crossesAt_union_of_transverse`: at a common point of `K` and a part `C` of `L`,
  off a closed set `L'` that contains the rest of `L`, the sets `K ∪ L'` and `C` cross.
* `MarkedSurface.IsStateSum.union_loop_of`, `MarkedSurface.IsStateSum.union_puncture_of`,
  `MarkedSurface.IsStateSum.union_monogon_of`: the value of a state sum on `K ∪ L` when a loop
  of `L` bounds a disc without marked point, with one marked point, or when `L` has a monogon.
-/

open Topology Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- Let `K` meet `L` transversally, let `L` be the union of a closed set `L'` and a set `C`, and
let `x` be an unmarked common point of `K` and `C` off `L'`.  Then `K ∪ L'` and `C` cross at
`x`: the chart of transversality at `x`, restricted to the complement of `L'`. -/
theorem crossesAt_union_of_transverse {K L L' C : Set S} (hKL : Transverse M K L)
    (hL : L = L' ∪ C) (hL' : IsClosed L') {x : S} (hxK : x ∈ K) (hxC : x ∈ C) (hxL' : x ∉ L')
    (hxM : x ∉ M) : CrossesAt (K ∪ L') C x := by
  obtain ⟨e, hxe, hx0, hK, hLe⟩ := hKL.1 x ⟨hxK, hL ▸ Or.inr hxC⟩ hxM
  rw [image_inter_source_eq_iff] at hK hLe
  obtain ⟨e', hxe', hx0', hK', hC'⟩ := exists_chart_of_forall_of_isOpen e hxe
    hL'.isOpen_compl hxL' (Homeomorph.refl ℂ)
    (K₁ := K ∪ L') (K₂ := C) (A₁ := {z | z.im = 0}) (A₂ := {z | z.re = 0})
    (fun y hy hyL' => ⟨fun hy' => (hK y hy).1 (hy'.resolve_right hyL'),
      fun hy' => Or.inl ((hK y hy).2 hy')⟩)
    (fun y hy hyL' => ⟨fun hy' => (hLe y hy).1 (hL ▸ Or.inr hy'),
      fun hy' => (hL ▸ (hLe y hy).2 hy' : y ∈ L' ∪ C).resolve_left hyL'⟩)
  exact ⟨e', hxe', hx0'.trans hx0, hK', hC'⟩

/-- The boundary circle of a disc lies in the disc. -/
private theorem circle_subset_disc {B C : Set S} (hB : IsDisk B C) : C ⊆ B := by
  obtain ⟨f, -, rfl, rfl⟩ := hB
  exact image_subset_range _ _

variable [T2Space S] {N : Set S → StateModule M}

/-- A removable loop of one of two transverse diagrams, crossed by the other: if a state sum
takes the value `-2` on a loop that bounds a disc without marked points and is crossed by the
rest of the diagram, then `N (K ∪ L) = -2 N (K ∪ L')` when `L` is `L'` with a loop that bounds
a disc without marked points off `L'`. -/
theorem IsStateSum.union_loop_of
    (hloop : ∀ B C K₀ : Set S, IsDisk B C → B ∩ M = ∅ → IsClosed K₀ →
      (∀ x ∈ K₀ ∩ C, CrossesAt K₀ C x) → IsCurveDiagram M K₀ → IsCurveDiagram M (K₀ ∪ C) →
      N (K₀ ∪ C) = (-2 : ℤ) • N K₀)
    {K L L' : Set S} (hK : IsCurveDiagram M K) (hL' : IsCurveDiagram M L')
    (hKL : Transverse M K L) (hu : IsCurveDiagram M (K ∪ L)) (h : IsLoopRemoval M L L' ∅) :
    N (K ∪ L) = (-2 : ℤ) • N (K ∪ L') := by
  have hd₀ : IsCurveDiagram M (K ∪ L') := hu.union_of_isLoopRemoval hK hL' h
  obtain ⟨B, C, hB, hL, hBL', hBM, -⟩ := h
  have hL'c : IsClosed L' := hL'.isCompact.isClosed
  have hKLC : K ∪ L = K ∪ L' ∪ C := by rw [hL, union_assoc]
  rw [hKLC] at hu ⊢
  refine hloop B C (K ∪ L') hB hBM (hK.isCompact.isClosed.union hL'c) (fun x hx => ?_) hd₀ hu
  have hxB : x ∈ B := circle_subset_disc hB hx.2
  have hxL' : x ∉ L' := fun hxL' => (eq_empty_iff_forall_notMem.1 hBL') x ⟨hxB, hxL'⟩
  exact crossesAt_union_of_transverse hKL hL hL'c (hx.1.resolve_right hxL') hx.2 hxL'
    fun hxM => (eq_empty_iff_forall_notMem.1 hBM) x ⟨hxB, hxM⟩

/-- A loop of one of two transverse diagrams around a marked point, crossed by the other (which
may end at the marked point): if a state sum takes the value `2` on a loop that bounds a disc
with one marked point, off the loop, and is crossed by the rest of the diagram, then
`N (K ∪ L) = 2 N (K ∪ L')` when `L` is `L'` with a loop that bounds a disc off `L'` with the
single marked point `p`. -/
theorem IsStateSum.union_puncture_of
    (hpunc : ∀ (B C K₀ : Set S) (p : S), IsDisk B C → B ∩ M = {p} → p ∉ C → IsClosed K₀ →
      (∀ x ∈ K₀ ∩ C, CrossesAt K₀ C x) → IsCurveDiagram M K₀ → IsCurveDiagram M (K₀ ∪ C) →
      N (K₀ ∪ C) = (2 : ℤ) • N K₀)
    {K L L' : Set S} {p : S} (hK : IsCurveDiagram M K) (hL' : IsCurveDiagram M L')
    (hKL : Transverse M K L) (hu : IsCurveDiagram M (K ∪ L)) (h : IsLoopRemoval M L L' {p}) :
    N (K ∪ L) = (2 : ℤ) • N (K ∪ L') := by
  have hd₀ : IsCurveDiagram M (K ∪ L') := hu.union_of_isLoopRemoval hK hL' h
  obtain ⟨B, C, hB, hL, hBL', hBM, hpC⟩ := h
  have hL'c : IsClosed L' := hL'.isCompact.isClosed
  have hp : p ∉ C := fun hp => (eq_empty_iff_forall_notMem.1 hpC) p ⟨rfl, hp⟩
  have hKLC : K ∪ L = K ∪ L' ∪ C := by rw [hL, union_assoc]
  rw [hKLC] at hu ⊢
  refine hpunc B C (K ∪ L') p hB hBM hp (hK.isCompact.isClosed.union hL'c) (fun x hx => ?_)
    hd₀ hu
  have hxB : x ∈ B := circle_subset_disc hB hx.2
  have hxL' : x ∉ L' := fun hxL' => (eq_empty_iff_forall_notMem.1 hBL') x ⟨hxB, hxL'⟩
  refine crossesAt_union_of_transverse hKL hL hL'c (hx.1.resolve_right hxL') hx.2 hxL'
    fun hxM => hp ?_
  have hxp : x ∈ ({p} : Set S) := hBM ▸ ⟨hxB, hxM⟩
  exact mem_singleton_iff.1 hxp ▸ hx.2

/-- A monogon of one of two transverse diagrams, entered by the other: if a state sum vanishes
on a diagram with a loop through a marked point `p` that bounds a disc whose only marked point
is `p` and is crossed off `p` by the rest of the diagram, then `N (K ∪ L) = 0` when `L` has a
monogon. -/
theorem IsStateSum.union_monogon_of
    (hmono : ∀ (B C K₀ : Set S) (p : S), IsDisk B C → B ∩ M = {p} → p ∈ C → IsClosed K₀ →
      (∀ x ∈ K₀ ∩ C, x ≠ p → CrossesAt K₀ C x) → IsCurveDiagram M (K₀ ∪ C) →
      N (K₀ ∪ C) = 0)
    {K L : Set S} (hK : IsCurveDiagram M K) (hKL : Transverse M K L)
    (hu : IsCurveDiagram M (K ∪ L)) (h : HasMonogon M L) : N (K ∪ L) = 0 := by
  obtain ⟨B, C, K', p, hB, hK'c, hL, hBK', hBM, hp⟩ := h
  have hKLC : K ∪ L = K ∪ K' ∪ C := by rw [hL, union_assoc]
  rw [hKLC] at hu ⊢
  refine hmono B C (K ∪ K') p hB hBM hp (hK.isCompact.isClosed.union hK'c)
    (fun x hx hxp => ?_) hu
  have hxB : x ∈ B := circle_subset_disc hB hx.2
  have hxK' : x ∉ K' := fun hxK' => hxp (mem_singleton_iff.1 (hBK' ⟨hxB, hxK'⟩))
  refine crossesAt_union_of_transverse hKL hL hK'c (hx.1.resolve_right hxK') hx.2 hxK'
    fun hxM => hxp ?_
  have hxp' : x ∈ ({p} : Set S) := hBM ▸ ⟨hxB, hxM⟩
  exact mem_singleton_iff.1 hxp'

end MarkedSurface
