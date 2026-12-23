/-
The class of a finite union of curve diagrams that meet only in marked points.
-/
import Canon.Lemmas.MarkedSurface.Parallel.Fan
import Canon.Lemmas.MarkedSurface.SkeinBasic

/-!
# The class of a union of diagrams that meet only in marked points

On a marked surface `(S, M)` with finitely many marked points, two diagrams that meet only in
marked points are transverse: their common points are finitely many, hence isolated.  Their
union is a curve diagram (`MarkedSurface.IsCurveDiagram.union_of_inter_subset`), so its class in
the skein algebra is the product of their classes, and the same holds for finitely many diagrams.

## Main statements

* `MarkedSurface.transverse_of_inter_subset`: diagrams that meet only in marked points are
  transverse.
* `MarkedSurface.isCurveDiagram_biUnion`: a finite union of curve diagrams that meet pairwise
  only in marked points is a curve diagram.
* `MarkedSurface.mk_biUnion_eq_prod`: its class is the product of the classes.
-/

open Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T1Space S] {M : Set S}

/-- Two subsets that meet only in marked points are transverse when the marked points are
finitely many: there is no common unmarked point, and the common points form a finite set, in
which every point is isolated. -/
theorem transverse_of_inter_subset (hM : M.Finite) {K L : Set S} (h : K ∩ L ⊆ M) :
    Transverse M K L := by
  refine ⟨fun p hp hpM => absurd (h hp) hpM, fun p hp _ => ?_⟩
  have hfin : ((K ∩ L) \ {p}).Finite := (hM.subset h).subset Set.sdiff_subset
  refine ⟨((K ∩ L) \ {p})ᶜ, hfin.isClosed.isOpen_compl.mem_nhds (fun hq => hq.2 rfl), ?_⟩
  ext q
  constructor
  · rintro ⟨hq, hq'⟩
    by_contra hne
    exact hq' ⟨hq, hne⟩
  · rintro rfl
    exact ⟨hp, fun hq => hq.2 rfl⟩

variable [T2Space S] {ι : Type*} {Q : ι → Set S}

omit [T1Space S] in
/-- A finite union of curve diagrams that meet pairwise only in marked points is a curve
diagram. -/
theorem isCurveDiagram_biUnion (s : Finset ι) (hQ : ∀ a ∈ s, IsCurveDiagram M (Q a))
    (hd : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Q a ∩ Q b ⊆ M) : IsCurveDiagram M (⋃ a ∈ s, Q a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCurveDiagram_empty M
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    refine (hQ a (Finset.mem_insert_self a s)).union_of_inter_subset
      (ih (fun b hb => hQ b (Finset.mem_insert_of_mem hb))
        (fun b hb c hc => hd b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc))) ?_
    rintro p ⟨hpa, hp⟩
    obtain ⟨b, hb, hpb⟩ := Set.mem_iUnion₂.1 hp
    exact hd a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
      (fun hab => ha (hab ▸ hb)) ⟨hpa, hpb⟩

/-- The class of a finite union of curve diagrams that meet pairwise only in marked points is the
product of their classes. -/
theorem mk_biUnion_eq_prod (hM : M.Finite)
    (s : Finset ι) (hQ : ∀ a ∈ s, IsCurveDiagram M (Q a))
    (hd : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Q a ∩ Q b ⊆ M) :
    SkeinAlgebra.mk M (⋃ a ∈ s, Q a) = ∏ a ∈ s, SkeinAlgebra.mk M (Q a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SkeinAlgebra.mk_empty M
  | insert a s ha ih =>
    have hQs : ∀ b ∈ s, IsCurveDiagram M (Q b) := fun b hb => hQ b (Finset.mem_insert_of_mem hb)
    have hds : ∀ b ∈ s, ∀ c ∈ s, b ≠ c → Q b ∩ Q c ⊆ M := fun b hb c hc =>
      hd b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc)
    have hK := isCurveDiagram_biUnion s hQs hds
    have hsub : Q a ∩ ⋃ b ∈ s, Q b ⊆ M := by
      rintro p ⟨hpa, hp⟩
      obtain ⟨b, hb, hpb⟩ := Set.mem_iUnion₂.1 hp
      exact hd a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun hab => ha (hab ▸ hb)) ⟨hpa, hpb⟩
    have ha' := hQ a (Finset.mem_insert_self a s)
    rw [Finset.set_biUnion_insert, Finset.prod_insert ha, ← ih hQs hds]
    exact SkeinAlgebra.mk_union_of_transverse ha' hK (ha'.union_of_inter_subset hK hsub)
      (transverse_of_inter_subset hM hsub)

end MarkedSurface
