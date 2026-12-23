/-
The diagram of parallel copies of an integer lamination is irreducible, and its class is the
bangle.
-/
import Canon.MarkedSurface.Lamination
import Canon.Lemmas.MarkedSurface.Parallel.Basic
import Canon.Lemmas.MarkedSurface.Parallel.Irreducible
import Canon.Lemmas.MarkedSurface.Parallel.Product
import Canon.Lemmas.MarkedSurface.StateSum.Ring

/-!
# The diagram of parallel copies

Let `μ` be an integer lamination of a marked surface and `P` a family of parallel copies of its
curves (`MarkedSurface.IsCopies`).  The diagram of copies (`MarkedSurface.copiesDiagram`) is the
union of the copies `P C i` with `i < μ C`.  Each copy is ambient isotopic to its curve, so it
is an irreducible diagram with the class of the curve, and different copies meet at most in
marked points.  Hence

* the diagram of copies is irreducible, as a finite union of irreducible diagrams that meet
  only in marked points (`MarkedSurface.isIrreducible_iUnion`);
* its class is the product of the classes of the copies
  (`MarkedSurface.mk_biUnion_eq_prod`), which is the bangle `∏ C, ⟨C⟩ ^ μ C`.

Both facts rest on one statement of plane topology: the union of two curve diagrams that meet
only in marked points is a curve diagram
(`MarkedSurface.IsCurveDiagram.union_of_inter_subset`).

## Main statements

* `MarkedSurface.copiesDiagram_eq_biUnion_sigma`: the diagram of copies as a union over the
  finite set of the pairs `(C, i)` with `i < μ C`.
* `MarkedSurface.IsCopies.isIrreducible_and_bangle_eq`: the diagram of copies is irreducible
  and its class is the bangle.
-/

namespace MarkedSurface

variable {S : Type*}

/-- The diagram of parallel copies is the union of the copies `P C i` over the finite set of
the pairs `(C, i)` with `C` a curve of `μ` and `i < μ C`. -/
theorem copiesDiagram_eq_biUnion_sigma (μ : Set S →₀ ℕ) (P : Set S → ℕ → Set S) :
    copiesDiagram μ P =
      ⋃ a ∈ μ.support.sigma fun C => Finset.range (μ C), P a.1 a.2 := by
  ext x
  simp only [mem_copiesDiagram, Set.mem_iUnion, Finset.mem_sigma, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨C, hC, i, hi, hx⟩
    exact ⟨⟨C, i⟩, ⟨hC, hi⟩, hx⟩
  · rintro ⟨⟨C, i⟩, ⟨hC, hi⟩, hx⟩
    exact ⟨C, hC, i, hi, hx⟩

variable [TopologicalSpace S] [T2Space S] {M : Set S}

/-- **The diagram of parallel copies is irreducible and its class is the bangle**, on a
Hausdorff space with finitely many marked points.  A copy of a curve is ambient isotopic to the
curve, hence irreducible and of the same class; the copies that are counted are indexed by the
pairs `(C, i)` with `i < μ C`, and two of them meet only in marked points. -/
theorem IsCopies.isIrreducible_and_bangle_eq (hM : M.Finite) {μ : Set S →₀ ℕ}
    (hμ : IsIntegerLamination M μ) {P : Set S → ℕ → Set S} (hP : IsCopies M μ P) :
    IsIrreducible M (copiesDiagram μ P) ∧
      bangle M μ = SkeinAlgebra.mk M (copiesDiagram μ P) := by
  classical
  have hmem : ∀ a ∈ μ.support.sigma fun C => Finset.range (μ C), a.1 ∈ μ.support :=
    fun a ha => (Finset.mem_sigma.1 ha).1
  have hirrQ : ∀ a ∈ μ.support.sigma fun C => Finset.range (μ C),
      IsIrreducible M (P a.1 a.2) := fun a ha =>
    (hP.ambientIsotopic (hmem a ha) a.2).isIrreducible (hμ.1 a.1 (hmem a ha)).1
  have hd : ∀ a ∈ μ.support.sigma fun C => Finset.range (μ C),
      ∀ b ∈ μ.support.sigma fun C => Finset.range (μ C), a ≠ b →
        P a.1 a.2 ∩ P b.1 b.2 ⊆ M := by
    rintro ⟨C, i⟩ ha ⟨C', i'⟩ hb hab
    refine hP.inter_subset C (hmem _ ha) C' (hmem _ hb) i i' ?_
    by_contra hne
    rw [not_or, not_not, not_not] at hne
    exact hab (by rw [hne.1, hne.2])
  constructor
  · have e : copiesDiagram μ P =
        ⋃ a : ↥(μ.support.sigma fun C => Finset.range (μ C)), P a.1.1 a.1.2 := by
      rw [copiesDiagram_eq_biUnion_sigma]
      ext x
      simp only [Set.mem_iUnion, exists_prop, Subtype.exists]
    rw [e]
    exact isIrreducible_iUnion (fun a => hirrQ a.1 a.2)
      (fun a b hab => hd a.1 a.2 b.1 b.2 fun h => hab (Subtype.ext h))
  · rw [copiesDiagram_eq_biUnion_sigma,
      mk_biUnion_eq_prod hM _ (fun a ha => (hirrQ a ha).1) hd,
      Finset.prod_sigma, bangle, Finsupp.prod]
    refine Finset.prod_congr rfl fun C hC => ?_
    have hCd : IsCurveDiagram M C := (hμ.1 C hC).1.1
    rw [Finset.prod_congr rfl fun i _ =>
      (SkeinAlgebra.mk_eq_of_ambientIsotopic hCd
        ((hP.ambientIsotopic hC i).isCurveDiagram hCd) (hP.ambientIsotopic hC i)).symm,
      Finset.prod_const, Finset.card_range]

end MarkedSurface
