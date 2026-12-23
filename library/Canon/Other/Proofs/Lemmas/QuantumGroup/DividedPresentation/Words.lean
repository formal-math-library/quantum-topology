import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Enveloping
import Mathlib.Algebra.BigOperators.Fin

/-!
# One word for each weight

Padding with zero exponents puts all monomials in divided powers of a given weight on one word in
the colours.

## Main statements

* `Canon.DividedPresentation.exists_word_weightPiece_le`: the word.
-/

noncomputable section

open Finset

namespace Canon

variable {I : Type*} {C : GeneralizedCartanMatrix I} {R : Type*} [CommRing R]

namespace DividedPresentation

/-- A monomial of a family may be written on the concatenated word of the family. -/
private lemma exists_padded {v : List (I × ℕ)} {L : List (List (I × ℕ))} (h : v ∈ L) :
    ∃ u : List (I × ℕ), u.map Prod.fst = (L.map (List.map Prod.fst)).flatten ∧
      (u.map fun p => (x p.1 p.2 : DividedPresentation C R)).prod =
        (v.map fun p => x p.1 p.2).prod ∧
      (u.map fun p => Finsupp.single p.1 p.2).sum =
        (v.map fun p => Finsupp.single p.1 p.2).sum := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  let pad : List (List (I × ℕ)) → List (I × ℕ) := fun M =>
    ((M.map (List.map Prod.fst)).flatten).map (·, 0)
  have hpad : ∀ M, ((pad M).map fun p => (x p.1 p.2 : DividedPresentation C R)).prod = 1 ∧
      ((pad M).map fun p => Finsupp.single p.1 p.2).sum = 0 := fun M => by
    simp [pad, Function.comp_def, isDividedFamily_x.zero]
  refine ⟨pad s ++ (v ++ pad t), ?_, ?_, ?_⟩
  · simp [pad, Function.comp_def]
  · simp [hpad]
  · simp [hpad]

/-- For each weight there is a word whose monomials span the weight piece. -/
theorem exists_word_weightPiece_le (ν : I →₀ ℕ) : ∃ (n : ℕ) (w : Fin n → I),
    weightPiece C R ν ≤ Submodule.span R
      ((fun b : Fin n →₀ ℕ => (List.ofFn fun k => x (w k) (b k)).prod) ''
        {b | ∑ k, Finsupp.single (w k) (b k) = ν}) := by
  classical
  let L := (finite_setOf_letters ν).toFinset.toList
  let c := (L.map (List.map Prod.fst)).flatten
  refine ⟨c.length, c.get, ?_⟩
  rw [weightPiece_eq_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨u, hu, hprod, hsum⟩ := exists_padded (C := C) (R := R)
    (mem_toList.2 ((finite_setOf_letters ν).mem_toFinset.2 hv) : v ∈ L)
  have hlen : u.length = c.length := by rw [← List.length_map (f := Prod.fst), hu]
  let b : Fin c.length →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => (u.get (k.cast hlen.symm)).2
  have hofFn : u = List.ofFn fun k : Fin c.length => (c.get k, b k) := by
    refine List.ext_getElem (by simp [hlen]) fun k h1 h2 => ?_
    have hfst : (u[k]).1 = c.get ⟨k, hlen ▸ h1⟩ := by
      rw [← List.getElem_map Prod.fst (h := by simpa using h1)]
      exact List.getElem_of_eq hu _
    rw [List.getElem_ofFn]
    exact Prod.ext hfst (by simp [b])
  refine Submodule.subset_span ⟨b, ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, ← hv.2, ← hsum, hofFn, List.map_ofFn, List.sum_ofFn]
    rfl
  · show _ = (v.map fun p => (x p.1 p.2 : DividedPresentation C R)).prod
    rw [← hprod, hofFn, List.map_ofFn]
    rfl

end DividedPresentation

end Canon

end
