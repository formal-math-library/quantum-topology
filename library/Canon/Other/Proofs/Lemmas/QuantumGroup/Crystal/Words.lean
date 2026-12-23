import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Base
import Mathlib.Data.List.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Multiset.Fintype
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Words of a given weight

There are finitely many words of a given weight, and `f̃ i` carries the lattice of the words of
weight `ν` to that of weight `ν + α_i`.
-/

noncomputable section

namespace Canon

variable {I : Type*}

namespace NegativeHalf

lemma wordWeight_eq_toFinsupp [DecidableEq I] (w : List I) :
    wordWeight w = Multiset.toFinsupp (w : Multiset I) := by
  induction w with
  | nil => rw [wordWeight_nil, Multiset.coe_nil, map_zero]
  | cons i w ih =>
    rw [wordWeight_cons, ih, ← Multiset.cons_coe, ← Multiset.singleton_add, map_add,
      Multiset.toFinsupp_singleton]

lemma finite_words (ν : I →₀ ℕ) : {w : List I | wordWeight w = ν}.Finite := by
  classical
  refine Set.Finite.subset (s := {w : List I | (w : Multiset I) = Finsupp.toMultiset ν}) ?_
    fun w hw => ?_
  · obtain ⟨l, hl⟩ := Quotient.exists_rep (Finsupp.toMultiset ν)
    refine Set.Finite.subset l.permutations.toFinset.finite_toSet fun w hw => ?_
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_permutations]
    exact Quotient.exact (hw.trans hl.symm)
  · simp only [Set.mem_ofPred_eq] at hw ⊢
    rw [← hw, wordWeight_eq_toFinsupp, Multiset.toFinsupp_toMultiset]

variable (D : CartanDatum I)

lemma fg_latticePart (ν : I →₀ ℕ) : (latticePart D ν).FG := by
  rw [latticePart, show {x | ∃ w : List I, wordWeight w = ν ∧ wordVector D w = x} =
    wordVector D '' {w | wordWeight w = ν} from rfl]
  exact Submodule.fg_span ((finite_words ν).image _)

lemma wordVector_mem_latticePart (w : List I) :
    wordVector D w ∈ latticePart D (wordWeight w) :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

lemma kashiwaraF_mem_latticePart (i : I) {ν : I →₀ ℕ} {x : NegativeHalf D}
    (hx : x ∈ latticePart D ν) :
    kashiwaraF D i x ∈ latticePart D (Finsupp.single i 1 + ν) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    exact Submodule.subset_span ⟨i :: w, wordWeight_cons i w, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ c ha

lemma kashiwaraF_mem_qMul (i : I) {ν : I →₀ ℕ} {x : NegativeHalf D}
    (hx : x ∈ CrystalLattice.qMul (latticePart D ν)) :
    kashiwaraF D i x ∈ CrystalLattice.qMul (latticePart D (Finsupp.single i 1 + ν)) := by
  rw [CrystalLattice.mem_qMul, ← map_smul]
  exact kashiwaraF_mem_latticePart D i hx

end NegativeHalf

namespace QuantumGroup

variable (D : CartanDatum I) (n : I → ℕ)

lemma fg_latticePart (ν : I →₀ ℕ) : (latticePart D n ν).FG := by
  rw [latticePart, show {x | ∃ w : List I, NegativeHalf.wordWeight w = ν ∧ wordVector D n w = x} =
    wordVector D n '' {w | NegativeHalf.wordWeight w = ν} from rfl]
  exact Submodule.fg_span ((NegativeHalf.finite_words ν).image _)

lemma wordVector_mem_latticePart (w : List I) :
    wordVector D n w ∈ latticePart D n (NegativeHalf.wordWeight w) :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

lemma kashiwaraF_mem_latticePart (i : I) {ν : I →₀ ℕ} {x : HighestWeightModule D n}
    (hx : x ∈ latticePart D n ν) :
    (highestWeightModule_isIntegrable D n).kashiwaraF i x ∈
      latticePart D n (Finsupp.single i 1 + ν) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    exact Submodule.subset_span ⟨i :: w, NegativeHalf.wordWeight_cons i w, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ c ha

lemma kashiwaraF_mem_qMul (i : I) {ν : I →₀ ℕ} {x : HighestWeightModule D n}
    (hx : x ∈ CrystalLattice.qMul (latticePart D n ν)) :
    (highestWeightModule_isIntegrable D n).kashiwaraF i x ∈
      CrystalLattice.qMul (latticePart D n (Finsupp.single i 1 + ν)) := by
  rw [CrystalLattice.mem_qMul, ← map_smul]
  exact kashiwaraF_mem_latticePart D n i hx

end QuantumGroup

end Canon

end
