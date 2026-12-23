import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Words
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Data.Finsupp.Interval

/-!
# The lattice of pure tensors of word vectors

In `V(λ) ⊗ f` the tensors of word vectors of total weight `η` span a lattice over `A₀`, which
contains the tensors of the lattices of the two weights.
-/

noncomputable section

open scoped TensorProduct

namespace Canon.QuantumGroup

open CrystalLattice

variable {I : Type*} (D : CartanDatum I) (n : I → ℕ)

/-- The span over `A₀` of the tensors of word vectors of total weight `η`. -/
def tensorLattice (η : I →₀ ℕ) :
    Submodule regularAtZero (HighestWeightModule D n ⊗[RatFunc ℚ] NegativeHalf D) :=
  Submodule.span regularAtZero {t | ∃ v w : List I,
    NegativeHalf.wordWeight v + NegativeHalf.wordWeight w = η ∧
      wordVector D n v ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D w = t}

lemma fg_tensorLattice (η : I →₀ ℕ) : (tensorLattice D n η).FG := by
  classical
  refine Submodule.fg_span (Set.Finite.subset (s :=
    (fun p : List I × List I => wordVector D n p.1 ⊗ₜ[RatFunc ℚ] NegativeHalf.wordVector D p.2) ''
      ((⋃ ν ∈ (Finset.Icc 0 η : Finset (I →₀ ℕ)), {w | NegativeHalf.wordWeight w = ν}) ×ˢ
        ⋃ ν ∈ (Finset.Icc 0 η : Finset (I →₀ ℕ)), {w | NegativeHalf.wordWeight w = ν})) ?_ ?_)
  · refine Set.Finite.image _ (Set.Finite.prod ?_ ?_) <;>
      exact Set.Finite.biUnion (Finset.finite_toSet _) fun ν _ => NegativeHalf.finite_words ν
  · rintro _ ⟨v, w, h, rfl⟩
    refine ⟨(v, w), ⟨?_, ?_⟩, rfl⟩ <;>
      simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq, exists_prop, exists_eq_right']
    · exact ⟨zero_le, h ▸ le_self_add⟩
    · exact ⟨zero_le, h ▸ le_add_self⟩

variable {D n}

lemma tmul_mem_tensorLattice {ν ν' η : I →₀ ℕ} (h : ν + ν' = η)
    {x : HighestWeightModule D n} (hx : x ∈ latticePart D n ν) {y : NegativeHalf D}
    (hy : y ∈ NegativeHalf.latticePart D ν') : x ⊗ₜ[RatFunc ℚ] y ∈ tensorLattice D n η := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl, rfl⟩ := hy
      exact Submodule.subset_span ⟨v, w, h, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [TensorProduct.tmul_add]; exact add_mem ha hb
    | smul c a _ ha =>
      rw [TensorProduct.tmul_smul]
      exact Submodule.smul_mem _ c ha
  | zero => simp
  | add a b _ _ ha hb => rw [TensorProduct.add_tmul]; exact add_mem ha hb
  | smul c a _ ha =>
    rw [← TensorProduct.smul_tmul']
    exact Submodule.smul_mem _ c ha

lemma tmul_mem_qMul_tensorLattice_left {ν ν' η : I →₀ ℕ} (h : ν + ν' = η)
    {x : HighestWeightModule D n} (hx : x ∈ qMul (latticePart D n ν)) {y : NegativeHalf D}
    (hy : y ∈ NegativeHalf.latticePart D ν') :
    x ⊗ₜ[RatFunc ℚ] y ∈ qMul (tensorLattice D n η) := by
  rw [mem_qMul, TensorProduct.smul_tmul']
  exact tmul_mem_tensorLattice h hx hy

lemma tmul_mem_qMul_tensorLattice_right {ν ν' η : I →₀ ℕ} (h : ν + ν' = η)
    {x : HighestWeightModule D n} (hx : x ∈ latticePart D n ν) {y : NegativeHalf D}
    (hy : y ∈ qMul (NegativeHalf.latticePart D ν')) :
    x ⊗ₜ[RatFunc ℚ] y ∈ qMul (tensorLattice D n η) := by
  rw [mem_qMul, ← TensorProduct.tmul_smul]
  exact tmul_mem_tensorLattice h hx hy

/-- Tensors of congruent vectors are congruent. -/
lemma tmul_sub_tmul_mem_qMul {ν ν' η : I →₀ ℕ} (h : ν + ν' = η)
    {x x' : HighestWeightModule D n} {y y' : NegativeHalf D}
    (hx : x - x' ∈ qMul (latticePart D n ν)) (hx' : x' ∈ latticePart D n ν)
    (hy : y - y' ∈ qMul (NegativeHalf.latticePart D ν'))
    (hy₀ : y ∈ NegativeHalf.latticePart D ν') :
    x ⊗ₜ[RatFunc ℚ] y - x' ⊗ₜ[RatFunc ℚ] y' ∈ qMul (tensorLattice D n η) := by
  have e : x ⊗ₜ[RatFunc ℚ] y - x' ⊗ₜ[RatFunc ℚ] y' =
      (x - x') ⊗ₜ[RatFunc ℚ] y + x' ⊗ₜ[RatFunc ℚ] (y - y') := by
    rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel
  rw [e]
  exact add_mem (tmul_mem_qMul_tensorLattice_left h hx hy₀)
    (tmul_mem_qMul_tensorLattice_right h hx' hy)

end Canon.QuantumGroup

end
