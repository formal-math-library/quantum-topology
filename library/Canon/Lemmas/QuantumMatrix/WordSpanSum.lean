/-
Words of all residues span the quantum special linear group.
-/
import Canon.Lemmas.QuantumMatrix.OqMGrading
import Canon.Lemmas.QuantumMatrix.OqSLCoeff

/-!
# Words of all residues span the quantum special linear group

Multiplying by the quantum determinant raises the length of words by `n`; so every element of the
coordinate ring is a sum of elements of one length for each residue
(`QuantumGroup.OqSL.exists_eq_sum_wordSpan`).
-/

universe u

open HeckeAlgebraB.TensorRep (bas op posL posR hom_ext_bas)

namespace QuantumGroup

namespace OqSL

open OqM

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ}

/-- Multiplying by the quantum determinant raises the length by `n`. -/
theorem wordSpan_le_add (m : ℕ) : wordSpan k q n m ≤ wordSpan k q n (m + n) := by
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨det k q n * a, ?_, by simp [toOqSL_det]⟩
  rw [add_comm m n]
  exact mul_mem_degree det_mem_degree ha

/-- The spans for the lengths of one residue increase. -/
theorem monotone_wordSpan_add_mul (r : ℕ) : Monotone fun s => wordSpan k q n (r + n * s) :=
  monotone_nat_of_le_succ fun s => by
    simpa [mul_add, add_assoc] using wordSpan_le_add (q := q) (r + n * s)

/-- Every element is a sum of elements of the spans for one length of each residue. -/
theorem exists_eq_sum_wordSpan (hn : 0 < n) (a : (OqSL k q n).1) :
    ∃ s, ∃ b : Fin n → OqM k q n, (∀ r : Fin n, b r ∈ degree k q n ((r : ℕ) + n * s)) ∧
      a = ∑ r, toOqSL (b r) := by
  have ha : a ∈ ⨆ m, wordSpan k q n m := by rw [iSup_wordSpan]; trivial
  induction ha using Submodule.iSup_induction' with
  | mem m x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    refine ⟨m / n, fun r => if (r : ℕ) = m % n then c else 0, fun r => ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · rw [h, Nat.mod_add_div]
        exact hc
      · exact zero_mem _
    · rw [Finset.sum_eq_single ⟨m % n, Nat.mod_lt m hn⟩ _ (by simp)]
      · simp
      · intro r _ hr
        dsimp only
        rw [if_neg fun h => hr (Fin.ext h), map_zero]
  | zero => exact ⟨0, fun _ => 0, fun _ => zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, b, hb, rfl⟩ := hx
    obtain ⟨t, c, hc, rfl⟩ := hy
    have hup : ∀ r : Fin n, ∃ d ∈ degree k q n ((r : ℕ) + n * max s t),
        toOqSL d = toOqSL (b r) + toOqSL (c r) := fun r =>
      add_mem (monotone_wordSpan_add_mul (r : ℕ) (le_max_left s t) ⟨_, hb r, rfl⟩)
        (monotone_wordSpan_add_mul (r : ℕ) (le_max_right s t) ⟨_, hc r, rfl⟩)
    choose d hd he using hup
    exact ⟨max s t, d, hd, by simp [he, Finset.sum_add_distrib]⟩

end OqSL

end QuantumGroup
