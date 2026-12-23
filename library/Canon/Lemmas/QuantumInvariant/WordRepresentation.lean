/-
Representations of the braid groups given by the operators of braid words.
-/
import Canon.Lemmas.QuantumInvariant.MarkovTrace

/-!
# Representations of the braid groups and the operators of words

A representation of a braid group by invertible matrices on a tensor power, in which every
generator acts on its two slots by one matrix, is given by the operators
`QuantumInvariant.IsLinkValue.wordOp` of the words: the braid of the reversed word acts by the
operator of the word, in which the first letter acts first.
-/

namespace QuantumInvariant

open IsLinkValue Braid.BraidGroup

/-- A representation of a braid group in which every generator acts by an invertible matrix on its
two slots sends the braid of the reverse of a word to the operator of the word. -/
theorem val_mk_reverse_eq_wordOp {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (Ψ : Braid.BraidGroup n →* (Matrix (Fin n → ι) (Fin n → ι) K)ˣ)
    {c : Matrix (ι × ι) (ι × ι) K} (hc : IsUnit c) (hΨ : ∀ i, (Ψ (σ i)).val = siteOp i c)
    (w : List (Fin (n - 1) × Bool)) :
    (Ψ (Braid.BraidGroup.mk n (FreeGroup.mk w.reverse))).val = wordOp c w := by
  have hi : ∀ i, ((Ψ (σ i))⁻¹).val = siteOp i c⁻¹ := fun i => by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hΨ, ← siteOp_mul, Matrix.mul_nonsing_inv c ((Matrix.isUnit_iff_isUnit_det c).1 hc),
      siteOp_one]
  induction w with
  | nil =>
    rw [List.reverse_nil, show FreeGroup.mk ([] : List (Fin (n - 1) × Bool)) = 1 from rfl,
      map_one, map_one, Units.val_one]
    rfl
  | cons l w ih =>
    rw [List.reverse_cons, ← FreeGroup.mul_mk, map_mul, map_mul, Units.val_mul, ih]
    change _ = wordOp c w * siteOp l.1 (if l.2 then c else c⁻¹)
    congr 1
    obtain ⟨i, b⟩ := l
    cases b
    · rw [show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv, map_inv,
        Braid.BraidGroup.mk_of, hi]
      rfl
    · rw [show FreeGroup.mk [(i, true)] = FreeGroup.of i from rfl, Braid.BraidGroup.mk_of, hΨ]
      rfl

end QuantumInvariant
