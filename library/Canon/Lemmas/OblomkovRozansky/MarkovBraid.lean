import Canon.Lemmas.Braid.Garside

/-!
# The braids of the Markov step

The Markov step of Oblomkov and Rozansky is proved for a braid on the last strands followed by a
crossing of the first two.  Conjugation by the half twist numbers the strands backwards, so it
turns a braid on the first strands followed by a crossing of the last two into one of that shape.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.Markov.mk_reversedWord`: numbering the strands backwards is conjugation by
  the half twist.
* `OblomkovRozansky.Markov.exists_conj_stabilised`: the stabilised braid is conjugate to the
  reversed braid on the last strands followed by the first crossing.
-/

namespace OblomkovRozansky.Markov

open Braid

variable {n : ℕ}

/-- The word with the strands numbered backwards. -/
def reversedWord (w : List (Fin (n - 1) × Bool)) : List (Fin (n - 1) × Bool) :=
  w.map fun a => (a.1.rev, a.2)

/-- The word moved to the last `n` of `n + 1` strands. -/
def lastStrandsWord (w : List (Fin (n - 1) × Bool)) : List (Fin n × Bool) :=
  w.map fun a => (⟨a.1.val + 1, by omega⟩, a.2)

/-- **Numbering the strands backwards is conjugation by the half twist.** -/
theorem mk_reversedWord (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk n (FreeGroup.mk (reversedWord w)) =
      garside n * BraidGroup.mk n (FreeGroup.mk w) * (garside n)⁻¹ := by
  rw [← MulAut.conj_apply, BraidGroup.mk_eq_lift, FreeGroup.lift_mk, FreeGroup.lift_mk,
    map_list_prod, reversedWord, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  have h : MulAut.conj (garside n) (BraidGroup.σ a.1) = BraidGroup.σ a.1.rev := by
    rw [MulAut.conj_apply, garside_mul_σ, mul_inv_cancel_right]
  obtain ⟨i, b⟩ := a
  cases b
  · simp only [Function.comp_apply, cond_false, map_inv, h]
  · simp only [Function.comp_apply, cond_true, h]

/-- Reversing the strands of the stabilised word puts the word on the last strands and the new
crossing on the first two. -/
theorem reversedWord_stabilised (hn : 1 ≤ n) (w : List (Fin (n - 1) × Bool)) (s : Bool) :
    reversedWord (n := n + 1)
        (w.map (fun a => ((⟨a.1, by omega⟩ : Fin n), a.2)) ++ [(⟨n - 1, by omega⟩, s)]) =
      lastStrandsWord (reversedWord w) ++ [(⟨0, by omega⟩, s)] := by
  simp only [reversedWord, lastStrandsWord, List.map_append, List.map_map, List.map_cons,
    List.map_nil]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun a _ => ?_) ?_
  · simp only [Function.comp_apply, Prod.mk.injEq, and_true]
    ext
    have := a.1.isLt
    simp only [Fin.val_rev]
    omega
  · simp only [List.cons.injEq, Prod.mk.injEq, and_true]
    ext
    simp only [Fin.val_rev]
    omega

/-- **The stabilised braid is conjugate to the reversed braid on the last strands followed by the
first crossing**, and the braid to the reversed one. -/
theorem exists_conj_stabilised (hn : 1 ≤ n) (w : List (Fin (n - 1) × Bool)) (s : Bool) :
    (∃ γ : BraidGroup n, BraidGroup.mk n (FreeGroup.mk (reversedWord w)) =
        γ * BraidGroup.mk n (FreeGroup.mk w) * γ⁻¹) ∧
      ∃ γ : BraidGroup (n + 1),
        BraidGroup.mk (n + 1) (FreeGroup.mk (lastStrandsWord (reversedWord w) ++
            [(⟨0, by omega⟩, s)])) =
          γ * BraidGroup.mk (n + 1) (FreeGroup.mk (w.map (fun a => ((⟨a.1, by omega⟩ : Fin n), a.2))
            ++ [(⟨n - 1, by omega⟩, s)])) * γ⁻¹ :=
  ⟨⟨garside n, mk_reversedWord w⟩,
    ⟨garside (n + 1), by
      rw [← reversedWord_stabilised hn w s]
      exact mk_reversedWord (n := n + 1) _⟩⟩

end OblomkovRozansky.Markov
