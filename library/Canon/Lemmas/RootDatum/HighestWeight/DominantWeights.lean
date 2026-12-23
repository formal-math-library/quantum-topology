/-
The dominant weights of a representation.
-/
import Canon.Lemmas.RootDatum.HighestWeight.Semisimple

/-!
# The dominant weights below a weight

If a dominant `ν` differs from a weight of a finite-dimensional representation by a sum of simple
roots, it is a weight too: the coroot of some simple root of the sum is positive on the larger
weight, so the lowering operator of this root does not vanish there.

## Main results

* `FurtherNotions.exists_rootSum_eq`: sums of simple roots are sums of lists.
* `FurtherNotions.wt_ne_bot_of_dominant`: the dominant weights.
-/

namespace FurtherNotions

open RootPairing RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base}

/-- The elements of the monoid of the simple roots are the sums of lists of simple roots. -/
theorem exists_rootSum_eq {β : X} (hβ : β ∈ AddSubmonoid.closure (P.root '' b.support)) :
    ∃ w, b.rootSum w = β := by
  induction hβ using AddSubmonoid.closure_induction with
  | mem α hα =>
    obtain ⟨i, hi, rfl⟩ := hα
    exact ⟨[⟨i, hi⟩], by simp⟩
  | zero => exact ⟨[], b.rootSum_nil⟩
  | add α β _ _ hα hβ =>
    obtain ⟨v, rfl⟩ := hα
    obtain ⟨w, rfl⟩ := hβ
    exact ⟨v ++ w, b.rootSum_append v w⟩

/-- **A dominant weight below a weight of a finite-dimensional representation is a weight.** -/
theorem wt_ne_bot_of_dominant [Fintype ι] [P.IsReduced] {k V : Type*} [Field k]
    [CharZero k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : WeightRep k b V)
    {β ν : X} (hν : ∀ i ∈ b.support, 0 ≤ P.coroot' i ν)
    (hβ : β ∈ AddSubmonoid.closure (P.root '' b.support)) (h : ρ.wt (ν + β) ≠ ⊥) :
    ρ.wt ν ≠ ⊥ := by
  classical
  obtain ⟨w, rfl⟩ := exists_rootSum_eq hβ
  clear hβ
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hw : w = []
    · simpa [hw] using h
    obtain ⟨i, hi⟩ := b.exists_pos_coroot'_rootSum hw
    -- the other simple roots are not positive on the coroot
    have hiw : i ∈ w := by
      by_contra hiw
      refine hi.not_ge ?_
      rw [rootSum, map_list_sum, List.map_map]
      refine (List.sum_le_card_nsmul _ 0 fun n hn => ?_).trans_eq (smul_zero _)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hn
      have := b.pairingIn_le_zero_of_ne (fun h => hiw ((Subtype.ext h : j = i) ▸ hj)) j.2 i.2
      simpa [← P.algebraMap_pairingIn ℤ] using this
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 h
    obtain ⟨m, hm⟩ := Int.eq_succ_of_zero_lt (a := P.coroot' i (ν + b.rootSum w))
      (by rw [map_add]; exact add_pos_of_nonneg_of_pos (hν i i.2) hi)
    obtain ⟨p, hp⟩ := ρ.exists_e_pow_eq_zero i x
    have hfx : ρ.f i x ≠ 0 := fun hf => hx0 <| ρ.eq_zero_of_f_pow_apply i hx hp hm <| by
      rw [pow_succ, Module.End.mul_apply, hf, map_zero]
    have hmem := ρ.f_mem i _ x hx
    have hsum : b.rootSum w = P.root i + b.rootSum (w.erase i) := by
      rw [← rootSum_cons]
      exact ((List.perm_cons_erase hiw).map _).sum_eq
    rw [hsum, ← add_sub_assoc', add_sub_cancel_left] at hmem
    have h1 := List.length_erase_of_mem hiw
    have h2 := List.length_pos_of_mem hiw
    exact ih _ (by omega) (w.erase i) ((Submodule.ne_bot_iff _).2 ⟨_, hmem, hfx⟩) rfl

end FurtherNotions
