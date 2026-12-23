import Canon.Lemmas.FurtherProofs.BlobAction.AddedEntries

/-!
# Signed tuples with different entries

## Main results

* `PLBlob.SignedTuples.gen_eq_zero_of_entries_ne`: tuples with different entries are independent.
-/

universe u v w

open CategoryTheory Opposite Function
open FurtherProofs.BlobAction (entries_reorder)

namespace PLBlob.SignedTuples

variable {k : Type w} [CommRing k] {β : Type v} {V : (Finset β)ᵒᵖ ⥤ ModuleCat.{u} k} {m : ℕ}

/-- The classes of tuples with different entries are independent. -/
theorem gen_eq_zero_of_entries_ne {B B' : Fin m ↪ β} (h : entries B ≠ entries B') {S S' : Finset β}
    {hS : entries B ⊆ S} {hS' : entries B' ⊆ S'} {x : V.obj (op S)} {y : V.obj (op S')}
    (e : gen V B hS x = gen V B' hS' y) : gen V B hS x = 0 := by
  classical
  -- the part of a chain with given entries
  let f : Chains V m →ₗ[k] Chains V m :=
    lift (fun A => if entries A = entries B then gen V A subset_rfl else 0) fun A σ x => by
      simp only [entries_reorder]
      split_ifs
      · rw [gen_res, ← gen_reorder V A σ subset_rfl x]
      · simp
  have h₁ := (lift_gen (V := V) _ _ B hS x : f _ = _)
  have h₂ := (lift_gen (V := V) _ _ B' hS' y : f _ = _)
  rw [if_pos rfl, gen_res] at h₁
  rw [if_neg h.symm] at h₂
  rw [← h₁, e, h₂, LinearMap.zero_apply]

end PLBlob.SignedTuples
