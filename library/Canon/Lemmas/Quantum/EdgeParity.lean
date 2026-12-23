import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

/-!
# A triangle has an even number of edges at each vertex

In a family `E` of two-element sets (the edges of a simplicial complex) that contains all the
two-element subsets of a three-element set `f` (a triangle of the complex), the edges that lie in
`f` and contain a given vertex `v` are the two edges of `f` at `v` when `v` is a vertex of `f`,
and there is none otherwise. Modulo 2 the number of these edges vanishes; this is why the star
operators and the plaquette operators of the toric code commute.

## Main results

* `Quantum.filter_subset_mem_eq`: the edges in `f` that contain `v`.
* `Quantum.card_filter_subset_mem`: their number is `2` or `0`.
* `Quantum.sum_ite_subset_mul_ite_mem`: the sum modulo 2 over the edges vanishes.
-/

namespace Quantum

variable {V : Type*} [DecidableEq V]

/-- The two-element sets of the family `E` that lie in `f` and contain `v` are the sets `{v, w}`
for the other elements `w` of `f`, when `E` consists of two-element sets and contains all the
two-element subsets of `f`; there is none when `v` is not in `f`. -/
theorem filter_subset_mem_eq (E : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = 2) (f : Finset V)
    (hfE : ∀ e : Finset V, e ⊆ f → e.card = 2 → e ∈ E) (v : V) :
    E.filter (fun e => e ⊆ f ∧ v ∈ e) =
      if v ∈ f then (f.erase v).image (fun w => ({v, w} : Finset V)) else ∅ := by
  ext e
  by_cases hv : v ∈ f
  · rw [if_pos hv]
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨heE, hef, hve⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hE e heE)
      rcases Finset.mem_insert.mp hve with rfl | h
      · exact ⟨y, ⟨hxy.symm, hef (by simp)⟩, rfl⟩
      · rw [Finset.mem_singleton] at h
        subst h
        exact ⟨x, ⟨hxy, hef (by simp)⟩, Finset.pair_comm _ _⟩
    · rintro ⟨w, ⟨hwv, hwf⟩, rfl⟩
      have hsub : ({v, w} : Finset V) ⊆ f := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hv
        · rw [Finset.mem_singleton.mp hz]
          exact hwf
      exact ⟨hfE _ hsub (Finset.card_pair (Ne.symm hwv)), hsub, by simp⟩
  · rw [if_neg hv]
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    exact fun _ hef hve => hv (hef hve)

/-- A triangle `f` has two edges at each of its vertices and none at the other vertices: the
number of the sets of `E` that lie in the three-element set `f` and contain `v` is `2` when `v`
is in `f`, and `0` otherwise. -/
theorem card_filter_subset_mem (E : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = 2) (f : Finset V)
    (hf : f.card = 3) (hfE : ∀ e : Finset V, e ⊆ f → e.card = 2 → e ∈ E) (v : V) :
    (E.filter (fun e => e ⊆ f ∧ v ∈ e)).card = if v ∈ f then 2 else 0 := by
  rw [filter_subset_mem_eq E hE f hfE v]
  by_cases hv : v ∈ f
  · rw [if_pos hv, if_pos hv, Finset.card_image_of_injOn, Finset.card_erase_of_mem hv, hf]
    intro w hw w' hw' h
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hmem : w ∈ ({v, w'} : Finset V) := by
      have h' : ({v, w} : Finset V) = {v, w'} := h
      rw [← h']
      simp
    rcases Finset.mem_insert.mp hmem with h1 | h1
    · exact absurd h1 hwv
    · exact Finset.mem_singleton.mp h1
  · rw [if_neg hv, if_neg hv, Finset.card_empty]

/-- Modulo 2, the number of the edges of a triangle `f` at a vertex `v` vanishes: the sum over
the family `E` of edges of the product of the indicator of the edges in `f` and the indicator of
the edges at `v` is `0` in `ZMod 2`. -/
theorem sum_ite_subset_mul_ite_mem (E : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = 2)
    (f : Finset V) (hf : f.card = 3) (hfE : ∀ e : Finset V, e ⊆ f → e.card = 2 → e ∈ E) (v : V) :
    ∑ e : E, (if (e : Finset V) ⊆ f then (1 : ZMod 2) else 0) *
      (if v ∈ (e : Finset V) then 1 else 0) = 0 := by
  rw [Finset.sum_coe_sort E fun e : Finset V =>
    (if e ⊆ f then (1 : ZMod 2) else 0) * (if v ∈ e then 1 else 0)]
  simp only [ite_mul, one_mul, zero_mul, ← ite_and]
  rw [Finset.sum_boole, card_filter_subset_mem E hE f hf hfE v]
  split_ifs
  · exact (by decide : ((2 : ℕ) : ZMod 2) = 0)
  · exact Nat.cast_zero

end Quantum
