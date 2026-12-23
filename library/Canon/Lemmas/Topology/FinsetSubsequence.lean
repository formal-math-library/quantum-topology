/-
Subsequences of finite sets with a bounded number of points.
-/
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sequences
import Mathlib.Data.Set.Card

/-!
# Subsequences of finite sets

Of sets with at most `N` points in a second countable Hausdorff space a subsequence accumulates
at no more than `N` points: every other point has a neighbourhood that its sets eventually miss.

## Main results

* `FiniteSets.exists_subseq_disjoint`: the subsequence.
-/

open Set Filter Topology

namespace FiniteSets

variable {α : Type*} [TopologicalSpace α] [SecondCountableTopology α] [T2Space α]

/-- **Few accumulation points.**  See the description of the file. -/
theorem exists_subseq_disjoint {N : ℕ} {f : ℕ → Set α} (hf : ∀ n, (f n).Finite)
    (hN : ∀ n, (f n).ncard ≤ N) :
    ∃ (φ : ℕ → ℕ) (B : Set α), StrictMono φ ∧ B.Finite ∧ B.ncard ≤ N ∧
      ∀ p ∉ B, ∃ U ∈ 𝓝 p, ∀ᶠ n in atTop, Disjoint U (f (φ n)) := by
  classical
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis α
  have : Countable b := hbc.to_subtype
  -- along the subsequence every basic set is eventually met or eventually missed
  obtain ⟨c, -, φ, hφ, hc⟩ := (isCompact_univ (X := b → Bool)).tendsto_subseq
    (x := fun n (U : b) => decide ((U : Set α) ∩ f n).Nonempty) fun _ => mem_univ _
  have hev : ∀ U : b, ∀ᶠ n in atTop, decide ((U : Set α) ∩ f (φ n)).Nonempty = c U := fun U =>
    (tendsto_pi_nhds.1 hc U).eventually (p := (· = c U)) (by rw [nhds_discrete]; simp)
  set G : Set α := ⋃ U : b, ⋃ _ : c U = false, (U : Set α)
  refine ⟨φ, Gᶜ, hφ, ?_⟩
  have hcard : ∀ s : Finset α, ↑s ⊆ Gᶜ → s.card ≤ N := fun s hs => by
    obtain ⟨W, hW, hWd⟩ := s.finite_toSet.t2_separation
    choose U hU hxU hUW using fun x : s => hb.exists_subset_of_mem_open (hW x).1 (hW x).2
    have hT : ∀ x : s, c ⟨U x, hU x⟩ = true := fun x => by
      by_contra h
      exact hs x.2 (mem_iUnion₂.2 ⟨⟨U x, hU x⟩, Bool.eq_false_iff.2 h, hxU x⟩)
    obtain ⟨n, hn⟩ := ((eventually_all (ι := s)).2 fun x => hev ⟨U x, hU x⟩).exists
    choose q hqU hqf using fun x : s => decide_eq_true_iff.1 ((hn x).trans (hT x))
    have hinj : Function.Injective q := fun x x' hxx => by
      by_contra hne
      exact disjoint_left.1 (hWd x.2 x'.2 fun h => hne (Subtype.ext h)) (hUW x (hqU x))
        (by rw [hxx]; exact hUW x' (hqU x'))
    calc s.card = (range q).ncard := by
          rw [ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ (f (φ n)).ncard := ncard_le_ncard (range_subset_iff.2 hqf) (hf _)
      _ ≤ N := hN _
  have hfin : Gᶜ.Finite := by
    by_contra h
    obtain ⟨s, hs, hsc⟩ := Set.Infinite.exists_subset_card_eq h (N + 1)
    have := hcard s hs
    omega
  refine ⟨hfin, ncard_eq_toFinset_card _ hfin ▸ hcard _ (by simp), fun p hp => ?_⟩
  obtain ⟨U, hUc, hpU⟩ := mem_iUnion₂.1 (not_notMem.1 hp)
  refine ⟨U, hb.mem_nhds U.2 hpU, (hev U).mono fun n hn => ?_⟩
  rw [hUc, decide_eq_false_iff_not, not_nonempty_iff_eq_empty] at hn
  exact disjoint_iff_inter_eq_empty.2 hn

end FiniteSets
