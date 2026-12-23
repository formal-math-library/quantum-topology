/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EndMatching
import Canon.Lemmas.Skein.StateSum
import Canon.Lemmas.Skein.TangleStates

/-!
# Stated tangles with sorted states

A stated tangle with states `±1` is *sorted* over a set `C` of points of the surface when every
end over `C` with the state `+` is higher than every end over `C` with the state `-`.  Two
stated tangles with the same bands which are both sorted over every member of a family of sets
covering the end locus, and which have the same state sums over these sets, are equal: over
each set the number of ends with the state `+` is given by the state sum, and these ends are
the highest ones.

## Main statements

* `Skein.StatedTangle.eq_of_sorted`: a stated tangle is determined by its bands, its state sums
  over the sets of a cover of the end locus, and the fact that it is sorted over them.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- Two labellings by `±1` of the ends of a system of rectangles which have the same sum over a
set `C`, and in each of which every end over `C` labelled `+` is higher than every end over `C`
labelled `-`, label by `+` the same ends over `C`. -/
theorem eq_one_of_paramStateSum_eq_of_sorted {M : Type*} {m : ℕ} {a : Fin m → ℝ × ℝ → M × ℝ}
    {σ σ' : Fin m → Bool → ℤˣ} {C : Set M} (hsum : paramStateSum a σ C = paramStateSum a σ' C)
    (hs : ∀ e e' : Fin m × Bool, (a e.1 (endParam e.2, 0)).1 ∈ C →
      (a e'.1 (endParam e'.2, 0)).1 ∈ C → σ e.1 e.2 = 1 → σ e'.1 e'.2 = -1 →
      (a e'.1 (endParam e'.2, 0)).2 < (a e.1 (endParam e.2, 0)).2)
    (hs' : ∀ e e' : Fin m × Bool, (a e.1 (endParam e.2, 0)).1 ∈ C →
      (a e'.1 (endParam e'.2, 0)).1 ∈ C → σ' e.1 e.2 = 1 → σ' e'.1 e'.2 = -1 →
      (a e'.1 (endParam e'.2, 0)).2 < (a e.1 (endParam e.2, 0)).2)
    {e₀ : Fin m × Bool} (he₀ : (a e₀.1 (endParam e₀.2, 0)).1 ∈ C) (h1 : σ e₀.1 e₀.2 = 1) :
    σ' e₀.1 e₀.2 = 1 := by
  classical
  by_contra hne
  have h2 : σ' e₀.1 e₀.2 = -1 := (Int.units_eq_one_or _).resolve_left hne
  -- the differences of the two labellings over `C` add up to zero
  have hdiff : ∑ e : Fin m × Bool, (if (a e.1 (endParam e.2, 0)).1 ∈ C then
      ((σ e.1 e.2 : ℤˣ) : ℤ) - ((σ' e.1 e.2 : ℤˣ) : ℤ) else 0) = 0 := by
    have hsplit : ∀ e : Fin m × Bool, (if (a e.1 (endParam e.2, 0)).1 ∈ C then
        ((σ e.1 e.2 : ℤˣ) : ℤ) - ((σ' e.1 e.2 : ℤˣ) : ℤ) else 0) =
        (if (a e.1 (endParam e.2, 0)).1 ∈ C then ((σ e.1 e.2 : ℤˣ) : ℤ) else 0) -
          (if (a e.1 (endParam e.2, 0)).1 ∈ C then ((σ' e.1 e.2 : ℤˣ) : ℤ) else 0) := by
      intro e
      split_ifs <;> simp
    simp only [hsplit, Finset.sum_sub_distrib]
    unfold paramStateSum at hsum
    rw [sub_eq_zero]
    convert hsum
  -- so the labellings differ in the other direction at another end over `C`
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : Fin m × Bool, (if (a e₁.1 (endParam e₁.2, 0)).1 ∈ C then
      ((σ e₁.1 e₁.2 : ℤˣ) : ℤ) - ((σ' e₁.1 e₁.2 : ℤˣ) : ℤ) else 0) < 0 := by
    by_contra hall
    push Not at hall
    have h3 := Finset.single_le_sum (fun e _ => hall e) (Finset.mem_univ e₀)
    rw [hdiff, if_pos he₀, h1, h2] at h3
    norm_num at h3
  have he₁C : (a e₁.1 (endParam e₁.2, 0)).1 ∈ C := by
    by_contra hC
    rw [if_neg hC] at he₁
    exact lt_irrefl _ he₁
  rw [if_pos he₁C] at he₁
  have h4 : σ e₁.1 e₁.2 = -1 ∧ σ' e₁.1 e₁.2 = 1 := by
    rcases Int.units_eq_one_or (σ e₁.1 e₁.2) with h | h <;>
      rcases Int.units_eq_one_or (σ' e₁.1 e₁.2) with h' | h' <;> rw [h, h'] at he₁ <;>
      first
        | exact ⟨h, h'⟩
        | (norm_num at he₁)
  exact lt_asymm (hs e₀ e₁ he₀ he₁C h1 h4.1) (hs' e₁ e₀ he₁C he₀ h4.2 h2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [T2Space S]
  {X : Set S}

/-- **A sorted stated tangle is determined by its bands and its state sums.**  Let `T` and `T'`
be stated tangles with the same bands, and `C i` sets covering the end locus.  If `T` and `T'`
have the same state sums over every `C i`, and in both of them every end over `C i` with the
state `+` is higher than every end over `C i` with the state `-`, then `T = T'`. -/
theorem StatedTangle.eq_of_sorted {T T' : StatedTangle I X ℤˣ} (hB : T.1.1 = T'.1.1)
    {ι : Type*} {C : ι → Set S} (hcov : X ⊆ ⋃ i, C i)
    (hsum : ∀ i, T.stateSum (C i) = T'.stateSum (C i))
    (hT : ∀ i, ∀ p ∈ T.1.2 1, ∀ q ∈ T.1.2 (-1), p.1 ∈ C i → q.1 ∈ C i → q.2 < p.2)
    (hT' : ∀ i, ∀ p ∈ T'.1.2 1, ∀ q ∈ T'.1.2 (-1), p.1 ∈ C i → q.1 ∈ C i → q.2 < p.2) :
    T = T' := by
  obtain ⟨n, m, c, a, σ, h, hBa, he⟩ := T.2
  obtain ⟨σ', he'⟩ := T'.exists_labels_of_bands_eq h (hB.symm.trans hBa)
  have hmid : ∀ (τ : Fin m → Bool → ℤˣ) (e : Fin m × Bool) (l : ℤˣ), τ e.1 e.2 = l →
      a e.1 (endParam e.2, 0) ∈ bandEnds a τ l := fun τ e l hl =>
    mem_bandEnds_iff.2 ⟨e, hl, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  -- the sorting conditions, read on the ends of the parametrisation
  have hs : ∀ i, ∀ e e' : Fin m × Bool, (a e.1 (endParam e.2, 0)).1 ∈ C i →
      (a e'.1 (endParam e'.2, 0)).1 ∈ C i → σ e.1 e.2 = 1 → σ e'.1 e'.2 = -1 →
      (a e'.1 (endParam e'.2, 0)).2 < (a e.1 (endParam e.2, 0)).2 := fun i e e' hC hC' h1 h2 =>
    hT i _ (he ▸ hmid σ e 1 h1) _ (he ▸ hmid σ e' (-1) h2) hC hC'
  have hs' : ∀ i, ∀ e e' : Fin m × Bool, (a e.1 (endParam e.2, 0)).1 ∈ C i →
      (a e'.1 (endParam e'.2, 0)).1 ∈ C i → σ' e.1 e.2 = 1 → σ' e'.1 e'.2 = -1 →
      (a e'.1 (endParam e'.2, 0)).2 < (a e.1 (endParam e.2, 0)).2 := fun i e e' hC hC' h1 h2 =>
    hT' i _ (he' ▸ hmid σ' e 1 h1) _ (he' ▸ hmid σ' e' (-1) h2) hC hC'
  have hsum' : ∀ i, paramStateSum a σ (C i) = paramStateSum a σ' (C i) := fun i => by
    rw [← T.stateSum_eq h he, ← T'.stateSum_eq h he', hsum i]
  have hσ : σ = σ' := by
    funext j b
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (h.end_mem (j, b)))
    rcases Int.units_eq_one_or (σ j b) with h1 | h1
    · rw [h1, eq_one_of_paramStateSum_eq_of_sorted (hsum' i) (hs i) (hs' i) (e₀ := (j, b)) hi h1]
    · rcases Int.units_eq_one_or (σ' j b) with h1' | h1'
      · rw [eq_one_of_paramStateSum_eq_of_sorted (hsum' i).symm (hs' i) (hs i) (e₀ := (j, b)) hi
          h1', h1']
      · rw [h1, h1']
  exact Subtype.ext (Prod.ext hB (he.trans (hσ ▸ he'.symm)))

end Skein
