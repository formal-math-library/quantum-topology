/-
Gluing continuous maps along the strips cut out by a periodic sequence of real numbers.
-/
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Strips of the plane between consecutive terms of a sequence

A strictly increasing sequence `t : ℤ → ℝ` with `t (j + m) = t j + 1` cuts the line into the
intervals `[t j, t (j + 1)]`. Every real number lies in exactly one half open interval
`[t j, t (j + 1))`, and maps which are continuous on the closed strips
`U × [t j, t (j + 1)]` and agree on the common lines are glued to a continuous map.

## Main statements

* `Surface.existsUnique_mem_Ico_of_add`: every real number lies in exactly one interval
  `[t j, t (j + 1))`.
* `Surface.exists_continuous_of_strips`: gluing of maps which are continuous on the closed strips.
-/

open Set

namespace Surface

variable {m : ℕ} {t : ℤ → ℝ}

/-- A sequence which increases by `1` every `m` steps increases by `K` every `K * m` steps. -/
theorem add_mul_of_add (hadd : ∀ j, t (j + m) = t j + 1) (j K : ℤ) :
    t (j + K * m) = t j + K := by
  induction K using Int.induction_on with
  | zero => simp
  | succ K ih =>
    have h := hadd (j + K * m)
    rw [ih] at h
    rw [show j + ((K : ℤ) + 1) * m = j + K * m + m by ring, h]
    push_cast
    ring
  | pred K ih =>
    have h := hadd (j + (-(K : ℤ) - 1) * m)
    rw [show j + (-(K : ℤ) - 1) * m + m = j + -(K : ℤ) * m by ring, ih] at h
    push_cast at h ⊢
    linarith

/-- Every real number lies in exactly one of the half open intervals `[t j, t (j + 1))` cut out
by a strictly increasing sequence `t` which increases by `1` every `m` steps. -/
theorem existsUnique_mem_Ico_of_add (hm : 0 < m) (ht : StrictMono t)
    (hadd : ∀ j, t (j + m) = t j + 1) (s : ℝ) : ∃! j : ℤ, s ∈ Ico (t j) (t (j + 1)) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hne : ∃ j : ℤ, t j ≤ s := by
    refine ⟨0 + ⌊s - t 0⌋ * m, ?_⟩
    rw [add_mul_of_add hadd]
    have := Int.floor_le (s - t 0)
    linarith
  have hbdd : ∃ B : ℤ, ∀ j : ℤ, t j ≤ s → j ≤ B := by
    refine ⟨0 + (⌊s - t 0⌋ + 1) * m, fun j hj => ?_⟩
    by_contra hlt
    have h1 := ht.monotone (not_le.1 hlt).le
    rw [add_mul_of_add hadd] at h1
    have := Int.lt_floor_add_one (s - t 0)
    push_cast at h1
    linarith
  obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd hbdd hne
  refine ⟨j, ⟨hj, ?_⟩, fun j' hj' => ?_⟩
  · by_contra hle
    have := hmax (j + 1) (not_lt.1 hle)
    omega
  · rcases lt_trichotomy j' j with h | h | h
    · have h1 : t (j' + 1) ≤ t j := ht.monotone (by omega)
      exact absurd hj'.2 (not_lt.2 (h1.trans hj))
    · exact h
    · have := hmax j' hj'.1
      omega

/-- **Gluing along strips.** Let `t` be a strictly increasing sequence of real numbers which
increases by `1` every `m` steps. Maps `G j` which are continuous on the closed strips
`U × [t j, t (j + 1)]` and agree on the common lines `U × {t (j + 1)}` of consecutive strips are
the restrictions of one continuous map. -/
theorem exists_continuous_of_strips {U X : Type*} [TopologicalSpace U] [TopologicalSpace X]
    (hm : 0 < m) (ht : StrictMono t) (hadd : ∀ j, t (j + m) = t j + 1) (G : ℤ → U × ℝ → X)
    (hG : ∀ j, ContinuousOn (G j) (univ ×ˢ Icc (t j) (t (j + 1))))
    (hglue : ∀ j u, G j (u, t (j + 1)) = G (j + 1) (u, t (j + 1))) :
    ∃ H : U × ℝ → X, Continuous H ∧ ∀ j u, ∀ s ∈ Icc (t j) (t (j + 1)), H (u, s) = G j (u, s) := by
  classical
  have hex := existsUnique_mem_Ico_of_add hm ht hadd
  choose idx hidx using fun s => (hex s).exists
  have huniq : ∀ s j, s ∈ Ico (t j) (t (j + 1)) → idx s = j := fun s j hj =>
    (hex s).unique (hidx s) hj
  have hval : ∀ j u, ∀ s ∈ Icc (t j) (t (j + 1)), G (idx s) (u, s) = G j (u, s) := by
    intro j u s hs
    rcases hs.2.lt_or_eq with hlt | heq
    · rw [huniq s j ⟨hs.1, hlt⟩]
    · have h1 : idx s = j + 1 := by
        refine (huniq s (j + 1) ⟨heq.ge, ?_⟩)
        rw [heq]
        exact ht (by omega)
      rw [h1, heq, hglue]
  refine ⟨fun p => G (idx p.2) p, ?_, hval⟩
  have hcov : ⋃ j : ℤ, (univ : Set U) ×ˢ Icc (t j) (t (j + 1)) = univ := by
    refine eq_univ_of_forall fun p => mem_iUnion.2 ⟨idx p.2, mem_univ _, ?_⟩
    exact ⟨(hidx p.2).1, (hidx p.2).2.le⟩
  have hlf : LocallyFinite fun j : ℤ => (univ : Set U) ×ˢ Icc (t j) (t (j + 1)) := by
    intro p
    refine ⟨univ ×ˢ Ioo (t (idx p.2 - 1)) (t (idx p.2 + 1)), ?_, ?_⟩
    · refine prod_mem_nhds Filter.univ_mem (Ioo_mem_nhds ?_ (hidx p.2).2)
      exact lt_of_lt_of_le (ht (by omega)) (hidx p.2).1
    · refine (finite_Icc (idx p.2 - 1) (idx p.2)).subset fun j hj => ?_
      obtain ⟨⟨u, s⟩, ⟨-, hs⟩, ⟨-, hs'⟩⟩ := hj
      simp only at hs hs'
      have h1 : t j < t (idx p.2 + 1) := lt_of_le_of_lt hs.1 hs'.2
      have h2 : t (idx p.2 - 1) < t (j + 1) := lt_of_lt_of_le hs'.1 hs.2
      have h3 := ht.lt_iff_lt.1 h1
      have h4 := ht.lt_iff_lt.1 h2
      exact ⟨by omega, by omega⟩
  refine hlf.continuous hcov (fun j => isClosed_univ.prod isClosed_Icc) fun j => ?_
  refine (hG j).congr fun p hp => ?_
  obtain ⟨u, s⟩ := p
  exact hval j u s hp.2

end Surface
