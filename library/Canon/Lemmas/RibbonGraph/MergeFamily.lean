/-
Merging curves along chains, for curves that depend on a time.
-/
import Canon.Lemmas.RibbonGraph.Merge

/-!
# Merging families of curves along chains

The curve of a chain of curves joined end to end is smooth when matched ends fit together near
the ends. For curves that depend on a time this gives nothing uniform in the time. Here matched
ends fit together at every parameter: beyond its end, each curve is continued by the curve that
is entered there. Then the curve of a chain is one of its curves on a window that does not
depend on the curves, and the curve of a chain of curves that depend smoothly on a time depends
smoothly on the time and the parameter together.

## Main statements

* `RibbonGraphB.Matching.merged_eq_of_forall`: between the times `(m - 1) / L` and
  `(m + 1) / L` the curve of a chain is one of its curves.
* `RibbonGraphB.Matching.contDiffOn_merged_family`: joint smoothness of the curves of a chain
  of curves that depend on a time.
-/

open Set Filter
open scoped Topology ContDiff

namespace RibbonGraphB

open Chain

variable {P : Type*} {E : Type*}

namespace Matching

variable [Finite P] {M : Matching P}

/-- If matched ends fit together at the parameter `t`, then at `t` beyond the time `m / L` the
curve of a chain before that time is continued by its curve after that time. -/
theorem transition_of_forall {γ : P → ℝ → E} {t : ℝ}
    (hγ : ∀ x, M.mate (turn x) ≠ turn x → trav γ x (1 + t) = trav γ (M.mate (turn x)) t)
    (R : M.Chain) (m : ℤ) :
    trav γ (M.piece R (M.ind R (m - 1))) (m + t - M.off R (m - 1)) =
      trav γ (M.piece R (M.ind R m)) (m + t - M.off R m) := by
  have hL := M.len_pos R
  by_cases h : M.IsPath R
  · simp only [Matching.off, if_pos h]
    simp only [Matching.ind, if_pos h]
    rcases le_or_gt m 0 with hm | hm
    · have h1 : (m - 1).toNat = 0 := by omega
      have h2 : m.toNat = 0 := by omega
      rw [h1, h2]
    rcases lt_or_ge m (M.len R) with hm' | hm'
    · have h1 : min (m - 1).toNat (M.len R - 1) = m.toNat - 1 := by omega
      have h2 : min m.toNat (M.len R - 1) = m.toNat - 1 + 1 := by omega
      rw [h1, h2, M.piece_succ]
      have ht := hγ (M.piece R (m.toNat - 1)) (M.mate_turn_piece_ne (Or.inl (by omega)))
      have e1 : (m : ℝ) + t - ((m.toNat - 1 : ℕ) : ℝ) = 1 + t := by
        have : ((m.toNat - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          have h3 : ((m.toNat - 1 : ℕ) : ℤ) = m - 1 := by omega
          exact_mod_cast congrArg (Int.cast (R := ℝ)) h3
        rw [this]; ring
      have e2 : (m : ℝ) + t - ((m.toNat - 1 + 1 : ℕ) : ℝ) = t := by
        have : ((m.toNat - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by
          have h3 : ((m.toNat - 1 + 1 : ℕ) : ℤ) = m := by omega
          exact_mod_cast congrArg (Int.cast (R := ℝ)) h3
        rw [this]; ring
      rw [e1, e2, ht]
    · have h1 : min (m - 1).toNat (M.len R - 1) = M.len R - 1 := by omega
      have h2 : min m.toNat (M.len R - 1) = M.len R - 1 := by omega
      rw [h1, h2]
  · simp only [Matching.off, if_neg h]
    simp only [Matching.ind, if_neg h]
    have hLz : (0 : ℤ) < (M.len R : ℤ) := by omega
    have ha0 : (0 : ℤ) ≤ (m - 1) % (M.len R : ℤ) := Int.emod_nonneg _ (by omega)
    have ha1 : (m - 1) % (M.len R : ℤ) < (M.len R : ℤ) := Int.emod_lt_of_pos _ hLz
    have hpiece : M.piece R (m % (M.len R : ℤ)).toNat =
        M.mate (turn (M.piece R ((m - 1) % (M.len R : ℤ)).toNat)) := by
      rw [← M.piece_succ]
      have hm : m % (M.len R : ℤ) = ((m - 1) % (M.len R : ℤ) + 1) % (M.len R : ℤ) := by
        rw [Int.emod_add_emod]; simp
      by_cases hlt : (m - 1) % (M.len R : ℤ) + 1 < (M.len R : ℤ)
      · rw [hm, Int.emod_eq_of_lt (by omega) hlt]
        congr 1
        omega
      · have heq : (m - 1) % (M.len R : ℤ) + 1 = (M.len R : ℤ) := by omega
        rw [hm, heq, Int.emod_self]
        have h3 : ((m - 1) % (M.len R : ℤ)).toNat + 1 = 0 + M.len R := by omega
        rw [h3, M.piece_add_len h]
        rfl
    have ht := hγ (M.piece R ((m - 1) % (M.len R : ℤ)).toNat)
      (M.mate_turn_piece_ne (Or.inr h))
    have e1 : (m : ℝ) + t - ((m - 1 : ℤ) : ℝ) = 1 + t := by push_cast; ring
    have e2 : (m : ℝ) + t - (m : ℝ) = t := by ring
    rw [e1, e2, hpiece, ht]

/-- If matched ends fit together at every parameter, then between the times `(m - 1) / L` and
`(m + 1) / L` the curve of a chain is the curve that it runs through after the time `m / L`, run
through at the speed `L`. -/
theorem merged_eq_of_forall {γ : P → ℝ → E}
    (hγ : ∀ x, M.mate (turn x) ≠ turn x → ∀ t, trav γ x (1 + t) = trav γ (M.mate (turn x)) t)
    (R : M.Chain) (m : ℤ) {s : ℝ} (h1 : (m : ℝ) - 1 < (M.len R : ℝ) * s)
    (h2 : (M.len R : ℝ) * s < (m : ℝ) + 1) :
    M.merged γ R s =
      trav γ (M.piece R (M.ind R m)) ((M.len R : ℝ) * s - M.off R m) := by
  unfold Matching.merged
  rcases lt_or_ge ((M.len R : ℝ) * s) m with hlt | hge
  · have hfl : ⌊(M.len R : ℝ) * s⌋ = m - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hfl]
    have h3 := transition_of_forall (t := (M.len R : ℝ) * s - m) (fun x hx => hγ x hx _) R m
    have e : (m : ℝ) + ((M.len R : ℝ) * s - m) = (M.len R : ℝ) * s := by ring
    rw [e] at h3
    exact h3
  · have hfl : ⌊(M.len R : ℝ) * s⌋ = m := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    rw [hfl]

/-- **Joint smoothness of the curve of a chain.** Let the curves `γ τ p` depend on a time `τ`,
smoothly in the time of the set `I` and the parameter together, and let matched ends fit
together at every parameter, at every time of `I`. Then the curve of a chain is smooth in the
time of `I` and the parameter together. -/
theorem contDiffOn_merged_family [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → P → ℝ → E}
    {I : Set ℝ} {n : WithTop ℕ∞}
    (hγ : ∀ τ ∈ I, ∀ x, M.mate (turn x) ≠ turn x →
      ∀ t, trav (γ τ) x (1 + t) = trav (γ τ) (M.mate (turn x)) t)
    (hsm : ∀ p, ContDiffOn ℝ n (fun z : ℝ × ℝ => γ z.1 p z.2) (I ×ˢ univ)) (R : M.Chain) :
    ContDiffOn ℝ n (fun z : ℝ × ℝ => M.merged (γ z.1) R z.2) (I ×ˢ univ) := by
  intro z₀ hz₀
  set L : ℝ := (M.len R : ℝ) with hL
  set m : ℤ := ⌊L * z₀.2⌋ with hm
  set x := M.piece R (M.ind R m) with hx
  set c := M.off R m with hc
  have hcont : Continuous fun z : ℝ × ℝ => L * z.2 := continuous_const.mul continuous_snd
  have hlo : ∀ᶠ z in 𝓝[I ×ˢ univ] z₀, (m : ℝ) - 1 < L * z.2 := by
    have : (m : ℝ) - 1 < L * z₀.2 := by
      have := Int.floor_le (L * z₀.2)
      linarith
    exact nhdsWithin_le_nhds (hcont.continuousAt.eventually (lt_mem_nhds this))
  have hhi : ∀ᶠ z in 𝓝[I ×ˢ univ] z₀, L * z.2 < (m : ℝ) + 1 := by
    have : L * z₀.2 < (m : ℝ) + 1 := Int.lt_floor_add_one (L * z₀.2)
    exact nhdsWithin_le_nhds (hcont.continuousAt.eventually (gt_mem_nhds this))
  have heq : (fun z : ℝ × ℝ => M.merged (γ z.1) R z.2) =ᶠ[𝓝[I ×ˢ univ] z₀]
      fun z : ℝ × ℝ => trav (γ z.1) x (L * z.2 - c) := by
    filter_upwards [hlo, hhi, self_mem_nhdsWithin] with z h1 h2 hz
    exact merged_eq_of_forall (hγ z.1 hz.1) R m h1 h2
  have hsmooth : ContDiffOn ℝ n (fun z : ℝ × ℝ => trav (γ z.1) x (L * z.2 - c))
      (I ×ˢ univ) := by
    have h1 : ContDiff ℝ n (fun z : ℝ × ℝ => (z.1, if x.2 then 1 - (L * z.2 - c)
        else L * z.2 - c)) := by
      split_ifs <;> fun_prop
    exact (hsm x.1).comp h1.contDiffOn fun z hz => ⟨hz.1, mem_univ _⟩
  refine (hsmooth z₀ hz₀).congr_of_eventuallyEq heq ?_
  exact merged_eq_of_forall (hγ z₀.1 hz₀.1) R m
    (by have := Int.floor_le (L * z₀.2); linarith) (Int.lt_floor_add_one (L * z₀.2))

end Matching

end RibbonGraphB
