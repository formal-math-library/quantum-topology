/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.PortLineCut

/-!
# Which runs of a port line come back

The runs from the four ports of a port line (`Skein.RibbonSurgery.IsRunSystem`) stop at ends of
arcs or come back to ports.  This file determines the returns in two cases: if the two ribbons
lie on one component, a run joins them; if they lie on two different arcs, no run comes back.

## Main results

* `Skein.RibbonSurgery.IsRunSystem.exists_returns_of_eq`: ribbons on one component are joined by
  a run.
* `Skein.RibbonSurgery.IsRunSystem.eq_none_of_ne`: on two different arcs every run stops at an
  end.
-/

open Set

noncomputable section

namespace Skein

namespace RibbonSurgery

open KRel

variable {n m : ℕ}

namespace IsRunSystem

variable {k : Fin 4 → Fin n ⊕ Fin m} {τ ε lam ℓ : Fin 4 → ℝ} {π : Fin 4 → Option (Fin 4)}

/-- On an arc a run does not come back to the opposite port of its own ribbon. -/
theorem ne_some_add_two (hr : IsRunSystem k τ ε lam ℓ π) (h : IsPortLine k τ ε lam) {d : Fin 4}
    {j : Fin m} (hj : k d = Sum.inr j) : π d ≠ some (d + 2) := by
  intro hd
  obtain ⟨-, -, -, hsame⟩ := hr.returns d (d + 2) hd
  rw [hj] at hsame
  have heq := hsame.eq_of_inr
  rw [h.portParam_add_two, show (-3 : ℝ) = 3 + -6 by norm_num, portParam_add] at heq
  have h1 : ε d * (ℓ d + 6 * lam d) = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · have := h.eps_mul_eps d
    rw [h2] at this
    norm_num at this
  · linarith [hr.pos d, h.lam_pos d]

/-- The port `1` is not a point of a run from the first ribbon or of the first ribbon. -/
theorem not_sameParam_of_mem_Ico (hr : IsRunSystem k τ ε lam ℓ π) (h : IsPortLine k τ ε lam)
    {d : Fin 4} (hd : d = 0 ∨ d = 2) {t : ℝ} (ht : t ∈ Ico (-(6 * lam d)) (ℓ d)) :
    ¬ SameParam (k 1) (k d) (portParam τ ε lam 1 3) (portParam τ ε lam d 3 + ε d * t) := by
  intro hsame
  have h3 : (3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
  have hlam := h.lam_pos d
  rcases le_or_gt t 0 with ht0 | ht0
  · have he : portParam τ ε lam d 3 + ε d * t = portParam τ ε lam d (3 + t / lam d) := by
      rw [portParam_add]
      field_simp
    rw [he] at hsame
    have h1 : -6 ≤ t / lam d := by
      rw [le_div_iff₀ hlam]
      linarith [ht.1]
    have h2 : t / lam d ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht0 hlam.le
    rcases h.inj 1 d 3 (3 + t / lam d) h3 ⟨by linarith, by linarith⟩ hsame with ⟨h4, -⟩ | ⟨h4, -⟩
    · rcases hd with rfl | rfl <;> exact absurd h4 (by decide)
    · rcases hd with rfl | rfl <;> exact absurd h4 (by decide)
  · exact hr.notMem d t ⟨ht0, ht.2⟩ (mem_ribbonParams_of_sameParam hsame.symm
      (portParam_mem_ribbonParams k τ ε lam 1 h3))

/-- A point of an arc beyond the port of a run which stops at an end of the arc lies on the
run. -/
theorem lt_of_terminal (hr : IsRunSystem k τ ε lam ℓ π) (h : IsPortLine k τ ε lam) {d : Fin 4}
    (hd : π d = none) {t : ℝ}
    (hmem : portParam τ ε lam d 3 + ε d * t ∈ Ioo (0 : ℝ) 1) : t < ℓ d := by
  obtain ⟨j, hj, hstop⟩ := hr.terminal d hd
  have h1 := h.mem_Ioo d j hj 3 ⟨by norm_num, le_rfl⟩
  have hℓ := hr.pos d
  rcases h.eps_eq d with h2 | h2 <;> rw [h2] at hstop hmem <;> rcases hstop with h0 | h0 <;>
    linarith [hmem.1, hmem.2, h1.1, h1.2]

/-- **Ribbons on one component are joined.**  If the two ribbons of a port line lie on one
component, a run joins a port of the first ribbon to a port of the second. -/
theorem exists_returns_of_eq (hr : IsRunSystem k τ ε lam ℓ π) (h : IsPortLine k τ ε lam)
    (h01 : k 0 = k 1) : π 0 = some 1 ∨ π 0 = some 3 ∨ π 2 = some 1 ∨ π 2 = some 3 := by
  by_contra hcon
  have h3 : (3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
  have hk2 : k 2 = k 0 := h.k_add 0
  -- a run from the first ribbon stops at an end or at the other port of the first ribbon
  have hopt : ∀ d : Fin 4, d = 0 ∨ d = 2 → π d = none ∨ π d = some (d + 2) := by
    intro d hd
    rcases hπ : π d with _ | d'
    · exact Or.inl rfl
    · right
      have hε := (hr.returns d d' hπ).1
      have hne : d' ≠ d := by
        rintro rfl
        have h1 := h.eps_mul_eps d'
        have h0 : ε d' = 0 := by linarith
        rw [h0] at h1
        norm_num at h1
      rcases hd with rfl | rfl
      · have h1 : d' ≠ 1 := fun h1 => hcon (Or.inl (by rw [hπ, h1]))
        have h2 : d' ≠ 3 := fun h2 => hcon (Or.inr (Or.inl (by rw [hπ, h2])))
        have key : ∀ d' : Fin 4, d' ≠ 0 → d' ≠ 1 → d' ≠ 3 → d' = 2 := by decide
        rw [key d' hne h1 h2]
        rfl
      · have h1 : d' ≠ 1 := fun h1 => hcon (Or.inr (Or.inr (Or.inl (by rw [hπ, h1]))))
        have h2 : d' ≠ 3 := fun h2 => hcon (Or.inr (Or.inr (Or.inr (by rw [hπ, h2]))))
        have key : ∀ d' : Fin 4, d' ≠ 2 → d' ≠ 1 → d' ≠ 3 → d' = 0 := by decide
        rw [key d' hne h1 h2]
        rfl
  rcases hk : k 0 with i | j
  · -- a closed component: the run from the port `0` comes back to the port `2`
    have hπ : π 0 = some 2 := by
      rcases hopt 0 (Or.inl rfl) with h1 | h1
      · obtain ⟨j, hj, -⟩ := hr.terminal 0 h1
        rw [hk] at hj
        exact absurd hj (by simp)
      · exact h1
    obtain ⟨-, -, -, hsame⟩ := hr.returns 0 2 hπ
    obtain ⟨-, z, hz, -⟩ := sameParam_iff_exists_int.1 hsame
    have hp2 : portParam τ ε lam 2 3 = portParam τ ε lam 0 3 + ε 0 * (lam 0 * -6) := by
      have := h.portParam_add_two 0 3
      rw [show (-3 : ℝ) = 3 + -6 by norm_num, portParam_add] at this
      exact this
    have hz1 : (z : ℝ) * ε 0 = -(ℓ 0 + 6 * lam 0) := by
      have : (z : ℝ) = -(ε 0 * (ℓ 0 + 6 * lam 0)) := by linarith
      rw [this]
      linear_combination (-(ℓ 0 + 6 * lam 0)) * h.eps_mul_eps 0
    have hpos : 0 < ℓ 0 + 6 * lam 0 := by linarith [hr.pos 0, h.lam_pos 0]
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp only [Int.cast_zero, zero_mul] at hz1
      linarith
    have hz2 : (1 : ℝ) ≤ ℓ 0 + 6 * lam 0 := by
      have h1 : |(z : ℝ) * ε 0| = ℓ 0 + 6 * lam 0 := by
        rw [hz1, abs_neg, abs_of_pos hpos]
      rw [abs_mul, h.abs_eps 0, mul_one] at h1
      rw [← h1]
      exact_mod_cast Int.one_le_abs hz0
    -- the port `1`, moved by an integer into the first ribbon or the run
    set t₁ := ε 0 * (portParam τ ε lam 1 3 - portParam τ ε lam 0 3) with ht₁
    set N := ⌈-(6 * lam 0) - t₁⌉ with hN
    have hN1 : -(6 * lam 0) - t₁ ≤ N := Int.le_ceil _
    have hN2 : (N : ℝ) < -(6 * lam 0) - t₁ + 1 := Int.ceil_lt_add_one _
    refine hr.not_sameParam_of_mem_Ico h (d := 0) (Or.inl rfl) (t := t₁ + N)
      ⟨by linarith, by linarith⟩ ?_
    have he : portParam τ ε lam 0 3 + ε 0 * (t₁ + N) = portParam τ ε lam 1 3 + ε 0 * N := by
      rw [ht₁]
      linear_combination (portParam τ ε lam 1 3 - portParam τ ε lam 0 3) * h.eps_mul_eps 0
    rw [he, ← h01, hk]
    rcases h.eps_eq 0 with h1 | h1
    · rw [h1, one_mul]
      exact sameParam_add_intCast i _ N
    · rw [h1]
      simpa using sameParam_add_intCast (m := m) i (portParam τ ε lam 1 3) (-N)
  · -- an arc: the runs from the ports `0` and `2` stop at the ends
    have hj2 : k 2 = Sum.inr j := by rw [hk2, hk]
    have hπ0 : π 0 = none := by
      rcases hopt 0 (Or.inl rfl) with h1 | h1
      · exact h1
      · exact absurd h1 (hr.ne_some_add_two h hk)
    have hπ2 : π 2 = none := by
      rcases hopt 2 (Or.inr rfl) with h1 | h1
      · exact h1
      · exact absurd h1 (hr.ne_some_add_two h hj2)
    have hp1 : portParam τ ε lam 1 3 ∈ Ioo (0 : ℝ) 1 := h.mem_Ioo 1 j (by rw [← h01, hk]) 3 h3
    have hp2 : portParam τ ε lam 2 3 = portParam τ ε lam 0 3 + ε 0 * (lam 0 * -6) := by
      have := h.portParam_add_two 0 3
      rw [show (-3 : ℝ) = 3 + -6 by norm_num, portParam_add] at this
      exact this
    have hε2 : ε 2 = -ε 0 := h.eps_add 0
    have hlam2 : lam 2 = lam 0 := h.lam_add 0
    set t₁ := ε 0 * (portParam τ ε lam 1 3 - portParam τ ε lam 0 3) with ht₁
    have he : portParam τ ε lam 0 3 + ε 0 * t₁ = portParam τ ε lam 1 3 := by
      rw [ht₁]
      linear_combination (portParam τ ε lam 1 3 - portParam τ ε lam 0 3) * h.eps_mul_eps 0
    rcases le_or_gt (-(6 * lam 0)) t₁ with hle | hlt
    · -- in the first ribbon or on the run from the port `0`
      have hlt : t₁ < ℓ 0 := hr.lt_of_terminal h hπ0 (by rw [he]; exact hp1)
      refine hr.not_sameParam_of_mem_Ico h (d := 0) (Or.inl rfl) (t := t₁) ⟨hle, hlt⟩ ?_
      rw [he, ← h01]
      exact SameParam.rfl
    · -- on the run from the port `2`
      have he2 : portParam τ ε lam 2 3 + ε 2 * (-t₁ - 6 * lam 0) = portParam τ ε lam 1 3 := by
        rw [hp2, hε2, ← he]
        ring
      have hlt2 : -t₁ - 6 * lam 0 < ℓ 2 :=
        hr.lt_of_terminal h hπ2 (by rw [he2]; exact hp1)
      refine hr.not_sameParam_of_mem_Ico h (d := 2) (Or.inr rfl) (t := -t₁ - 6 * lam 0)
        ⟨by rw [hlam2]; linarith [h.lam_pos 0], hlt2⟩ ?_
      rw [he2, hk2, ← h01]
      exact SameParam.rfl

/-- **Ribbons on two arcs are not joined.**  If the two ribbons of a port line lie on two
different arcs, every run stops at an end of an arc. -/
theorem eq_none_of_ne (hr : IsRunSystem k τ ε lam ℓ π) (h : IsPortLine k τ ε lam)
    (h01 : k 0 ≠ k 1) (h0 : ∃ j, k 0 = Sum.inr j) (h1 : ∃ j, k 1 = Sum.inr j) (d : Fin 4) :
    π d = none := by
  by_contra hcon
  obtain ⟨d', hd⟩ := Option.ne_none_iff_exists'.1 hcon
  obtain ⟨hε, -, -, hsame⟩ := hr.returns d d' hd
  have hk2 : k 2 = k 0 := h.k_add 0
  have hk3 : k 3 = k 1 := h.k_add 1
  have hne : d' ≠ d := by
    rintro rfl
    have h1 := h.eps_mul_eps d'
    have h0 : ε d' = 0 := by linarith
    rw [h0] at h1
    norm_num at h1
  have hpar : ∀ d : Fin 4, (k d = k 0 ∧ (d = 0 ∨ d = 2)) ∨ (k d = k 1 ∧ (d = 1 ∨ d = 3)) := by
    intro d
    fin_cases d
    exacts [Or.inl ⟨rfl, Or.inl rfl⟩, Or.inr ⟨rfl, Or.inl rfl⟩, Or.inl ⟨hk2, Or.inr rfl⟩,
      Or.inr ⟨hk3, Or.inr rfl⟩]
  have hd' : d' = d + 2 := by
    have hkk : k d = k d' := hsame.1
    rcases hpar d with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rcases hpar d' with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rcases h3 with rfl | rfl <;> rcases h5 with rfl | rfl <;> first | rfl | exact absurd rfl hne
    · exact absurd (h2.symm.trans (hkk.trans h4)) h01
    · exact absurd (h4.symm.trans (hkk.symm.trans h2)) h01
    · rcases h3 with rfl | rfl <;> rcases h5 with rfl | rfl <;> first | rfl | exact absurd rfl hne
  have harc : ∃ j, k d = Sum.inr j := by
    rcases hpar d with ⟨h2, -⟩ | ⟨h2, -⟩
    · rw [h2]
      exact h0
    · rw [h2]
      exact h1
  obtain ⟨j, hj⟩ := harc
  rw [hd'] at hd
  exact hr.ne_some_add_two h hj hd

end IsRunSystem

end RibbonSurgery

end Skein
