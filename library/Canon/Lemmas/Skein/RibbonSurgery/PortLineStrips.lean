/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.RunCover
import Canon.Lemmas.Skein.RibbonSurgery.RunReturn
import Canon.Lemmas.Skein.RibbonSurgery.RunSame

/-!
# The four strips of a port line

The runs from the four ports of a port line (`Skein.RibbonSurgery.IsRunSystem`), each prolonged
backwards into the ribbon of its port and forwards into the ribbon of the port where it stops,
are the four strips of a cut, as far as the parameters are concerned.

## Main results

* `Skein.RibbonSurgery.IsPortLine.exists_cut`: the lengths and the returns of the four strips of
  a port line, with all clauses of `Skein.RibbonSurgery.IsRibbonCut` which speak of parameters.
-/

open Set

noncomputable section

namespace Skein

namespace RibbonSurgery

open KRel

variable {n m : ℕ} {k : Fin 4 → Fin n ⊕ Fin m} {τ ε lam : Fin 4 → ℝ}

/-- The parameter of a strip near its port, as a parameter of the ribbon of the port. -/
theorem portParam_nine_fourths_add (τ ε : Fin 4 → ℝ) {lam : Fin 4 → ℝ} (d : Fin 4)
    (hlam : lam d ≠ 0) (ξ : ℝ) : portParam τ ε lam d (9 / 4 + ξ / lam d) = τ d + ε d * ξ := by
  unfold portParam
  field_simp
  ring

/-- **The four strips of a port line.**  For the parameters of the two ribbons of a crossing,
read from its four ports, there are lengths `L` and returns `π` of the four strips which leave
the crossing, with all the properties of a cut which speak of parameters only: the strips stay in
their components; a strip ends at an end of an arc or comes back to another port, as the strip of
that port backwards; two strips have a common parameter only if they are equal or reverse to each
other; a parameter of a strip is a parameter of the ribbons exactly near the port and near the
port of return; and the strips cover the parameters off the ribbons of the components with a
port.  If the two ribbons lie on one component, a strip joins a port of the first ribbon to a
port of the second; if they lie on two different arcs, no strip comes back. -/
theorem IsPortLine.exists_cut (h : IsPortLine k τ ε lam) :
    ∃ (L : Fin 4 → ℝ) (π : Fin 4 → Option (Fin 4)),
      (∀ d ξ, -(3 * lam d / 4) ≤ ξ → ξ ≤ L d →
        τ d + ε d * ξ ∈ coreDom (n := n) (m := m) (k d)) ∧
      (∀ d, 3 * lam d / 4 < L d) ∧
      (∀ d, π d = none →
        ∃ j, k d = Sum.inr j ∧ (τ d + ε d * L d = 0 ∨ τ d + ε d * L d = 1)) ∧
      (∀ d d', π d = some d' → d' ≠ d ∧ π d' = some d ∧ k d' = k d ∧ ε d' = -ε d ∧
        L d' = L d ∧ 3 * lam d / 4 + 3 * lam d' / 4 < L d ∧
        SameParam (k d) (k d) (τ d') (τ d + ε d * L d)) ∧
      (∀ d d' ξ ξ', ξ ∈ Icc 0 (L d) → ξ' ∈ Icc 0 (L d') →
        SameParam (k d) (k d') (τ d + ε d * ξ) (τ d' + ε d' * ξ') →
        (d = d' ∧ ξ = ξ') ∨ (π d = some d' ∧ ξ' = L d - ξ)) ∧
      (∀ d ξ, ξ ∈ Icc 0 (L d) → (τ d + ε d * ξ ∈ ribbonParams k τ ε lam (k d) ↔
        ξ ≤ 3 * lam d / 4 ∨ ∃ d', π d = some d' ∧ L d - 3 * lam d' / 4 ≤ ξ)) ∧
      (∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, (∃ d, k d = x) →
        s ∉ ribbonParams k τ ε lam x →
        ∃ d ξ, ξ ∈ Icc 0 (L d) ∧ SameParam x (k d) s (τ d + ε d * ξ)) ∧
      (k 0 = k 1 → π 0 = some 1 ∨ π 0 = some 3 ∨ π 2 = some 1 ∨ π 2 = some 3) ∧
      (k 0 ≠ k 1 → (∃ j, k 0 = Sum.inr j) → (∃ j, k 1 = Sum.inr j) → ∀ d, π d = none) := by
  obtain ⟨ℓ, π, hrun⟩ := h.exists_isRunSystem
  have hlam := h.lam_pos
  -- the lengths of the strips
  obtain ⟨L, hLnone, hLsome⟩ : ∃ L : Fin 4 → ℝ, (∀ d, π d = none → L d = 3 * lam d / 4 + ℓ d) ∧
      ∀ d d', π d = some d' → L d = 3 * lam d / 4 + ℓ d + 3 * lam d' / 4 :=
    ⟨fun d => 3 * lam d / 4 + ℓ d + (π d).elim 0 fun d' => 3 * lam d' / 4,
      fun d hd => by simp [hd], fun d d' hd => by simp [hd]⟩
  have hLge : ∀ d, 3 * lam d / 4 + ℓ d ≤ L d := by
    intro d
    rcases hπ : π d with _ | d'
    · rw [hLnone d hπ]
    · rw [hLsome d d' hπ]
      linarith [hlam d']
  -- near its port a strip is on its ribbon
  have hrib : ∀ d ξ, -(3 * lam d / 4) ≤ ξ → ξ ≤ 3 * lam d / 4 →
      9 / 4 + ξ / lam d ∈ Icc (3 / 2 : ℝ) 3 := by
    intro d ξ h1 h2
    have h4 : -(3 / 4) ≤ ξ / lam d := by
      rw [le_div_iff₀ (hlam d)]
      linarith
    have h5 : ξ / lam d ≤ 3 / 4 := by
      rw [div_le_iff₀ (hlam d)]
      linarith
    exact ⟨by linarith, by linarith⟩
  -- near its port of return a strip is on the ribbon of that port
  have hfar : ∀ d d', π d = some d' → ∀ ξ, 3 * lam d / 4 + ℓ d ≤ ξ → ξ ≤ L d →
      9 / 4 + (L d - ξ) / lam d' ∈ Icc (9 / 4 : ℝ) 3 ∧
      SameParam (k d) (k d') (τ d + ε d * ξ)
        (portParam τ ε lam d' (9 / 4 + (L d - ξ) / lam d')) := by
    intro d d' hd ξ h1 h2
    obtain ⟨hε, -, -, hsame⟩ := hrun.returns d d' hd
    rw [hLsome d d' hd] at h2 ⊢
    have h4 : 0 ≤ (3 * lam d / 4 + ℓ d + 3 * lam d' / 4 - ξ) / lam d' :=
      div_nonneg (by linarith) (hlam d').le
    have h5 : (3 * lam d / 4 + ℓ d + 3 * lam d' / 4 - ξ) / lam d' ≤ 3 / 4 := by
      rw [div_le_iff₀ (hlam d')]
      linarith
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    have hs := hsame.add_right (ε d * (ξ - 3 * lam d / 4 - ℓ d))
    have e1 : portParam τ ε lam d 3 + ε d * ℓ d + ε d * (ξ - 3 * lam d / 4 - ℓ d) =
        τ d + ε d * ξ := by
      rw [add_mul_eq_portParam_three]
      ring
    have e2 : portParam τ ε lam d' 3 + ε d * (ξ - 3 * lam d / 4 - ℓ d) =
        portParam τ ε lam d' (9 / 4 + (3 * lam d / 4 + ℓ d + 3 * lam d' / 4 - ξ) / lam d') := by
      rw [portParam_nine_fourths_add τ ε d' (hlam d').ne', add_mul_eq_portParam_three, hε]
      ring
    rwa [e1, e2] at hs
  -- between, a strip is off the ribbons and inside its component
  have hmid : ∀ d ξ, 3 * lam d / 4 < ξ → ξ < 3 * lam d / 4 + ℓ d →
      τ d + ε d * ξ ∉ ribbonParams k τ ε lam (k d) ∧
        τ d + ε d * ξ ∈ coreDom (n := n) (m := m) (k d) := by
    intro d ξ h1 h2
    rw [add_mul_eq_portParam_three]
    have hη : ξ - 3 * lam d / 4 ∈ Ioo 0 (ℓ d) := ⟨by linarith, by linarith⟩
    refine ⟨hrun.notMem d _ hη, ?_⟩
    rcases hk : k d with i | j
    · exact mem_univ _
    · exact Ioo_subset_Icc_self (hrun.mem_Ioo d j hk _ hη)
  -- a strip which does not come back ends at an end of an arc, off the ribbons
  have hend : ∀ d, π d = none →
      ∃ j, k d = Sum.inr j ∧ (τ d + ε d * L d = 0 ∨ τ d + ε d * L d = 1) := by
    intro d hd
    obtain ⟨j, hj, hstop⟩ := hrun.terminal d hd
    refine ⟨j, hj, ?_⟩
    rw [add_mul_eq_portParam_three, hLnone d hd]
    have e : 3 * lam d / 4 + ℓ d - 3 * lam d / 4 = ℓ d := by ring
    rwa [e]
  have hendnot : ∀ d, π d = none → τ d + ε d * L d ∉ ribbonParams k τ ε lam (k d) := by
    intro d hd hmem
    obtain ⟨j, hj, hstop⟩ := hend d hd
    rw [hj] at hmem
    have hIoo := h.mem_Ioo_of_mem_ribbonParams hmem
    rcases hstop with h0 | h1
    · linarith [hIoo.1]
    · linarith [hIoo.2]
  -- the ribbon parameters of the strips
  have hball : ∀ d ξ, ξ ∈ Icc 0 (L d) → (τ d + ε d * ξ ∈ ribbonParams k τ ε lam (k d) ↔
      ξ ≤ 3 * lam d / 4 ∨ ∃ d', π d = some d' ∧ L d - 3 * lam d' / 4 ≤ ξ) := by
    intro d ξ hξ
    constructor
    · intro hmem
      by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2⟩ := hcon
      rcases hπ : π d with _ | d'
      · rcases eq_or_lt_of_le hξ.2 with heq | hlt
        · rw [heq] at hmem
          exact hendnot d hπ hmem
        · rw [hLnone d hπ] at hlt
          exact (hmid d ξ h1 hlt).1 hmem
      · have h3 := h2 d' hπ
        rw [hLsome d d' hπ] at h3
        exact (hmid d ξ h1 (by linarith)).1 hmem
    · rintro (h1 | ⟨d', hd, h1⟩)
      · rw [← portParam_nine_fourths_add τ ε d (hlam d).ne']
        have h2 := hrib d ξ (by linarith [hξ.1, hlam d]) h1
        exact portParam_mem_ribbonParams k τ ε lam d ⟨by linarith [h2.1], h2.2⟩
      · obtain ⟨hmem, hsame⟩ :=
          hfar d d' hd ξ (by rw [hLsome d d' hd] at h1; linarith) hξ.2
        exact mem_ribbonParams_of_sameParam hsame
          (portParam_mem_ribbonParams k τ ε lam d' ⟨by linarith [hmem.1], hmem.2⟩)
  refine ⟨L, π, ?_, ?_, hend, ?_, ?_, hball, ?_, hrun.exists_returns_of_eq h,
    fun h01 h0 h1 d => hrun.eq_none_of_ne h h01 h0 h1 d⟩
  · -- the strips stay in their components
    intro d ξ h1 h2
    by_cases hξ : ξ ≤ 3 * lam d / 4
    · rw [← portParam_nine_fourths_add τ ε d (hlam d).ne']
      have h3 := hrib d ξ h1 hξ
      exact h.portParam_mem_coreDom d ⟨by linarith [h3.1], h3.2⟩
    push Not at hξ
    by_cases hξ' : ξ < 3 * lam d / 4 + ℓ d
    · exact (hmid d ξ hξ hξ').2
    push Not at hξ'
    rcases hπ : π d with _ | d'
    · have heq : ξ = L d := le_antisymm h2 (by rw [hLnone d hπ]; exact hξ')
      obtain ⟨j, hj, hstop⟩ := hend d hπ
      rw [heq, hj, coreDom_inr]
      rcases hstop with h0 | h1
      · rw [h0]
        exact ⟨le_rfl, zero_le_one⟩
      · rw [h1]
        exact ⟨zero_le_one, le_rfl⟩
    · obtain ⟨hmem, hsame⟩ := hfar d d' hπ ξ hξ' h2
      exact hsame.mem_coreDom (h.portParam_mem_coreDom d' ⟨by linarith [hmem.1], hmem.2⟩)
  · -- the strips are longer than their parts on the ribbons
    intro d
    linarith [hLge d, hrun.pos d]
  · -- a strip which comes back
    intro d d' hd
    obtain ⟨hε, hsymm, hlen, hsame⟩ := hrun.returns d d' hd
    have hk : k d' = k d := hsame.1.symm
    refine ⟨?_, hsymm, hk, hε, ?_, ?_, ?_⟩
    · rintro rfl
      have h1 := h.eps_mul_eps d'
      have h0 : ε d' = 0 := by linarith
      rw [h0] at h1
      norm_num at h1
    · rw [hLsome d' d hsymm, hLsome d d' hd, hlen]
      ring
    · rw [hLsome d d' hd]
      linarith [hrun.pos d]
    · obtain ⟨-, hs⟩ := hfar d d' hd (L d) (hLge d) le_rfl
      rw [sub_self, zero_div, add_zero] at hs
      have e : portParam τ ε lam d' (9 / 4) = τ d' := by
        unfold portParam
        ring
      rw [e] at hs
      have hs' := hs.symm
      rwa [hk] at hs'
  · -- common parameters of two strips
    intro d d' ξ ξ' hξ hξ' hsame
    by_cases hB : τ d + ε d * ξ ∈ ribbonParams k τ ε lam (k d)
    · -- on the ribbons
      have hB' : τ d' + ε d' * ξ' ∈ ribbonParams k τ ε lam (k d') :=
        mem_ribbonParams_of_sameParam hsame.symm hB
      have hrep : ∀ d ξ, ξ ∈ Icc 0 (L d) → τ d + ε d * ξ ∈ ribbonParams k τ ε lam (k d) →
          ∃ D r, r ∈ Icc (9 / 4 : ℝ) 3 ∧
            SameParam (k d) (k D) (τ d + ε d * ξ) (portParam τ ε lam D r) ∧
            ((D = d ∧ r = 9 / 4 + ξ / lam d) ∨
              (π d = some D ∧ r = 9 / 4 + (L d - ξ) / lam D)) := by
        intro d ξ hξ hmem
        rcases (hball d ξ hξ).1 hmem with h1 | ⟨D, hD, h1⟩
        · refine ⟨d, 9 / 4 + ξ / lam d, ⟨?_, (hrib d ξ (by linarith [hξ.1, hlam d]) h1).2⟩, ?_,
            Or.inl ⟨rfl, rfl⟩⟩
          · have := div_nonneg hξ.1 (hlam d).le
            linarith
          · rw [portParam_nine_fourths_add τ ε d (hlam d).ne']
            exact SameParam.rfl
        · obtain ⟨hmem', hsame'⟩ :=
            hfar d D hD ξ (by rw [hLsome d D hD] at h1; linarith) hξ.2
          exact ⟨D, _, hmem', hsame', Or.inr ⟨hD, rfl⟩⟩
      obtain ⟨D, r, hr4, hs1, hD⟩ := hrep d ξ hξ hB
      obtain ⟨D', r', hr4', hs1', hD'⟩ := hrep d' ξ' hξ' hB'
      have hs2 : SameParam (k D) (k D') (portParam τ ε lam D r) (portParam τ ε lam D' r') :=
        (hs1.symm.trans hsame).trans hs1'
      rcases h.inj D D' r r' ⟨by linarith [hr4.1], hr4.2⟩ ⟨by linarith [hr4'.1], hr4'.2⟩ hs2
        with ⟨hDD, hrr⟩ | ⟨-, hrr⟩
      swap
      · linarith [hr4.1, hr4'.1]
      subst hDD
      rcases hD with ⟨hd, hr⟩ | ⟨hD, hr⟩ <;> rcases hD' with ⟨hd', hr'⟩ | ⟨hD', hr'⟩
      · -- both near their ports
        subst hd
        subst hd'
        refine Or.inl ⟨rfl, ?_⟩
        rw [hr, hr'] at hrr
        exact (div_left_inj' (hlam D).ne').1 (add_left_cancel hrr)
      · -- the first near its port, the second near its port of return
        subst hd
        obtain ⟨-, hsymm, hlen, -⟩ := hrun.returns d' D hD'
        refine Or.inr ⟨hsymm, ?_⟩
        rw [hr, hr'] at hrr
        have h1 := (div_left_inj' (hlam D).ne').1 (add_left_cancel hrr)
        rw [hLsome D d' hsymm]
        rw [hLsome d' D hD'] at h1
        linarith
      · -- the first near its port of return, the second near its port
        subst hd'
        refine Or.inr ⟨hD, ?_⟩
        rw [hr, hr'] at hrr
        have h1 := (div_left_inj' (hlam D).ne').1 (add_left_cancel hrr)
        linarith
      · -- both near their ports of return
        have h1 := (hrun.returns d D hD).2.1
        have h2 := (hrun.returns d' D hD').2.1
        rw [h1] at h2
        obtain rfl : d = d' := by simpa using h2
        refine Or.inl ⟨rfl, ?_⟩
        rw [hr, hr'] at hrr
        have h3 := (div_left_inj' (hlam D).ne').1 (add_left_cancel hrr)
        linarith
    · -- off the ribbons
      have hB' : τ d' + ε d' * ξ' ∉ ribbonParams k τ ε lam (k d') := fun hmem =>
        hB (mem_ribbonParams_of_sameParam hsame hmem)
      have hpos : ∀ d ξ, ξ ∈ Icc 0 (L d) → τ d + ε d * ξ ∉ ribbonParams k τ ε lam (k d) →
          ξ - 3 * lam d / 4 ∈ Ioc 0 (ℓ d) := by
        intro d ξ hξ hnot
        have hn := mt (hball d ξ hξ).2 hnot
        push Not at hn
        refine ⟨by linarith [hn.1], ?_⟩
        rcases hπ : π d with _ | d₁
        · have h1 := hξ.2
          rw [hLnone d hπ] at h1
          linarith
        · have h1 := hn.2 d₁ hπ
          rw [hLsome d d₁ hπ] at h1
          linarith
      have hη := hpos d ξ hξ hB
      have hη' := hpos d' ξ' hξ' hB'
      rw [add_mul_eq_portParam_three τ ε lam d, add_mul_eq_portParam_three τ ε lam d'] at hsame
      rw [add_mul_eq_portParam_three] at hB
      rcases hrun.eq_or_returns_of_sameParam h hη hη' hB hsame with ⟨hd, h1⟩ | ⟨hd, h1⟩
      · subst hd
        exact Or.inl ⟨rfl, by linarith⟩
      · refine Or.inr ⟨hd, ?_⟩
        rw [hLsome d d' hd]
        linarith
  · -- the strips cover the parameters off the ribbons
    intro x s hs hx hnot
    obtain ⟨d, η, hη, hsame⟩ := hrun.exists_sameParam_run h hs hx hnot
    refine ⟨d, η + 3 * lam d / 4, ⟨by linarith [hη.1, hlam d], by linarith [hη.2, hLge d]⟩, ?_⟩
    rw [add_mul_eq_portParam_three]
    have e : η + 3 * lam d / 4 - 3 * lam d / 4 = η := by ring
    rwa [e]

end RibbonSurgery

end Skein
