/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.PortLineCut

/-!
# The runs of a port line cover the outside of the ribbons

On a component which carries a port of a port line, every parameter off the ribbons lies on one
of the runs from the four ports (`Skein.RibbonSurgery.IsRunSystem.exists_sameParam_run`).

The parameters of the ribbons on the component form a closed set.  From a parameter off the
ribbons go back to the nearest parameter of the ribbons below it; on an arc there may be none,
and then go forward to the nearest one above.  The parameter reached is approached from off the
ribbons, so it is the point where a ribbon leaves the ball through a port, and the stretch
between it and the given parameter is the beginning of the run from that port: the run stops
only at a parameter of the ribbons or at an end of an arc, and the stretch contains neither.
-/

open Set

noncomputable section

namespace Skein

namespace RibbonSurgery

open KRel

variable {n m : ℕ} {k : Fin 4 → Fin n ⊕ Fin m} {τ ε lam ℓ : Fin 4 → ℝ}
  {π : Fin 4 → Option (Fin 4)}

namespace IsRunSystem

/-- A stretch of parameters of a component which starts at a parameter of the ribbons and is off
the ribbons afterwards is the beginning of a run. -/
theorem exists_le_sameParam_of_forall_notMem (hr : IsRunSystem k τ ε lam ℓ π)
    (h : IsPortLine k τ ε lam) {x : Fin n ⊕ Fin m} {u σ η : ℝ} (hσ : |σ| = 1) (hη : 0 < η)
    (hu : u ∈ ribbonParams k τ ε lam x)
    (hfree : ∀ ζ ∈ Ioc 0 η, u + σ * ζ ∉ ribbonParams k τ ε lam x)
    (hdom : u + σ * η ∈ coreDom (n := n) (m := m) x) :
    ∃ d, η ≤ ℓ d ∧ SameParam x (k d) (u + σ * η) (portParam τ ε lam d 3 + ε d * η) := by
  have h3 : (3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
  -- the stretch starts where a ribbon leaves the ball
  obtain ⟨d, hε, hsame⟩ := h.exists_portParam_three_of_forall_exists_notMem hσ hu (by
    intro δ hδ
    have hmin : 0 < min δ η := lt_min hδ hη
    exact ⟨min δ η / 2, ⟨by linarith, by linarith [min_le_left δ η]⟩,
      hfree _ ⟨by linarith, by linarith [min_le_right δ η]⟩⟩)
  refine ⟨d, ?_, by rw [hε]; exact hsame.add_right (σ * η)⟩
  -- the run does not stop inside the stretch
  by_contra hlt
  rw [not_le] at hlt
  have hℓ := hr.pos d
  have hsameℓ : SameParam x (k d) (u + σ * ℓ d) (portParam τ ε lam d 3 + ε d * ℓ d) := by
    rw [hε]
    exact hsame.add_right (σ * ℓ d)
  rcases hπ : π d with _ | d'
  · -- not at an end of an arc
    obtain ⟨j, hj, hend⟩ := hr.terminal d hπ
    obtain rfl : x = Sum.inr j := hsame.1.trans hj
    rw [← hsameℓ.eq_of_inr] at hend
    have hu' := h.mem_Ioo_of_mem_ribbonParams hu
    rw [coreDom_inr] at hdom
    rcases eq_or_eq_neg_of_abs_eq hσ with h1 | h1 <;> rw [h1] at hend hdom <;>
      rcases hend with h0 | h0 <;> linarith [hu'.1, hu'.2, hdom.1, hdom.2]
  · -- not at a ribbon
    exact hfree (ℓ d) ⟨hℓ, hlt.le⟩ (mem_ribbonParams_of_sameParam
      (hsameℓ.trans (hr.returns d d' hπ).2.2.2) (portParam_mem_ribbonParams k τ ε lam d' h3))

/-- **The runs cover the outside of the ribbons.**  On a component which carries a port, every
parameter off the ribbons lies on a run. -/
theorem exists_sameParam_run (hr : IsRunSystem k τ ε lam ℓ π) (h : IsPortLine k τ ε lam)
    {x : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) x) (hx : ∃ d, k d = x)
    (hnot : s ∉ ribbonParams k τ ε lam x) :
    ∃ d, ∃ η ∈ Ioc 0 (ℓ d), SameParam x (k d) s (portParam τ ε lam d 3 + ε d * η) := by
  have h3 : (3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
  have hcl : IsClosed (ribbonParams k τ ε lam x) := isClosed_ribbonParams k τ ε lam x
  obtain ⟨d₀, rfl⟩ := hx
  have hp₀ : portParam τ ε lam d₀ 3 ∈ ribbonParams k τ ε lam (k d₀) :=
    portParam_mem_ribbonParams k τ ε lam d₀ h3
  by_cases hlow : (ribbonParams k τ ε lam (k d₀) ∩ Iic s).Nonempty
  · -- the nearest parameter of the ribbons below
    have hbdd : BddAbove (ribbonParams k τ ε lam (k d₀) ∩ Iic s) := ⟨s, fun _ hv => hv.2⟩
    have hu := (hcl.inter isClosed_Iic).csSup_mem hlow hbdd
    set u := sSup (ribbonParams k τ ε lam (k d₀) ∩ Iic s) with hudef
    have hlt : u < s := lt_of_le_of_ne hu.2 fun heq => hnot (heq ▸ hu.1)
    obtain ⟨d, hle, hsame⟩ := hr.exists_le_sameParam_of_forall_notMem h (σ := 1) (η := s - u)
      (by norm_num) (by linarith) hu.1
      (fun ζ hζ hmem => by
        have := le_csSup hbdd (show u + 1 * ζ ∈ ribbonParams k τ ε lam (k d₀) ∩ Iic s from
          ⟨hmem, by simp only [mem_Iic]; linarith [hζ.2]⟩)
        linarith [hζ.1])
      (by rwa [one_mul, add_sub_cancel])
    rw [one_mul, add_sub_cancel] at hsame
    exact ⟨d, s - u, ⟨by linarith, hle⟩, hsame⟩
  · -- there is none: the component is an arc; the nearest parameter of the ribbons above
    have habove : ∀ v ∈ ribbonParams k τ ε lam (k d₀), s < v := fun v hv =>
      not_le.1 fun hle => hlow ⟨v, hv, hle⟩
    rcases hk : k d₀ with i | j
    · exfalso
      have hmem : portParam τ ε lam d₀ 3 + (⌊s - portParam τ ε lam d₀ 3⌋ : ℤ) ∈
          ribbonParams k τ ε lam (k d₀) := by
        refine mem_ribbonParams_of_sameParam (x' := k d₀) ?_ hp₀
        rw [hk]
        exact (sameParam_add_intCast i _ _).symm
      have := habove _ hmem
      linarith [Int.floor_le (s - portParam τ ε lam d₀ 3)]
    · rw [← hk]
      have hbdd : BddBelow (ribbonParams k τ ε lam (k d₀)) := ⟨s, fun v hv => (habove v hv).le⟩
      have hu := hcl.csInf_mem ⟨_, hp₀⟩ hbdd
      set u := sInf (ribbonParams k τ ε lam (k d₀)) with hudef
      have hlt : s < u := habove u hu
      obtain ⟨d, hle, hsame⟩ := hr.exists_le_sameParam_of_forall_notMem h (σ := -1) (η := u - s)
        (by norm_num) (by linarith) hu
        (fun ζ hζ hmem => by
          have := csInf_le hbdd hmem
          linarith [hζ.1])
        (by rwa [neg_one_mul, ← sub_eq_add_neg, sub_sub_cancel])
      rw [neg_one_mul, ← sub_eq_add_neg, sub_sub_cancel] at hsame
      exact ⟨d, u - s, ⟨by linarith, hle⟩, hsame⟩

end IsRunSystem

end RibbonSurgery

end Skein
