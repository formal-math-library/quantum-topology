/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.PortLineCut

/-!
# The runs of a port line meet only in themselves

The runs from the four ports of a port line (`Skein.RibbonSurgery.IsRunSystem`) have a common
parameter off the ribbons only if they are one run, at the same place, or two runs which are
reverse to each other (`Skein.RibbonSurgery.IsRunSystem.eq_or_returns_of_sameParam`).

Two runs of the same direction through one point continue each other backwards to the ribbons:
the shorter way back ends at a port, which is then a parameter of a ribbon inside the other run,
unless the two ways back have the same length, and then the two ports are equal.  If the runs
have opposite directions, the port of the second run is the point at which the first run
arrives after the sum of the two lengths; since the first run is off the ribbons before it
stops and stops at an end of an arc or at a port, it stops exactly there.
-/

open Set

noncomputable section

namespace Skein

namespace RibbonSurgery

open KRel

variable {n m : ℕ} {k : Fin 4 → Fin n ⊕ Fin m} {τ ε lam ℓ : Fin 4 → ℝ}
  {π : Fin 4 → Option (Fin 4)}

namespace IsRunSystem

/-- Two runs of the same direction with a common parameter are one run, at the same place. -/
theorem eq_of_sameParam_of_eps_eq (hr : IsRunSystem k τ ε lam ℓ π) (h : IsPortLine k τ ε lam)
    {d d' : Fin 4} {η η' : ℝ} (hη : η ∈ Ioc 0 (ℓ d)) (hη' : η' ∈ Ioc 0 (ℓ d'))
    (hε : ε d' = ε d)
    (hsame : SameParam (k d) (k d') (portParam τ ε lam d 3 + ε d * η)
      (portParam τ ε lam d' 3 + ε d' * η')) : d = d' ∧ η = η' := by
  have h3 : (3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
  rcases lt_trichotomy η η' with hlt | heq | hlt
  · -- the port `d` would lie inside the run from `d'`
    exfalso
    have hback : SameParam (k d) (k d') (portParam τ ε lam d 3)
        (portParam τ ε lam d' 3 + ε d' * (η' - η)) := by
      have e1 : portParam τ ε lam d 3 + ε d * η + -(ε d * η) = portParam τ ε lam d 3 := by ring
      have e2 : portParam τ ε lam d' 3 + ε d' * η' + -(ε d * η) =
          portParam τ ε lam d' 3 + ε d' * (η' - η) := by
        rw [hε]
        ring
      simpa only [e1, e2] using hsame.add_right (-(ε d * η))
    exact hr.notMem d' (η' - η) ⟨by linarith, by linarith [hη.1, hη'.2]⟩
      (mem_ribbonParams_of_sameParam hback.symm (portParam_mem_ribbonParams k τ ε lam d h3))
  · -- the two ports are the same point of a ribbon
    have hports : SameParam (k d) (k d') (portParam τ ε lam d 3) (portParam τ ε lam d' 3) := by
      have e1 : portParam τ ε lam d 3 + ε d * η + -(ε d * η) = portParam τ ε lam d 3 := by ring
      have e2 : portParam τ ε lam d' 3 + ε d' * η' + -(ε d * η) = portParam τ ε lam d' 3 := by
        rw [hε, heq]
        ring
      simpa only [e1, e2] using hsame.add_right (-(ε d * η))
    rcases h.inj d d' 3 3 h3 h3 hports with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact ⟨h1, heq⟩
    · norm_num at h1
  · -- the port `d'` would lie inside the run from `d`
    exfalso
    have hback : SameParam (k d) (k d') (portParam τ ε lam d 3 + ε d * (η - η'))
        (portParam τ ε lam d' 3) := by
      have e1 : portParam τ ε lam d 3 + ε d * η + -(ε d * η') =
          portParam τ ε lam d 3 + ε d * (η - η') := by ring
      have e2 : portParam τ ε lam d' 3 + ε d' * η' + -(ε d * η') = portParam τ ε lam d' 3 := by
        rw [hε]
        ring
      simpa only [e1, e2] using hsame.add_right (-(ε d * η'))
    exact hr.notMem d (η - η') ⟨by linarith, by linarith [hη'.1, hη.2]⟩
      (mem_ribbonParams_of_sameParam hback (portParam_mem_ribbonParams k τ ε lam d' h3))

/-- Two runs of opposite directions with a common parameter off the ribbons are reverse to each
other. -/
theorem returns_of_sameParam_of_eps_eq_neg (hr : IsRunSystem k τ ε lam ℓ π)
    (h : IsPortLine k τ ε lam) {d d' : Fin 4} {η η' : ℝ} (hη : η ∈ Ioc 0 (ℓ d))
    (hη' : η' ∈ Ioc 0 (ℓ d')) (hε : ε d' = -ε d)
    (hnot : portParam τ ε lam d 3 + ε d * η ∉ ribbonParams k τ ε lam (k d))
    (hsame : SameParam (k d) (k d') (portParam τ ε lam d 3 + ε d * η)
      (portParam τ ε lam d' 3 + ε d' * η')) : π d = some d' ∧ η' = ℓ d - η := by
  have h3 : (3 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
  have hℓ := hr.pos d
  -- the port `d'` is the point of the run from `d` at `η + η'`
  have hsum : SameParam (k d) (k d') (portParam τ ε lam d 3 + ε d * (η + η'))
      (portParam τ ε lam d' 3) := by
    have e1 : portParam τ ε lam d 3 + ε d * η + ε d * η' =
        portParam τ ε lam d 3 + ε d * (η + η') := by ring
    have e2 : portParam τ ε lam d' 3 + ε d' * η' + ε d * η' = portParam τ ε lam d' 3 := by
      rw [hε]
      ring
    simpa only [e1, e2] using hsame.add_right (ε d * η')
  -- the point where the run from `d` stops, seen from the port `d'`
  have hstop : SameParam (k d) (k d') (portParam τ ε lam d 3 + ε d * ℓ d)
      (portParam τ ε lam d' 3 + ε d' * (η + η' - ℓ d)) := by
    have e1 : portParam τ ε lam d 3 + ε d * η + ε d * (ℓ d - η) =
        portParam τ ε lam d 3 + ε d * ℓ d := by ring
    have e2 : portParam τ ε lam d' 3 + ε d' * η' + ε d * (ℓ d - η) =
        portParam τ ε lam d' 3 + ε d' * (η + η' - ℓ d) := by
      rw [hε]
      ring
    simpa only [e1, e2] using hsame.add_right (ε d * (ℓ d - η))
  have hport' : portParam τ ε lam d' 3 ∈ ribbonParams k τ ε lam (k d') :=
    portParam_mem_ribbonParams k τ ε lam d' h3
  rcases lt_trichotomy (η + η') (ℓ d) with hlt | heq | hlt
  · -- the port `d'` would lie inside the run from `d`
    exfalso
    exact hr.notMem d (η + η') ⟨by linarith [hη.1, hη'.1], hlt⟩
      (mem_ribbonParams_of_sameParam hsum hport')
  · -- the run from `d` stops at the port `d'`
    rw [heq] at hsum
    rcases hπ : π d with _ | d''
    · exfalso
      obtain ⟨j, hj, hend⟩ := hr.terminal d hπ
      have hj' : k d' = Sum.inr j := by rw [← hsame.1, hj]
      rw [hj] at hsum
      have hmem := h.mem_Ioo d' j hj' 3 h3
      rw [← hsum.eq_of_inr] at hmem
      rcases hend with h0 | h1
      · exact hmem.1.ne' h0
      · exact hmem.2.ne h1
    · obtain ⟨-, -, -, hret⟩ := hr.returns d d'' hπ
      rcases h.inj d' d'' 3 3 h3 h3 (hsum.symm.trans hret) with ⟨h1, -⟩ | ⟨-, h1⟩
      · exact ⟨by rw [h1], by linarith⟩
      · norm_num at h1
  · -- the run from `d` would stop inside the run from `d'`, or at the given parameter
    exfalso
    have hpos : 0 < η + η' - ℓ d := by linarith
    rcases hπ : π d with _ | d''
    · obtain ⟨j, hj, hend⟩ := hr.terminal d hπ
      have hj' : k d' = Sum.inr j := by rw [← hsame.1, hj]
      have hP := h.mem_Ioo d j hj 3 h3
      have hP' := h.mem_Ioo d' j hj' 3 h3
      rw [hj] at hstop
      have hE := hstop.eq_of_inr
      rw [hε] at hE
      rcases h.eps_eq d with h1 | h1 <;> rw [h1] at hE hend <;> rcases hend with h0 | h0 <;>
        linarith [hP.1, hP.2, hP'.1, hP'.2]
    · obtain ⟨-, -, -, hret⟩ := hr.returns d d'' hπ
      have hribbon : portParam τ ε lam d 3 + ε d * ℓ d ∈ ribbonParams k τ ε lam (k d) :=
        mem_ribbonParams_of_sameParam hret (portParam_mem_ribbonParams k τ ε lam d'' h3)
      have hηlt : η < ℓ d := by
        rcases hη.2.eq_or_lt with h1 | h1
        · rw [h1] at hnot
          exact absurd hribbon hnot
        · exact h1
      exact hr.notMem d' (η + η' - ℓ d) ⟨hpos, by linarith [hη'.2]⟩
        (mem_ribbonParams_of_sameParam hstop.symm hribbon)

/-- **Runs meet only in themselves.**  Two runs have a common parameter off the ribbons only if
they are one run, at the same place, or reverse to each other. -/
theorem eq_or_returns_of_sameParam (hr : IsRunSystem k τ ε lam ℓ π) (h : IsPortLine k τ ε lam)
    {d d' : Fin 4} {η η' : ℝ} (hη : η ∈ Ioc 0 (ℓ d)) (hη' : η' ∈ Ioc 0 (ℓ d'))
    (hnot : portParam τ ε lam d 3 + ε d * η ∉ ribbonParams k τ ε lam (k d))
    (hsame : SameParam (k d) (k d') (portParam τ ε lam d 3 + ε d * η)
      (portParam τ ε lam d' 3 + ε d' * η')) :
    (d = d' ∧ η = η') ∨ (π d = some d' ∧ η' = ℓ d - η) := by
  have hε : ε d' = ε d ∨ ε d' = -ε d := by
    rcases h.eps_eq d with h1 | h1 <;> rcases h.eps_eq d' with h2 | h2 <;> rw [h1, h2] <;> simp
  rcases hε with hε | hε
  · exact Or.inl (hr.eq_of_sameParam_of_eps_eq h hη hη' hε hsame)
  · exact Or.inr (hr.returns_of_sameParam_of_eps_eq_neg h hη hη' hε hnot hsame)

end IsRunSystem

end RibbonSurgery

end Skein
