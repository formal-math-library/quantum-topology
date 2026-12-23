/-
Smooth inverses of functions of the line.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation

/-!
# Smooth inverses of functions of the line

A smooth surjective function of the line whose derivative vanishes nowhere is monotone or antitone
and has a smooth inverse.
-/

open scoped ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace KRel

/-- The derivative of a smooth function of the line which vanishes nowhere has one sign. -/
theorem forall_deriv_pos_or_forall_deriv_neg {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hh' : ∀ y, deriv h y ≠ 0) : (∀ y, 0 < deriv h y) ∨ ∀ y, deriv h y < 0 := by
  have hcont : Continuous (deriv h) := hh.continuous_deriv (by simp)
  by_contra hne
  rw [not_or, not_forall, not_forall] at hne
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hne
  obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨a, not_lt.1 ha⟩ ⟨b, not_lt.1 hb⟩
  exact hh' c hc

/-- A smooth surjective function of the line with nowhere vanishing derivative has a smooth
inverse, and the derivatives of both have one sign `ε`. -/
theorem exists_contDiff_inverse {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hh' : ∀ y, deriv h y ≠ 0)
    (hhsurj : Surjective h) :
    ∃ (hinv : ℝ → ℝ) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧ ContDiff ℝ ∞ hinv ∧ (∀ z, h (hinv z) = z) ∧
      (∀ y, hinv (h y) = y) ∧ (∀ y, 0 < ε * deriv h y) ∧ ∀ z, 0 < ε * deriv hinv z := by
  rcases forall_deriv_pos_or_forall_deriv_neg hh hh' with hpos | hneg
  · refine ⟨(MonotoneInterpolation.homeomorph h hpos hhsurj).symm, 1, Or.inl rfl,
      MonotoneInterpolation.contDiff_homeomorph_symm hh hpos hhsurj,
      fun z => (MonotoneInterpolation.homeomorph h hpos hhsurj).apply_symm_apply z,
      fun y => (MonotoneInterpolation.homeomorph h hpos hhsurj).symm_apply_apply y,
      fun y => by rw [one_mul]; exact hpos y, fun z => ?_⟩
    rw [one_mul, MonotoneInterpolation.homeomorph_symm_eq_invFun]
    exact MonotoneInterpolation.deriv_invFun_pos hh hpos (hhsurj z)
  · have hφ : ContDiff ℝ ∞ fun y => -h y := hh.neg
    have hd : ∀ t, 0 < deriv (fun y => -h y) t := fun t => by
      rw [deriv.fun_neg]
      exact neg_pos.2 (hneg t)
    have hsurj : Surjective fun y => -h y := fun z => by
      obtain ⟨y, hy⟩ := hhsurj (-z)
      exact ⟨y, by simp [hy]⟩
    set e := MonotoneInterpolation.homeomorph (fun y => -h y) hd hsurj with he
    have hes : ContDiff ℝ ∞ e.symm := MonotoneInterpolation.contDiff_homeomorph_symm hφ hd hsurj
    refine ⟨fun z => e.symm (-z), -1, Or.inr rfl, hes.comp contDiff_neg, fun z => ?_,
      fun y => e.symm_apply_apply y, fun y => ?_, fun z => ?_⟩
    · have h1 : -h (e.symm (-z)) = -z := e.apply_symm_apply (-z)
      exact neg_injective h1
    · rw [neg_one_mul]
      exact neg_pos.2 (hneg y)
    · have h1 : deriv (fun z => e.symm (-z)) z = -deriv e.symm (-z) := deriv_comp_neg _ _
      rw [h1, neg_one_mul, neg_neg, he, MonotoneInterpolation.homeomorph_symm_eq_invFun]
      exact MonotoneInterpolation.deriv_invFun_pos hφ hd (hsurj (-z))

end KRel

end Skein
