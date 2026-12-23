/-
The double cones of the square lattice as a family in the angle.
-/
import Canon.Quantum.Lattice.PlanarPath
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The family of planar cones

The cones grow with the angle, strictly, and together they hold every site off the second axis;
below a right angle the slope of the boundary is the tangent.

## Main results

* `Quantum.Lattice.mem_planarCone_iff`, `Quantum.Lattice.planarCone_pi_div_two`.
* `Quantum.Lattice.planarCone_mono`.
* `Quantum.Lattice.planarCone_ssubset`.
* `Quantum.Lattice.iUnion_planarCone`.
-/

open Real Set

namespace Quantum.Lattice

/-- Below a right angle the slope of the boundary is the tangent. -/
theorem mem_planarCone_iff {θ : ℝ} (h₁ : -(π / 2) < θ) (h₂ : θ < π / 2) {p : Fin 2 → ℤ} :
    p ∈ planarCone θ ↔ |(p 1 : ℝ)| ≤ tan θ * |(p 0 : ℝ)| := by
  rw [tan_eq_sin_div_cos, div_mul_eq_mul_div, le_div_iff₀ (cos_pos_of_mem_Ioo ⟨h₁, h₂⟩)]
  rfl

/-- The right angle gives every site. -/
theorem planarCone_pi_div_two : planarCone (π / 2) = univ := by
  ext p
  simp [planarCone]

/-- The cones grow with the angle. -/
theorem planarCone_mono {θ₁ θ₂ : ℝ} (h₁ : -(π / 2) < θ₁) (h : θ₁ ≤ θ₂) (h₂ : θ₂ < π / 2) :
    planarCone θ₁ ⊆ planarCone θ₂ := fun p hp =>
  (mem_planarCone_iff (h₁.trans_le h) h₂).2
    (le_trans ((mem_planarCone_iff h₁ (h.trans_lt h₂)).1 hp) (mul_le_mul_of_nonneg_right
      (strictMonoOn_tan.monotoneOn ⟨h₁, h.trans_lt h₂⟩ ⟨h₁.trans_le h, h₂⟩ h) (abs_nonneg _)))

/-- A larger angle gives more sites. -/
theorem planarCone_ssubset {θ₁ θ₂ : ℝ} (h₁ : 0 ≤ θ₁) (h : θ₁ < θ₂) (h₂ : θ₂ < π / 2) :
    planarCone θ₁ ⊂ planarCone θ₂ := by
  have h₁' : -(π / 2) < θ₁ := by linarith [pi_pos]
  have ht : tan θ₁ < tan θ₂ :=
    strictMonoOn_tan ⟨h₁', h.trans h₂⟩ ⟨h₁'.trans h, h₂⟩ h
  have ht₁ : 0 ≤ tan θ₁ := tan_nonneg_of_nonneg_of_le_pi_div_two h₁ (h.trans h₂).le
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn ht
  have hq : (0 : ℝ) ≤ q := ht₁.trans hq₁.le
  refine (planarCone_mono h₁' h.le h₂).ssubset_of_ne fun he => ?_
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hqd : (q : ℝ) * q.den = q.num := by exact_mod_cast q.mul_den_eq_num
  have hmem : (![(q.den : ℤ), q.num] : Fin 2 → ℤ) ∈ planarCone θ₂ := by
    refine (mem_planarCone_iff (h₁'.trans h) h₂).2 ?_
    show |((q.num : ℤ) : ℝ)| ≤ tan θ₂ * |(((q.den : ℤ)) : ℝ)|
    rw [← hqd, Int.cast_natCast, abs_of_pos hd, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hq₂.le hd.le
  rw [← he, mem_planarCone_iff h₁' (h.trans h₂)] at hmem
  change |((q.num : ℤ) : ℝ)| ≤ tan θ₁ * |(((q.den : ℤ)) : ℝ)| at hmem
  rw [← hqd, Int.cast_natCast, abs_of_pos hd, abs_of_nonneg (by positivity)] at hmem
  exact absurd (le_of_mul_le_mul_right hmem hd) (not_le.2 hq₁)

/-- The cones below a right angle hold exactly the origin and the sites off the second axis. -/
theorem iUnion_planarCone :
    ⋃ θ ∈ Ioo 0 (π / 2), planarCone θ = {p : Fin 2 → ℤ | p 0 ≠ 0 ∨ p = 0} := by
  ext p
  simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨θ, hθ, hp⟩
    rw [mem_planarCone_iff (by linarith [hθ.1, pi_pos]) hθ.2] at hp
    by_contra! hc
    refine hc.2 (funext (Fin.forall_fin_two.2 ⟨hc.1, ?_⟩))
    have h1 : |(p 1 : ℝ)| ≤ 0 := by simpa [hc.1] using hp
    exact_mod_cast abs_nonpos_iff.1 h1
  · rintro (h0 | rfl)
    · refine ⟨arctan (|(p 1 : ℝ)| + 1), ⟨?_, arctan_lt_pi_div_two _⟩, ?_⟩
      · rw [← arctan_zero]
        exact arctan_strictMono (by positivity)
      · refine (mem_planarCone_iff (neg_pi_div_two_lt_arctan _) (arctan_lt_pi_div_two _)).2 ?_
        have h1 : (1 : ℝ) ≤ |(p 0 : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        rw [tan_arctan]
        nlinarith [abs_nonneg (p 1 : ℝ)]
    · exact ⟨π / 4, ⟨by positivity, by linarith [pi_pos]⟩, by simp [planarCone]⟩

end Quantum.Lattice
