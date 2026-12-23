/-
The square integrable solutions of the linearised vortex equation.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.RightInverse

/-!
# The zero modes of a vortex

The zero modes of a vortex are the square integrable solutions of its linearised equation.

## Main definitions

* `SeibergWitten.PlaneVortex.zeroModes`: the zero modes.

## Main results

* `SeibergWitten.PlaneVortex.exists_mem_zeroModes`: weak solutions are zero modes.
-/

open Complex MeasureTheory StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {q α : ℂ → ℂ} {x y : ℂ → EuclideanSpace ℂ (Fin 2)} {z : ℂ}

/-- The linearised vortex equation is complex linear. -/
theorem linearised_add_smul (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (c : ℂ) (z : ℂ) :
    linearised κ q α (x + c • y) z = linearised κ q α x z + c • linearised κ q α y z := by
  have hx' := fun i => (contDiff_apply hx i).differentiable (by simp) z
  have hy' := fun i => (contDiff_apply hy i).differentiable (by simp) z
  have h1 := (wirtinger_add (hx' 0) ((hy' 0).const_mul c)).1
  have h2 := (wirtinger_const_mul c (hy' 0)).1
  have h3 := (dbar_add_smul (q := q) (hx' 1) (hy' 1) c).1
  ext i
  fin_cases i
  · simp [linearised, h1, h2]
    ring
  · simp [linearised, h3]
    ring

variable (κ q α) in
/-- The zero modes: the square integrable solutions of the linearised vortex equation. -/
def zeroModes : Submodule ℂ (ℂ → EuclideanSpace ℂ (Fin 2)) where
  carrier := {x | ContDiff ℝ ∞ x ∧ MemLp x 2 ∧ ∀ z, linearised κ q α x z = 0}
  zero_mem' := ⟨contDiff_const, MemLp.zero', fun z => by
    ext i
    fin_cases i <;> simp [linearised, dbar, wirtinger, wirtingerBar]⟩
  add_mem' {x y} hx hy := ⟨hx.1.add hy.1, hx.2.1.add hy.2.1, fun z => by
    simpa [hx.2.2, hy.2.2] using linearised_add_smul (κ := κ) (q := q) (α := α) hx.1 hy.1 1 z⟩
  smul_mem' c x hx := ⟨contDiff_const.smul hx.1, (hx.2.1.const_smul c : MemLp (c • x) 2 volume),
    fun z => by
      have h := linearised_add_smul (κ := κ) (q := q) (α := α) hx.1 hx.1 (c - 1) z
      rwa [hx.2.2, smul_zero, add_zero, sub_smul, one_smul, add_sub_cancel] at h⟩

/-- Weak solutions of the linearised equation are zero modes. -/
theorem exists_mem_zeroModes (hq : ContDiff ℝ ∞ q) (hα : ContDiff ℝ ∞ α) (hx : MemLp x 2)
    (h : ∀ y : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ y → HasCompactSupport y →
      ∫ z, inner ℂ (x z) (adjointLinearised κ q α y z) = 0) :
    ∃ e ∈ zeroModes κ q α, x =ᵐ[volume] e := by
  obtain ⟨e, he, hxe, hL⟩ := exists_contDiff_of_weak (κ := κ) (f := 0) hq hα hx contDiff_const
    fun y hy hys => by simpa using h y hy hys
  exact ⟨e, ⟨he, (memLp_congr_ae hxe).1 hx, hL⟩, hxe⟩

end SeibergWitten.PlaneVortex
