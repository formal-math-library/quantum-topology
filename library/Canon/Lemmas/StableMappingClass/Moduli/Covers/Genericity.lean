/-
Coefficients of linear combinations of holomorphic functions are generic.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Generic coefficients

For finitely many holomorphic functions `A k`, `B k` on an open set of the plane on which some
two-by-two minor does not vanish, the coefficients `a` for which `∑ a k A k` and `∑ a k B k` have a
common zero form a null set: they are the image of a map that does not depend on one of its
variables.  A nonzero linear condition also cuts out a null set.
-/

open Set MeasureTheory
open scoped ENNReal

namespace StableMappingClass.Moduli

variable {ι : Type*} [Fintype ι]

/-- A nonzero linear condition on coefficients has a null set of solutions. -/
theorem measure_sum_mul_eq_zero {u : ι → ℂ} (h : ∃ k, u k ≠ 0) :
    volume {a : ι → ℂ | ∑ k, a k * u k = 0} = 0 := by
  classical
  let S : Submodule ℝ (ι → ℂ) := ((∑ k, (LinearMap.proj k : (ι → ℂ) →ₗ[ℂ] ℂ).smulRight (u k)) :
    (ι → ℂ) →ₗ[ℂ] ℂ).ker.restrictScalars ℝ
  have hS : (S : Set (ι → ℂ)) = {a : ι → ℂ | ∑ k, a k * u k = 0} := by
    ext a
    simp [S]
  rw [← hS]
  refine Measure.addHaar_submodule _ S fun htop => ?_
  obtain ⟨k, hk⟩ := h
  have : (Pi.single k 1 : ι → ℂ) ∈ (S : Set (ι → ℂ)) := by rw [htop]; trivial
  rw [hS] at this
  exact hk (by simpa [Pi.single_apply] using this)

/-- The coefficients of combinations with a common zero where a minor does not vanish form a null
set. -/
theorem measure_common_zero_eq_zero {U : Set ℂ} (hU : IsOpen U) {A B : ι → ℂ → ℂ}
    (hA : ∀ k, DifferentiableOn ℂ (A k) U) (hB : ∀ k, DifferentiableOn ℂ (B k) U) (i j : ι)
    (hdet : ∀ z ∈ U, A i z * B j z - A j z * B i z ≠ 0) :
    volume {a : ι → ℂ | ∃ z ∈ U, ∑ k, a k * A k z = 0 ∧ ∑ k, a k * B k z = 0} = 0 := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₁, hz₁⟩
  · simp
  have hij : i ≠ j := by
    rintro rfl
    exact hdet z₁ hz₁ (sub_self _)
  set E : Finset ι := (Finset.univ.erase i).erase j with hE
  -- the coefficients at `i` and `j` in terms of the point and of the others
  let r : (ι → ℂ → ℂ) → (ι → ℂ) → ℂ := fun F y => ∑ k ∈ E, y k * F k (y i)
  let D : (ι → ℂ) → ℂ := fun y => A i (y i) * B j (y i) - A j (y i) * B i (y i)
  let Φ : (ι → ℂ) → ι → ℂ := fun y k =>
    if k = i then -(r A y * B j (y i) - r B y * A j (y i)) / D y
    else if k = j then -(r B y * A i (y i) - r A y * B i (y i)) / D y else y k
  set s : Set (ι → ℂ) := {y | y i ∈ U} with hs
  have hso : IsOpen s := hU.preimage (continuous_apply i)
  have hsub : {a : ι → ℂ | ∃ z ∈ U, ∑ k, a k * A k z = 0 ∧ ∑ k, a k * B k z = 0} ⊆ Φ '' s := by
    rintro a ⟨z, hz, hAz, hBz⟩
    set y := Function.update a i z with hy
    have hyi : y i = z := Function.update_self i z a
    have hsplit : ∀ F : ι → ℂ → ℂ, ∑ k, a k * F k z = a i * F i z + (a j * F j z + r F y) := by
      intro F
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
      refine congrArg₂ _ rfl (congrArg₂ _ rfl (Finset.sum_congr rfl fun k hk => ?_))
      have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hk)).1
      rw [hyi, hy, Function.update_of_ne hki]
    rw [hsplit] at hAz hBz
    refine ⟨y, show y i ∈ U from hyi ▸ hz, funext fun k => ?_⟩
    have hD : D y ≠ 0 := hdet _ (show y i ∈ U from hyi ▸ hz)
    simp only [Φ]
    split_ifs with h₁ h₂
    · subst h₁
      rw [div_eq_iff hD]
      simp only [D, hyi]
      linear_combination (-(B j z)) * hAz + A j z * hBz
    · subst h₂
      rw [div_eq_iff hD]
      simp only [D, hyi]
      linear_combination B i z * hAz - A i z * hBz
    · exact Function.update_of_ne h₁ z a
  refine measure_mono_null hsub (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun y => (fderiv ℂ Φ y).restrictScalars ℝ) (fun y hy => ?_) fun y hy => ?_)
  all_goals
    have hd : DifferentiableAt ℂ Φ y := by
      have hyU : U ∈ nhds (y i) := hU.mem_nhds hy
      have hat : ∀ k, DifferentiableAt ℂ (fun w : ι → ℂ => A k (w i)) y ∧
          DifferentiableAt ℂ (fun w : ι → ℂ => B k (w i)) y := fun k =>
        ⟨((hA k).differentiableAt hyU).comp y (differentiableAt_apply i y),
          ((hB k).differentiableAt hyU).comp y (differentiableAt_apply i y)⟩
      have hr : ∀ F : ι → ℂ → ℂ, (∀ k, DifferentiableAt ℂ (fun w : ι → ℂ => F k (w i)) y) →
          DifferentiableAt ℂ (r F) y := fun F hF =>
        DifferentiableAt.fun_sum fun k _ => (differentiableAt_apply k y).mul (hF k)
      have hrA := hr A fun k => (hat k).1
      have hrB := hr B fun k => (hat k).2
      have hD : DifferentiableAt ℂ D y :=
        ((hat i).1.mul (hat j).2).sub ((hat j).1.mul (hat i).2)
      have hne : D y ≠ 0 := hdet _ hy
      refine differentiableAt_pi.2 fun k => ?_
      simp only [Φ, div_eq_mul_inv]
      split_ifs
      · exact (((hrA.mul (hat j).2).sub (hrB.mul (hat j).1)).neg).mul (hD.inv hne)
      · exact (((hrB.mul (hat i).1).sub (hrA.mul (hat i).2)).neg).mul (hD.inv hne)
      · exact differentiableAt_apply k y
  · exact (hd.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  -- the map does not depend on the variable `j`
  · set e : ι → ℂ := Pi.single j 1 with he
    have hei : e i = 0 := Pi.single_eq_of_ne hij 1
    have hconst : ∀ t : ℂ, Φ (y + t • e) = Φ y := by
      intro t
      have hi : (y + t • e) i = y i := by simp [hei]
      have hr : ∀ F, r F (y + t • e) = r F y := fun F => Finset.sum_congr rfl fun k hk => by
        rw [hi, Pi.add_apply, Pi.smul_apply, he,
          Pi.single_eq_of_ne (Finset.mem_erase.1 hk).1, smul_zero, add_zero]
      funext k
      simp only [Φ, D, hi, hr]
      split_ifs with h₁ h₂
      · rfl
      · rfl
      · simp [he, Pi.single_eq_of_ne h₂]
    have hzero : fderiv ℂ Φ y e = 0 := by
      rw [← hd.lineDeriv_eq_fderiv]
      simp only [lineDeriv, hconst, deriv_const]
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
    exact fun hbot => one_ne_zero (α := ℂ) <| by
      have hmem : e ∈ LinearMap.ker ((fderiv ℂ Φ y).restrictScalars ℝ).toLinearMap := hzero
      rw [hbot, Submodule.mem_bot] at hmem
      simpa [he] using congrFun hmem j

end StableMappingClass.Moduli
