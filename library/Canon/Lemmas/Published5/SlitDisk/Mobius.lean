/-
Holomorphic bijections of the unit disk.
-/
import Canon.Lemmas.HeegaardFloer.Winding
import Canon.Lemmas.Kleinian.Uniformisation.JordanDomain
import Mathlib.Analysis.Complex.Schwarz

/-!
# Holomorphic bijections of the disk

They are the Möbius transformations `z ↦ c (z - a) / (1 - conj a z)` with `‖a‖ < 1` and `‖c‖ = 1`.

## Main result

* `Published5.SlitDisk.exists_eq_blaschke_of_bijOn`.
-/

open Complex Metric Set Filter HeegaardFloer.ModelDisk
open scoped Topology ComplexConjugate Real

namespace Published5

namespace SlitDisk

/-- The factor `blaschke a` maps the disk to itself, and `blaschke (-a)` is its inverse. -/
theorem blaschke_ball {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    blaschke a z ∈ ball (0 : ℂ) 1 ∧ blaschke (-a) (blaschke a z) = z := by
  rw [mem_ball_zero_iff] at hz ⊢
  have h0 := one_sub_conj_mul_ne_zero ha hz.le
  have h1 : ‖blaschke a z‖ < 1 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg _)]
    have := norm_blaschke_sq_le (le_refl ‖a‖) ha hz
    nlinarith [mul_pos (show 0 < 1 - ‖a‖ ^ 2 by nlinarith [norm_nonneg a])
      (show 0 < 1 - ‖z‖ ^ 2 by nlinarith [norm_nonneg z])]
  refine ⟨h1, ?_⟩
  have h2 := one_sub_conj_mul_ne_zero (a := -a) (by rwa [norm_neg]) h1.le
  rw [blaschke, div_eq_iff h2, map_neg]
  have h3 : blaschke a z * (1 - conj a * z) = z - a := div_mul_cancel₀ _ h0
  linear_combination h3

/-- It is holomorphic on the disk and continuous on the closed disk. -/
theorem diffContOnCl_blaschke {a : ℂ} (ha : ‖a‖ < 1) :
    DiffContOnCl ℂ (blaschke a) (ball 0 1) := by
  unfold blaschke
  refine ⟨?_, ?_⟩
  · exact DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz =>
      one_sub_conj_mul_ne_zero ha (mem_ball_zero_iff.1 hz).le
  · rw [closure_ball _ one_ne_zero]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz =>
      one_sub_conj_mul_ne_zero ha (mem_closedBall_zero_iff.1 hz)

/-- It is injective on the closed disk. -/
theorem injOn_blaschke {a : ℂ} (ha : ‖a‖ < 1) : InjOn (blaschke a) (closedBall 0 1) := by
  intro z hz w hw h
  have h1 := one_sub_conj_mul_ne_zero ha (mem_closedBall_zero_iff.1 hz)
  have h2 := one_sub_conj_mul_ne_zero ha (mem_closedBall_zero_iff.1 hw)
  have h3 := one_sub_conj_mul_ne_zero ha ha.le
  rw [blaschke, blaschke, div_eq_div_iff h1 h2] at h
  refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (1 - conj a * a) * (z - w) = 0)).resolve_left h3)
  linear_combination h

/-- A holomorphic bijection of the disk is a Möbius transformation. -/
theorem exists_eq_blaschke_of_bijOn {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (ball 0 1))
    (hb : BijOn φ (ball 0 1) (ball 0 1)) :
    ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧ EqOn φ (fun z => c * blaschke a z) (ball 0 1) := by
  obtain ⟨a, ha, ha0⟩ := hb.surjOn (mem_ball_self (zero_lt_one' ℝ) : (0 : ℂ) ∈ ball 0 1)
  rw [mem_ball_zero_iff] at ha
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  have hN : MapsTo (blaschke (-a)) (ball 0 1) (ball 0 1) := fun z hz => (blaschke_ball ha' hz).1
  have hMN : ∀ z ∈ ball (0 : ℂ) 1, blaschke a (blaschke (-a) z) = z := fun z hz => by
    have := (blaschke_ball ha' hz).2
    rwa [neg_neg] at this
  have h0 : blaschke (-a) 0 = a := by simp [blaschke]
  set ψ := Function.invFunOn φ (ball 0 1)
  have hψ : MapsTo ψ (ball 0 1) (ball 0 1) := fun w hw => Function.invFunOn_mem (hb.surjOn hw)
  have hψd : DifferentiableOn ℂ ψ (ball 0 1) := by
    have := Kleinian.Uniformisation.differentiableOn_invFunOn isOpen_ball hd hb.injOn
    rwa [hb.image_eq] at this
  have hψφ : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z := hb.injOn.leftInvOn_invFunOn
  -- the composition with the inverse of the factor keeps the norm
  set k := φ ∘ blaschke (-a)
  have hk0 : k 0 = 0 := (congrArg φ h0).trans ha0
  have hkd : DifferentiableOn ℂ k (ball 0 1) :=
    hd.comp (diffContOnCl_blaschke ha').differentiableOn hN
  have hkb : MapsTo k (ball 0 1) (ball 0 1) := hb.mapsTo.comp hN
  have hk : ∀ z ∈ ball (0 : ℂ) 1, ‖k z‖ = ‖z‖ := fun z hz => by
    refine le_antisymm (norm_le_norm_of_mapsTo_ball hkd
      (hkb.mono_right ball_subset_closedBall) hk0 (mem_ball_zero_iff.1 hz)) ?_
    have h1 : (blaschke a ∘ ψ) 0 = 0 := by
      rw [Function.comp_apply, show ψ 0 = a from ha0 ▸ hψφ a (mem_ball_zero_iff.2 ha), blaschke,
        sub_self, zero_div]
    have h2 := norm_le_norm_of_mapsTo_ball (f := blaschke a ∘ ψ)
      ((diffContOnCl_blaschke ha).differentiableOn.comp hψd hψ)
      (fun w hw => ball_subset_closedBall (blaschke_ball ha (hψ hw)).1) h1
      (mem_ball_zero_iff.1 (hkb hz))
    rwa [Function.comp_apply, show ψ (k z) = blaschke (-a) z from hψφ _ (hN hz), hMN z hz] at h2
  have h2 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by norm_num
  have h3 : ‖dslope k 0 (1 / 2)‖ = 1 := by
    rw [dslope_of_ne _ (by norm_num), slope_def_field, hk0, sub_zero, sub_zero, norm_div,
      hk _ h2, div_self (by norm_num)]
  have h4 := affine_of_mapsTo_ball_of_norm_dslope_eq_div (c := 0) (R₁ := 1) (R₂ := 1) hkd
    (by rw [hk0]; exact hkb.mono_right ball_subset_closedBall) h2 (by rw [h3, div_one])
  refine ⟨a, dslope k 0 (1 / 2), ha, h3, fun z hz => ?_⟩
  have h5 := h4 (blaschke_ball ha hz).1
  rw [show k (blaschke a z) = φ z from congrArg φ (blaschke_ball ha hz).2] at h5
  simpa [hk0, mul_comm] using h5

end SlitDisk

end Published5
