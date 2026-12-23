import Canon.Other.Proofs.Lemmas.Topology.MobiusBand
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The open Möbius band as a smooth manifold

The charts invert the covering by the plane, so that changes of chart are locally powers of the
deck transformation `(t, s) ↦ (t + 1, -s)`.
-/

noncomputable section

open Complex Set
open scoped Manifold Topology ContDiff Real

namespace Canon.MobiusBand

/-- A power of the deck transformation of the plane over the band. -/
def deck (k : ℤ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[v 0 + k, (-1) ^ k * v 1]

theorem wrap_deck_zpow (k : ℤ) (v : EuclideanSpace ℝ (Fin 2)) : wrap (deck k v) = wrap v := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change exp _ = exp _
    refine exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
    simp [deck]
    ring
  · change ((_ : ℝ) : ℂ) * exp _ = _ * exp _
    simp only [deck, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show ((π * (v 0 + k) : ℝ) : ℂ) * I = (π * v 0 : ℝ) * I + (k : ℂ) * (π * I) by
      push_cast; ring, exp_add, exp_int_mul, exp_pi_mul_I]
    have h1 : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by rw [← mul_zpow]; norm_num
    push_cast
    linear_combination ((v 1 : ℂ) * exp ((π : ℂ) * (v 0 : ℂ) * I)) * h1

theorem exists_eq_deck {v w : EuclideanSpace ℝ (Fin 2)} (h : wrap w = wrap v) :
    ∃ k : ℤ, w = deck k v := by
  have h₁ : exp ((2 * π * w 0 : ℝ) * I) = exp ((2 * π * v 0 : ℝ) * I) :=
    congrArg (fun p : Space => p.val.1) h
  have h₂ : (w 1 : ℂ) * exp ((π * w 0 : ℝ) * I) = (v 1 : ℂ) * exp ((π * v 0 : ℝ) * I) :=
    congrArg (fun p : Space => p.val.2) h
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h₁
  have h0 : w 0 = v 0 + k := by
    have := congrArg Complex.im hk
    simp at this
    nlinarith [Real.pi_pos]
  refine ⟨k, PiLp.ext fun i => ?_⟩
  fin_cases i
  · simpa [deck] using h0
  · rw [h0, show ((π * (v 0 + k) : ℝ) : ℂ) * I = (π * v 0 : ℝ) * I + (k : ℂ) * (π * I) by
      push_cast; ring, exp_add, exp_int_mul, exp_pi_mul_I] at h₂
    have h1 : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by rw [← mul_zpow]; norm_num
    have h3 : ((w 1 * (-1) ^ k : ℝ) : ℂ) = (v 1 : ℂ) := by
      refine mul_right_cancel₀ (exp_ne_zero ((π * v 0 : ℝ) * I)) ?_
      push_cast at h₂ ⊢
      linear_combination h₂
    have h4 : w 1 * (-1) ^ k = v 1 := ofReal_inj.1 h3
    show w 1 = (deck k v) 1
    simp only [deck, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination ((-1 : ℝ) ^ k) * h4 - w 1 * h1

theorem contDiff_deck (k : ℤ) : ContDiff ℝ ∞ (deck k) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [deck] <;> fun_prop

/-- A chosen lift of a point of the band. -/
def lift (p : Space) : EuclideanSpace ℝ (Fin 2) :=
  (surjective_wrap p).choose

theorem wrap_lift (p : Space) : wrap (lift p) = p :=
  (surjective_wrap p).choose_spec

instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Space where
  atlas := range fun t => (chart t).symm
  chartAt p := (chart (lift p 0)).symm
  mem_chart_source p := by
    have h : chart (lift p 0) (lift p) ∈ (chart (lift p 0)).target :=
      (chart (lift p 0)).map_source (by simp [chart])
    show p ∈ (chart (lift p 0)).target
    rwa [show chart (lift p 0) (lift p) = p from wrap_lift p] at h
  chart_mem_atlas p := mem_range_self _

instance : IsManifold (𝓡 2) ∞ Space := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id, range_id, inter_univ]
  intro y hy
  obtain ⟨-, hb⟩ := hy
  have hw : wrap ((chart b).symm (wrap y)) = wrap y := (chart b).right_inv hb
  obtain ⟨k, hk⟩ := exists_eq_deck hw
  have hmem : deck k y ∈ (chart b).source := hk ▸ (chart b).map_target hb
  have he : (fun z => (chart b).symm (wrap z)) =ᶠ[𝓝 y] deck k := by
    filter_upwards [(contDiff_deck k).continuous.continuousAt.preimage_mem_nhds
      ((chart b).open_source.mem_nhds hmem)] with z hz
    rw [← wrap_deck_zpow k z]
    exact (chart b).left_inv hz
  exact ((contDiff_deck k).contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt

end Canon.MobiusBand

end
