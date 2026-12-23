import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarProfile
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.StandardGrid

/-!
# Narrowing planar profiles

A profile stays one for smaller intervals and a smaller width, and the intervals in the second
time can be carried to standard ones by composing the function with an increasing change of time,
with the width scaled down by the least slope of the change.

## Main definitions

* `Canon.Bordism.PlanarProfile.narrow`: the profile for smaller intervals and width.
* `Canon.Bordism.PlanarProfile.standardizeSnd`: the profile with standardised second intervals.
-/

open Set Real

namespace Canon.Bordism

variable {a b l : ℕ} {I I' : IntervalFamily a l} {J J' : IntervalFamily b l}

/-- The interpolation through knots grows at least with its slope outside them. -/
theorem knotSlope_mul_le {N : ℕ} {c : Fin (N + 2) → ℝ} (hc : StrictMono c) {x y : ℝ}
    (h : x ≤ y) : knotSlope c * (y - x) ≤ knotMap c y - knotMap c x := by
  have : ∑ j : Fin (N + 1), (1 / (N + 1 : ℝ) - knotSlope c * (c j.succ - c j.castSucc)) *
      smoothTransition ((x - c j.castSucc) / (c j.succ - c j.castSucc)) ≤
      ∑ j : Fin (N + 1), (1 / (N + 1 : ℝ) - knotSlope c * (c j.succ - c j.castSucc)) *
      smoothTransition ((y - c j.castSucc) / (c j.succ - c j.castSucc)) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right h _)
        (sub_pos.2 (hc Fin.castSucc_lt_succ)).le)) (knotCoeff_pos hc j).le
  simp only [knotMap]
  linarith

/-- A profile restricted to smaller intervals and a smaller width. -/
def PlanarProfile.narrow (P : PlanarProfile I J) (w : C(TopologicalSimplex l, ℝ))
    (hw : ∀ s, 0 < w s ∧ w s ≤ P.width s)
    (hI : ∀ i s, I.lo i s ≤ I'.lo i s ∧ I'.hi i s ≤ I.hi i s)
    (hJ : ∀ i s, J.lo i s ≤ J'.lo i s ∧ J'.hi i s ≤ J.hi i s) : PlanarProfile I' J' where
  width := w
  fn := P.fn
  width_pos s := (hw s).1
  smooth := P.smooth
  regular s t ht j t' ht' h := P.regular s t
    ⟨(hI 0 s).1.trans ht.1, ht.2.trans (hI _ s).2⟩ j t'
    ⟨(hJ j s).1.trans ht'.1, ht'.2.trans (hJ j s).2⟩ (h.trans_le (hw s).2)
  side s i := (P.side s i).imp
    (fun H t ht ↦ (add_le_add (hJ _ s).2 (hw s).2).trans
      (H t ⟨(hI i s).1.trans ht.1, ht.2.trans (hI i s).2⟩))
    (fun H t ht ↦ ((add_le_add_right (hw s).2 _).trans
      (H t ⟨(hI i s).1.trans ht.1, ht.2.trans (hI i s).2⟩)).trans (hJ 0 s).1)

namespace IntervalFamily

variable (J) (u : C(TopologicalSimplex l, unitInterval))

/-- A lower bound for the slope of the change of time which standardises. -/
noncomputable def standardSlope (s : TopologicalSimplex l) : ℝ :=
  (1 - (u s : ℝ)) + (u s : ℝ) * knotSlope (J.node s)

theorem standardSlope_pos (s : TopologicalSimplex l) : 0 < J.standardSlope u s := by
  obtain ⟨h₀, h₁⟩ := (u s).2
  have hp := knotSlope_pos (J.strictMono_node s)
  rcases h₁.lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg h₀ hp.le)
  · simp [standardSlope, h, hp]

theorem continuous_standardSlope : Continuous (J.standardSlope u) := by
  have hu : Continuous fun s ↦ (u s : ℝ) := continuous_subtype_val.comp u.continuous
  refine (continuous_const.sub hu).add (hu.mul ?_)
  unfold knotSlope
  refine continuous_const.div ?_ fun s h ↦ (knotSlope_pos (J.strictMono_node s)).ne'
    (by rw [knotSlope, h, div_zero])
  have := J.continuous_node
  fun_prop

theorem standardSlope_mul_le (s : TopologicalSimplex l) {x y : ℝ} (h : x ≤ y) :
    J.standardSlope u s * (y - x) ≤ J.timeMap u (y, s) - J.timeMap u (x, s) := by
  have := mul_le_mul_of_nonneg_left (knotSlope_mul_le (J.strictMono_node s) h) (u s).2.1
  simp only [standardSlope, timeMap]
  linarith

theorem standardSlope_mul_abs_le (s : TopologicalSimplex l) (x y : ℝ) :
    J.standardSlope u s * |y - x| ≤ |J.timeMap u (y, s) - J.timeMap u (x, s)| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact (J.standardSlope_mul_le u s h).trans (le_abs_self _)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm]
    exact (J.standardSlope_mul_le u s h).trans (le_abs_self _)

end IntervalFamily

/-- The profile with its second intervals standardised up to the stage `u`. -/
noncomputable def PlanarProfile.standardizeSnd (P : PlanarProfile I J)
    (u : C(TopologicalSimplex l, unitInterval)) : PlanarProfile I (J.standardize u) where
  width := ⟨fun s ↦ J.standardSlope u s * P.width s,
    (J.continuous_standardSlope u).mul P.width.continuous⟩
  fn x := J.timeMap u (P.fn x, x.2)
  width_pos s := mul_pos (J.standardSlope_pos u s) (P.width_pos s)
  smooth := (J.isSmoothAlongFibres_timeMap u).comp P.smooth isOpen_univ isOpen_univ
    (mapsTo_univ _ _)
  regular s t ht j t' ht' h := by
    have hc : Continuous fun x ↦ J.timeMap u (x, s) :=
      (continuousOn_univ.1 (J.isSmoothAlongFibres_timeMap u).continuousOn).comp
        (Continuous.prodMk_left s)
    obtain ⟨x, -, rfl⟩ := intermediate_value_Icc
      ((J.strictMono_timeMap u s).le_iff_le.1 ((J.standardize u).lo_lt_hi j s).le)
      hc.continuousOn ht'
    have hq : |x - P.fn (t, s)| < P.width s := lt_of_mul_lt_mul_left
      ((J.standardSlope_mul_abs_le u s _ _).trans_lt h) (J.standardSlope_pos u s).le
    have hd := P.regular s t ht j x (J.mem_Icc_of_timeMap_mem u j ht') hq
    have h₁ : DifferentiableAt ℝ (fun r ↦ J.timeMap u (r, s)) (P.fn (t, s)) :=
      ((J.isSmoothAlongFibres_timeMap u).1 (P.fn (t, s), s) trivial).differentiableAt (by simp)
    have h₂ : DifferentiableAt ℝ (fun r ↦ P.fn (r, s)) t :=
      (P.smooth.1 (t, s) trivial).differentiableAt (by simp)
    show deriv ((fun r ↦ J.timeMap u (r, s)) ∘ fun r ↦ P.fn (r, s)) t ≠ 0
    rw [deriv_comp t h₁ h₂]
    exact mul_ne_zero (J.deriv_timeMap_pos u _ s).ne' hd
  side s i := by
    have hl := J.standardize_lo_zero u s
    have hh := J.standardize_hi_last u s
    refine (P.side s i).imp (fun H t ht ↦ ?_) fun H t ht ↦ ?_
    · have h₀ := H t ht
      have h₁ := P.width_pos s
      have h₂ := J.standardSlope_mul_le u s
        (show J.hi (Fin.last b) s ≤ P.fn (t, s) by linarith)
      have h₃ := mul_le_mul_of_nonneg_left (show P.width s ≤ P.fn (t, s) - J.hi (Fin.last b) s
        by linarith) (J.standardSlope_pos u s).le
      simp only [ContinuousMap.coe_mk, hh]
      linarith
    · have h₀ := H t ht
      have h₁ := P.width_pos s
      have h₂ := J.standardSlope_mul_le u s (show P.fn (t, s) ≤ J.lo 0 s by linarith)
      have h₃ := mul_le_mul_of_nonneg_left (show P.width s ≤ J.lo 0 s - P.fn (t, s)
        by linarith) (J.standardSlope_pos u s).le
      simp only [ContinuousMap.coe_mk, hl]
      linarith

end Canon.Bordism
