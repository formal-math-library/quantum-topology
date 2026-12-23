import Canon.Other.Proofs.HigherCategory.Bordism.Interval
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Changes of time taking increasing knots to equally spaced ones

An interval family determines increasing knots: the outer end points and one point inside each
interval. A smooth function with positive derivative takes them to equally spaced points of
`[0, 1]`, and depends continuously on the parameter.
-/

open Set Real
open scoped ContDiff

namespace Canon.Bordism

variable {N : ℕ}

/-- The slope outside the knots of the interpolation. -/
noncomputable def knotSlope (c : Fin (N + 2) → ℝ) : ℝ :=
  1 / (2 * (N + 1) * ∑ j : Fin (N + 1), (c j.succ - c j.castSucc))

/-- A smooth increasing function taking the knot `c j` to `j / (N + 1)`. -/
noncomputable def knotMap (c : Fin (N + 2) → ℝ) (x : ℝ) : ℝ :=
  knotSlope c * (x - c 0) + ∑ j : Fin (N + 1),
    (1 / (N + 1 : ℝ) - knotSlope c * (c j.succ - c j.castSucc)) *
      smoothTransition ((x - c j.castSucc) / (c j.succ - c j.castSucc))

variable {c : Fin (N + 2) → ℝ}

theorem knotSlope_pos (hc : StrictMono c) : 0 < knotSlope c := by
  have h : 0 < ∑ j : Fin (N + 1), (c j.succ - c j.castSucc) :=
    Finset.sum_pos (fun j _ ↦ sub_pos.2 (hc Fin.castSucc_lt_succ)) Finset.univ_nonempty
  exact div_pos one_pos (by positivity)

theorem knotCoeff_pos (hc : StrictMono c) (j : Fin (N + 1)) :
    0 < 1 / (N + 1 : ℝ) - knotSlope c * (c j.succ - c j.castSucc) := by
  have hpos : ∀ i : Fin (N + 1), 0 ≤ c i.succ - c i.castSucc := fun i ↦
    (sub_pos.2 (hc Fin.castSucc_lt_succ)).le
  have hle : c j.succ - c j.castSucc ≤ ∑ i : Fin (N + 1), (c i.succ - c i.castSucc) :=
    Finset.single_le_sum (fun i _ ↦ hpos i) (Finset.mem_univ j)
  have hj : 0 < c j.succ - c j.castSucc := sub_pos.2 (hc Fin.castSucc_lt_succ)
  rw [knotSlope, sub_pos, div_mul_eq_mul_div, one_mul]
  rw [div_lt_div_iff₀ (by positivity [hj.trans_le hle]) (by positivity)]
  nlinarith [hj.trans_le hle]

/-- The interpolation takes the knots to equally spaced points. -/
theorem knotMap_knot (hc : StrictMono c) (i : Fin (N + 2)) :
    knotMap c (c i) = (i : ℝ) / (N + 1) := by
  have hj : ∀ j : Fin (N + 1), (1 / (N + 1 : ℝ) - knotSlope c * (c j.succ - c j.castSucc)) *
      smoothTransition ((c i - c j.castSucc) / (c j.succ - c j.castSucc)) =
      if (j : ℕ) < i then 1 / (N + 1 : ℝ) - knotSlope c * (c j.succ - c j.castSucc) else 0 := by
    intro j
    have hpos : 0 < c j.succ - c j.castSucc := sub_pos.2 (hc Fin.castSucc_lt_succ)
    split_ifs with h
    · have : c j.succ ≤ c i := hc.monotone (Fin.le_def.2 (by simpa using h))
      rw [smoothTransition.one_of_one_le (by rw [le_div_iff₀ hpos]; linarith), mul_one]
    · have : c i ≤ c j.castSucc := hc.monotone (Fin.le_def.2 (by simpa using not_lt.1 h))
      rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le),
        mul_zero]
  simp only [knotMap, hj]
  clear hj
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hsplit : ∀ j : Fin (N + 1), (if (j : ℕ) < (i.succ : ℕ) then
        1 / (N + 1 : ℝ) - knotSlope c * (c j.succ - c j.castSucc) else 0) =
        (if (j : ℕ) < (i.castSucc : ℕ) then
          1 / (N + 1 : ℝ) - knotSlope c * (c j.succ - c j.castSucc) else 0) +
        if j = i then 1 / (N + 1 : ℝ) - knotSlope c * (c j.succ - c j.castSucc) else 0 := by
      intro j
      simp only [Fin.val_succ, Fin.val_castSucc]
      rcases lt_trichotomy (j : ℕ) i with h | h | h
      · simp [h, h.trans i.1.lt_succ_self, (Fin.ne_of_lt h)]
      · simp [Fin.ext h]
      · simp [not_lt.2 h.le, not_lt.2 (Nat.succ_le_of_lt h), (Fin.ne_of_gt h)]
    rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
      Nat.cast_one] at ih ⊢
    rw [add_div]
    linarith

theorem contDiff_knotMap (c : Fin (N + 2) → ℝ) : ContDiff ℝ ∞ (knotMap c) := by
  unfold knotMap
  exact (contDiff_const.mul (contDiff_id.sub contDiff_const)).add (ContDiff.sum fun j _ ↦
    contDiff_const.mul (smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)))

theorem deriv_knotMap_pos (hc : StrictMono c) (x : ℝ) : 0 < deriv (knotMap c) x := by
  have hS : Monotone smoothTransition := by
    intro a b hab
    exact smoothTransition.monotone hab
  let g : ℝ → ℝ := fun y ↦ ∑ j : Fin (N + 1),
    (1 / (N + 1 : ℝ) - knotSlope c * (c j.succ - c j.castSucc)) *
      smoothTransition ((y - c j.castSucc) / (c j.succ - c j.castSucc))
  have hg : Monotone g := fun a b hab ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hS (div_le_div_of_nonneg_right (by linarith)
      (sub_pos.2 (hc Fin.castSucc_lt_succ)).le)) (knotCoeff_pos hc j).le
  have hgd : Differentiable ℝ g := (ContDiff.sum (n := ∞) fun j _ ↦ contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))).differentiable
      (by simp)
  have h : HasDerivAt (knotMap c) (knotSlope c + deriv g x) x :=
    (((hasDerivAt_id x).sub_const (c 0)).const_mul (knotSlope c) |>.congr_deriv
      (mul_one _)).add (hgd x).hasDerivAt
  rw [h.deriv]
  exact add_pos_of_pos_of_nonneg (knotSlope_pos hc) hg.deriv_nonneg

/-- With knots continuous in a parameter the interpolation is smooth along fibres. -/
theorem isSmoothAlongFibres_knotMap {P : Type*} [TopologicalSpace P]
    {c : P → Fin (N + 2) → ℝ} (hc : Continuous c) (hmono : ∀ s, StrictMono (c s)) :
    IsSmoothAlongFibres (fun q : ℝ × P ↦ knotMap (c q.2) q.1) univ := by
  have hne : ∀ s, (2 * (N + 1) * ∑ j : Fin (N + 1), (c s j.succ - c s j.castSucc) : ℝ) ≠ 0 :=
    fun s h ↦ (knotSlope_pos (hmono s)).ne' (by rw [knotSlope, h, div_zero])
  have hslope : Continuous fun s ↦ knotSlope (c s) := by
    unfold knotSlope
    exact continuous_const.div (by fun_prop) hne
  let φ : P → ℝ × (Fin (N + 2) → ℝ) × (Fin (N + 1) → ℝ) := fun s ↦
    (knotSlope (c s), c s, fun j ↦ 1 / (c s j.succ - c s j.castSucc))
  let g : ℝ × (ℝ × (Fin (N + 2) → ℝ) × (Fin (N + 1) → ℝ)) → ℝ := fun x ↦
    x.2.1 * (x.1 - x.2.2.1 0) + ∑ j : Fin (N + 1),
      (1 / (N + 1 : ℝ) - x.2.1 * (x.2.2.1 j.succ - x.2.2.1 j.castSucc)) *
        smoothTransition ((x.1 - x.2.2.1 j.castSucc) * x.2.2.2 j)
  have hg : ContDiff ℝ ∞ g := by
    refine ContDiff.add (by fun_prop) (ContDiff.sum fun j _ ↦ ?_)
    exact ContDiff.mul (by fun_prop) (smoothTransition.contDiff.comp (by fun_prop))
  have hφ : Continuous φ := hslope.prodMk (hc.prodMk (continuous_pi fun j ↦
    continuous_const.div (by fun_prop) fun s ↦
      (sub_pos.2 (hmono s Fin.castSucc_lt_succ)).ne'))
  convert IsSmoothAlongFibres.of_contDiff_param hg hφ univ using 1
  funext q
  simp only [knotMap, g, φ, mul_one_div]

end Canon.Bordism
