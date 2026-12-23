/-
The angle of the complex structure on pairs near the zeros of a field.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetFrame

/-!
# The angle of a complex structure

The complex structure on pairs has an angle that is zero near the zeros of a field and right far
from them. On a wide strip it is a function of the place behind the edges of the pages.

## Main definitions

* `SeibergWitten.HeegaardPlug.turnAngle r s`: an angle that grows from zero to a right angle.
* `SeibergWitten.HeegaardPlug.stripAngle r s b k f`: the angles on a wide strip.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_turnAngle`: the angle as a function of the
  distance from the zeros.
-/

open Complex Manifold Metric Set Topology
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- An angle that grows from zero to a right angle between `r` and `r + s`. -/
def turnAngle (r s t : ℝ) : ℝ := π / 2 * Real.smoothTransition ((t - r) / s)

theorem contDiff_turnAngle (r s : ℝ) : ContDiff ℝ ∞ (turnAngle r s) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem turnAngle_mem (r s t : ℝ) : turnAngle r s t ∈ Icc 0 (π / 2) :=
  ⟨mul_nonneg (by positivity) (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)⟩

theorem turnAngle_eq_zero {r s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ r) : turnAngle r s t = 0 := by
  rw [turnAngle, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hs), mul_zero]

theorem turnAngle_eq {r s t : ℝ} (hs : 0 < s) (ht : r + s ≤ t) : turnAngle r s t = π / 2 := by
  rw [turnAngle, Real.smoothTransition.one_of_one_le ((one_le_div hs).2 (by linarith)), mul_one]

theorem abs_deriv_turnAngle_le {r s : ℝ} (hs : 0 < s) (t : ℝ) :
    |deriv (turnAngle r s) t| ≤ π / s := by
  have h1 : HasDerivAt (turnAngle r s)
      (π / 2 * (deriv Real.smoothTransition ((t - r) / s) * (1 / s))) t :=
    (HasDerivAt.comp (h₂ := Real.smoothTransition) t
      (Real.smoothTransition.contDiff.differentiable (n := 1) (by simp) _).hasDerivAt
        (((hasDerivAt_id t).sub_const r).div_const s)).const_mul (π / 2)
  have h2 := Real.deriv_smoothTransition_nonneg ((t - r) / s)
  rw [h1.deriv, abs_of_nonneg (by positivity)]
  have h3 := mul_le_mul_of_nonneg_right (Real.deriv_smoothTransition_le_two ((t - r) / s))
    (one_div_nonneg.2 hs.le)
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  ring

/-- Each place of a wide strip is behind an edge of the unit strip or near it. -/
theorem exists_edgeCoord_re_le {g : ℕ} (i : Fin g) (z : ℂ) : ∃ j : Fin g ⊕ Fin g, j.elim id id = i ∧
    (edgeCoord (zeroSign j) z).re ≤ 1 / 2 ∧
      (z.re ∉ Icc 0 1 → (edgeCoord (zeroSign j) z).re < 0) := by
  rcases le_total z.re (1 / 2) with hz | hz
  · have h1 : (edgeCoord (zeroSign (.inr i)) z).re = z.re := by
      change 1 / 2 + -1 * (1 / 2 - z.re) = _
      ring
    exact ⟨.inr i, rfl, h1.trans_le hz, fun h => h1.trans_lt (not_le.1 fun h2 => h ⟨h2, by
      linarith⟩)⟩
  · have h1 : (edgeCoord (zeroSign (.inl i)) z).re = 1 - z.re := by
      change 1 / 2 + 1 * (1 / 2 - z.re) = _
      ring
    exact ⟨.inl i, rfl, by linarith, fun h => by
      linarith [not_le.1 fun h2 : z.re ≤ 1 => h ⟨by linarith, h2⟩]⟩

section Strip

variable {g : ℕ} {r s b k : ℝ} {f : Fin g ⊕ Fin g → ℝ}

/-- The angles on a wide strip, as functions of the place behind the edges of the unit strip. At the
place `f j` the distance from the zero `j` is `b`, and it grows at the speed `k`. -/
def stripAngle (r s b k : ℝ) (f : Fin g ⊕ Fin g → ℝ) (i : Fin g) (z : ℂ) : ℝ :=
  turnAngle r s (b + k * (z.re - f (.inr i))) + turnAngle r s (b + k * (1 - z.re - f (.inl i))) -
    π / 2

theorem contDiff_stripAngle (i : Fin g) : ContDiff ℝ ∞ (stripAngle r s b k f i) := by
  have h1 (l : ℂ →L[ℝ] ℝ) (x y : ℝ) : ContDiff ℝ ∞ fun z => turnAngle r s (b + k * (x + l z - y)) :=
    (contDiff_turnAngle r s).comp (by fun_prop)
  have h2 := ((h1 reCLM 0 (f (.inr i))).add (h1 (-reCLM) 1 (f (.inl i)))).sub
    (contDiff_const (c := π / 2))
  simp only [zero_add, neg_apply, reCLM_apply, ← sub_eq_add_neg] at h2
  exact h2

theorem norm_fderiv_stripAngle_le (hs : 0 < s) (hk : 0 ≤ k) (i : Fin g) (z : ℂ) :
    ‖fderiv ℝ (stripAngle r s b k f i) z‖ ≤ 2 * π / s * k := by
  have h1 (l : ℂ →L[ℝ] ℝ) (hl : ‖l‖ ≤ 1) (x y : ℝ) : ∃ A : ℂ →L[ℝ] ℝ, ‖A‖ ≤ π / s * k ∧
      HasFDerivAt (fun z => turnAngle r s (b + k * (x + l z - y))) A z := by
    have h2 := ((contDiff_turnAngle r s).differentiable (by simp)
      (b + k * (x + l z - y))).hasDerivAt.comp_hasFDerivAt z
        ((((l.hasFDerivAt (x := z)).const_add x).sub_const y).const_mul k |>.const_add b)
    refine ⟨_, ?_, h2⟩
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hk]
    exact mul_le_mul (abs_deriv_turnAngle_le hs _) (mul_le_of_le_one_right hk hl) (by positivity)
      (by positivity)
  obtain ⟨A, hA, h2⟩ := h1 reCLM reCLM_norm.le 0 (f (.inr i))
  obtain ⟨B, hB, h3⟩ := h1 (-reCLM) (by rw [norm_neg, reCLM_norm]) 1 (f (.inl i))
  have h4 := (h2.add h3).sub_const (π / 2)
  simp only [zero_add, neg_apply, reCLM_apply, ← sub_eq_add_neg] at h4
  rw [HasFDerivAt.fderiv (f := stripAngle r s b k f i) h4]
  exact (norm_add_le _ _).trans ((add_le_add hA hB).trans_eq (by ring))

variable (hs : 0 < s) (hk : 0 ≤ k) {j : Fin g ⊕ Fin g} {z : ℂ}
  (hf : ∀ j, r + s ≤ b - k * f j)
include hs hk hf

/-- Behind an edge the angle is a function of the distance from the zero. -/
theorem stripAngle_eq (hz : (edgeCoord (zeroSign j) z).re ≤ 1) :
    stripAngle r s b k f (j.elim id id) z =
      turnAngle r s (b + k * ((edgeCoord (zeroSign j) z).re - f j)) := by
  have key (j : Fin g ⊕ Fin g) (x : ℝ) (hx : 0 ≤ x) : turnAngle r s (b + k * (x - f j)) = π / 2 :=
    turnAngle_eq hs ((hf j).trans (by linarith [mul_nonneg hk hx, mul_sub k x (f j)]))
  obtain i | i := j
  · have h1 : (edgeCoord (zeroSign (.inl i)) z).re = 1 - z.re := by
      change 1 / 2 + 1 * (1 / 2 - z.re) = _
      ring
    rw [h1] at hz ⊢
    exact (congrArg (· + _ - π / 2) (key (.inr i) z.re (by linarith))).trans
      (add_sub_cancel_left _ _)
  · have h1 : (edgeCoord (zeroSign (.inr i)) z).re = z.re := by
      change 1 / 2 + -1 * (1 / 2 - z.re) = _
      ring
    rw [h1] at hz ⊢
    exact (congrArg (_ + · - π / 2) (key (.inl i) (1 - z.re) (by linarith))).trans
      (add_sub_cancel_right _ _)

theorem stripAngle_mem (i : Fin g) (z : ℂ) : stripAngle r s b k f i z ∈ Icc 0 (π / 2) := by
  obtain ⟨j, rfl, hz, -⟩ := exists_edgeCoord_re_le i z
  exact (stripAngle_eq hs hk hf (by linarith)).symm ▸ turnAngle_mem _ _ _

/-- Over the pages the angle is a right angle. -/
theorem stripAngle_eq_pi_div_two (i : Fin g) (hz : z.re ∈ Icc 0 1) :
    stripAngle r s b k f i z = π / 2 := by
  have h1 : (edgeCoord (zeroSign (.inr i)) z).re = z.re := by
    change 1 / 2 + -1 * (1 / 2 - z.re) = _
    ring
  have h2 := stripAngle_eq hs hk hf (h1.trans_le hz.2)
  rw [h1] at h2
  exact h2.trans (turnAngle_eq hs ((hf _).trans
    (by linarith [mul_nonneg hk hz.1, mul_sub k z.re (f (.inr i))])))

end Strip

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **The angle as a function of the distance from the zeros** of an aligned field: it is zero near
them and right far from them. -/
theorem AlignedField.exists_turnAngle (N : AlignedField F A H P ν ε δ μ B) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) (hB : r + s < B) : ∃ ψ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ ∧
      (∀ j, ∀ p ∈ ball 0 B, ψ (N.handle j p) = turnAngle r s ‖p‖) ∧
        ∀ y, (∀ j, y ∉ N.handle j '' closedBall 0 (r + s)) → ψ y = π / 2 := by
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => π / 2 - turnAngle r s ‖p‖ := by
    refine contDiff_const.sub (contDiff_iff_contDiffAt.2 fun p => ?_)
    by_cases hp : p = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (hp ▸ mem_ball_self hr : p ∈ ball 0 r)] with q hq
      exact turnAngle_eq_zero hs.le (mem_ball_zero_iff.1 hq).le
    · exact (contDiff_turnAngle r s).contDiffAt.comp p (contDiffAt_norm ℝ hp)
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (r + s) ⊆ ball 0 B :=
    closedBall_subset_ball hB
  have hsrc (j) : (N.handle j).source = ball 0 B := (N.isScaled j).source_eq
  have h0 (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∉ closedBall 0 (r + s)) :
      π / 2 - turnAngle r s ‖p‖ = 0 := by
    rw [turnAngle_eq hs (le_of_lt (by simpa using hp)), sub_self]
  let β (j) (y : M) : ℝ := (N.handle j).target.indicator
    ((fun p => π / 2 - turnAngle r s ‖p‖) ∘ (N.handle j).symm) y
  refine ⟨fun y => π / 2 - ∑ j, β j y, contMDiff_const.sub (contMDiff_finsetSum fun j _ =>
    (N.isScaled j).isSmoothChart.contMDiff_indicator h1.contDiffOn (isCompact_closedBall 0 (r + s))
      ((hsrc j).symm ▸ hsub) fun p _ => h0 p), fun j p hp => ?_, fun y hy => ?_⟩
  · have h2 := (N.handle j).map_source ((hsrc j).symm ▸ hp)
    have h3 : ∑ i, β i (N.handle j p) = π / 2 - turnAngle r s ‖p‖ := by
      refine (Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hij =>
        indicator_of_notMem (fun h => ?_) _).trans ?_
      · exact disjoint_left.1 (N.disjoint_wide hij) (.inl h) (.inl h2)
      · exact (indicator_of_mem h2 _).trans
          (by rw [Function.comp_apply, (N.handle j).left_inv ((hsrc j).symm ▸ hp)])
    exact (congrArg (π / 2 - ·) h3).trans (sub_sub_cancel _ _)
  · refine (sub_eq_self.2 (Finset.sum_eq_zero fun j _ => indicator_apply_eq_zero.2 fun hyj => ?_))
    exact h0 _ fun h => hy j ⟨_, h, (N.handle j).right_inv hyj⟩

end SeibergWitten.HeegaardPlug
