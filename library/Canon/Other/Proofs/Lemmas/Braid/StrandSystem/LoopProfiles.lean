import Canon.Other.Proofs.Lemmas.Analysis.SmoothCutOff
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Ramp
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Loops
import Canon.Other.Proofs.Knot.Link.Basic

/-!
# Profiles for removing a loop round the axis

A change of time in which more than one unit of time passes during less than one, made from a
cut-off: it is the identity before a time `θ₁`, takes away one unit by `1 + θ₂` and always
increases. Repeated, it reparametrises the circle.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology
open Real (smoothTransition)

namespace Canon.StrandSystem

variable {θ₁ θ₂ x : ℝ}

/-- The margin of the change of time. -/
def timeMargin (θ₁ θ₂ : ℝ) : ℝ := (θ₂ - θ₁) / 4

/-- The change of time: one unit of time disappears between `θ₁` and `1 + θ₂`. -/
def loopTime (θ₁ θ₂ x : ℝ) : ℝ :=
  x - Braiding.step (timeMargin θ₁ θ₂ / (1 + 2 * timeMargin θ₁ θ₂))
    ((x - (θ₁ + timeMargin θ₁ θ₂)) / (1 + 2 * timeMargin θ₁ θ₂))

/-- The change of time is smooth. -/
lemma contDiff_loopTime : ContDiff ℝ ∞ (loopTime θ₁ θ₂) :=
  contDiff_id.sub (Braiding.contDiff_step.comp (by fun_prop))

/-- Up to `θ₁` the change of time is the identity. -/
lemma loopTime_of_le (h : θ₁ < θ₂) (hx : x ≤ θ₁) : loopTime θ₁ θ₂ x = x := by
  have hd : 0 < timeMargin θ₁ θ₂ := div_pos (sub_pos.2 h) four_pos
  rw [loopTime, Braiding.step_eq_zero (by positivity), sub_zero]
  rw [← neg_div, div_le_div_iff_of_pos_right (by positivity)]
  linarith

/-- From `1 + θ₂` on one unit of time has gone. -/
lemma loopTime_of_ge (h : θ₁ < θ₂) (hx : 1 + θ₂ ≤ x) : loopTime θ₁ θ₂ x = x - 1 := by
  have hd : 0 < timeMargin θ₁ θ₂ := div_pos (sub_pos.2 h) four_pos
  have e : θ₂ = θ₁ + 4 * timeMargin θ₁ θ₂ := by simp only [timeMargin]; ring
  rw [loopTime, Braiding.step_eq_one (by positivity)]
  rw [one_add_div (by positivity), div_le_div_iff_of_pos_right (by positivity)]
  linarith

/-- The changed time has positive speed. -/
lemma deriv_loopTime_pos (h : θ₁ < θ₂) (x : ℝ) : 0 < deriv (loopTime θ₁ θ₂) x := by
  have hd : 0 < timeMargin θ₁ θ₂ := div_pos (sub_pos.2 h) four_pos
  set D := 1 + 2 * timeMargin θ₁ θ₂ with hD
  set e := timeMargin θ₁ θ₂ / D
  set y := (x - (θ₁ + timeMargin θ₁ θ₂)) / D
  have he : 0 < e := by positivity
  have hs : HasDerivAt (fun z : ℝ => (z - (θ₁ + timeMargin θ₁ θ₂)) / D) (1 / D) x :=
    ((hasDerivAt_id' x).sub_const _).div_const D
  have hd' : HasDerivAt (loopTime θ₁ θ₂) (1 - Braiding.stepSlope e y * (1 / D)) x := by
    have hc : HasDerivAt (Braiding.step e ∘ fun z => (z - (θ₁ + timeMargin θ₁ θ₂)) / D)
        (Braiding.stepSlope e y * (1 / D)) x :=
      (Braiding.hasDerivAt_step he.ne' y).comp x hs
    exact (hasDerivAt_id' x).fun_sub hc
  rw [hd'.deriv]
  have h₁ : Braiding.stepSlope e y ≤ 1 := by
    have h₂ : Braiding.rampSlope (y / e) ≤ 1 := smoothTransition.le_one _
    have h₃ : 0 ≤ Braiding.rampSlope ((y - 1) / e) := smoothTransition.nonneg _
    simp only [Braiding.stepSlope]
    linarith
  have h₄ : 1 / D < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have h₅ : 0 < 1 / D := by positivity
  nlinarith

/-- The change of time increases. -/
lemma strictMono_loopTime (h : θ₁ < θ₂) : StrictMono (loopTime θ₁ θ₂) :=
  strictMono_of_deriv_pos (deriv_loopTime_pos h)

/-- Repeating the change of time: the first of `m + 2` units of time, counted from a loop at the
last two, are sent onto `m + 1`. -/
theorem exists_circleReparam_loopTime (h₁ : 0 < θ₁) (h : θ₁ < θ₂) (h₂ : θ₂ < 1) (m : ℕ) :
    ∃ g : CircleReparam, ∀ t ∈ Icc (0 : ℝ) 1,
      ((m : ℝ) + 1) * g.toFun t = loopTime θ₁ θ₂ (((m : ℝ) + 2) * t - m) + m := by
  set F : ℝ → ℝ := fun t => (loopTime θ₁ θ₂ (((m : ℝ) + 2) * t - m) + m) / (m + 1) with hF
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hFs : ContDiff ℝ ∞ F := ((contDiff_loopTime.comp (by fun_prop)).add
    contDiff_const).div_const _
  have hFd : ∀ t, 0 < deriv F t := fun t => by
    have hl : HasDerivAt (fun t : ℝ => ((m : ℝ) + 2) * t - m) (((m : ℝ) + 2) * 1) t :=
      ((hasDerivAt_id' t).const_mul _).sub_const _
    rw [show deriv F t = _ from
      (((((contDiff_loopTime.differentiable (by simp)) _).hasDerivAt.comp t hl).add_const
        (m : ℝ)).div_const ((m : ℝ) + 1)).deriv]
    exact div_pos (mul_pos (deriv_loopTime_pos h _) (by positivity)) (by positivity)
  set η : ℝ := min θ₁ (1 - θ₂) / ((m : ℝ) + 2) with hη
  have hη₀ : 0 < η := div_pos (lt_min h₁ (sub_pos.2 h₂)) (by positivity)
  have hη₁ : η ≤ 1 := (div_le_one (by positivity)).2 (by linarith [min_le_right θ₁ (1 - θ₂)])
  have hper : ∀ x, |x| < η → (fun t => F t - t) (x + 1) = (fun t => F t - t) x := by
    intro x hx
    rw [hη, lt_div_iff₀ (by positivity)] at hx
    have hx' := abs_lt.1 (show |x * ((m : ℝ) + 2)| < min θ₁ (1 - θ₂) by
      rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < m + 2)])
    have e₁ := min_le_left θ₁ (1 - θ₂)
    have e₂ := min_le_right θ₁ (1 - θ₂)
    simp only [hF]
    rw [loopTime_of_le h (by linarith [hx'.2] : ((m : ℝ) + 2) * x - m ≤ θ₁),
      loopTime_of_ge h (by linarith [hx'.1] : 1 + θ₂ ≤ ((m : ℝ) + 2) * (x + 1) - m)]
    field_simp
    ring
  set T : ℝ → ℝ := fun t => (fun t => F t - t) (1 * Int.fract t) + t with hT
  have hadd : ∀ t, T (t + 1) = T t + 1 := fun t => by simp [hT, add_assoc]
  have heq : ∀ t ∈ Ioo (-η) 1, T t = F t := fun t ht => by
    have e : (fun t => F t - t) (1 * Int.fract (t / 1)) = (fun t => F t - t) t :=
      mul_fract_div_eq (H := fun t => F t - t) one_pos hper hη₁ ht
    simp only [div_one] at e
    simp only [hT, e]
    ring
  have hTs : ContDiff ℝ ∞ T :=
    (contDiff_mul_fract (H := fun t => F t - t) (l := 1) hper hη₀ (hFs.sub contDiff_id)).add
      contDiff_id
  refine ⟨⟨T, hTs, fun t => ?_, hadd⟩, fun t ht => ?_⟩
  · have hp : ∀ (k : ℤ) x, T (x + k) = T x + k := fun k x => by
      simp [hT, add_assoc]
    have e : T = fun x => T (x + ((-⌊t⌋ : ℤ) : ℝ)) + ⌊t⌋ := funext fun x => by
      rw [hp]; push_cast; ring
    have hnear : T =ᶠ[𝓝 (Int.fract t)] F := by
      filter_upwards [Ioo_mem_nhds (by linarith [Int.fract_nonneg t] : -η < Int.fract t)
        (Int.fract_lt_one t)] with x hx using heq x hx
    rw [e, deriv_add_const', deriv_comp_add_const,
      show t + ((-⌊t⌋ : ℤ) : ℝ) = Int.fract t by push_cast; rw [Int.fract]; ring, hnear.deriv_eq]
    exact hFd _
  · rcases ht.2.eq_or_lt with rfl | h1
    · show ((m : ℝ) + 1) * T 1 = _
      rw [show T 1 = T 0 + 1 by rw [← hadd, zero_add], heq 0 ⟨by linarith, one_pos⟩]
      simp only [hF]
      rw [loopTime_of_le h (by linarith : ((m : ℝ) + 2) * 0 - m ≤ θ₁),
        loopTime_of_ge h (by linarith : 1 + θ₂ ≤ ((m : ℝ) + 2) * 1 - m)]
      field_simp
      ring
    · show ((m : ℝ) + 1) * T t = _
      rw [heq t ⟨by linarith [ht.1], h1⟩, hF]
      field_simp

end Canon.StrandSystem
