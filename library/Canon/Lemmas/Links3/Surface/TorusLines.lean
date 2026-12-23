/-
Closed geodesics of the flat torus.
-/
import Canon.Lemmas.Trisection.TorusCurves
import Canon.Trisection.Diagram

/-!
# Closed geodesics of the flat torus

For coprime integers `a`, `b` the line in the direction `(a, b)` through a point `p` of the plane
closes up on the flat torus after one turn and is a smoothly embedded circle there.

## Main definition

* `TorusLines.line p a b`: the closed geodesic.

## Main results

* `TorusLines.line_exp_eq_iff`: the common points of two closed geodesics.
* `TorusLines.isSmoothEmbedding_line`: they are smoothly embedded.
* `TorusLines.velocity_line`, `TorusLines.isCrossing_line`: their velocity is constant, and they
  cross.
* `TorusLines.range_inter_range`: a horizontal and a vertical one have one common point.
* `TorusLines.disjoint_horizontal`, `TorusLines.disjoint_vertical`: parallel ones are disjoint.
* `TorusLines.range_ne_range`, `TorusLines.range_ne_range_two`: they are different sets.
-/

open Set Module
open scoped Manifold ContDiff Real

noncomputable section

namespace TorusLines

open Manifold

/-- The line of the plane over a closed geodesic, with the period `2 π`. -/
def path (p : EuclideanSpace ℝ (Fin 2)) (a b : ℤ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  p + (t / (2 * π)) • !₂[(a : ℝ), b]

/-- The closed geodesic of the torus in the direction `(a, b)` through the point `p`. -/
def line (p : EuclideanSpace ℝ (Fin 2)) (a b : ℤ) : Circle → FlatTorus 2 :=
  circleDescent fun t => FlatTorus.proj (path p a b t)

variable {p q : EuclideanSpace ℝ (Fin 2)} {a b c d : ℤ}

/-- The line has constant velocity. -/
theorem hasDerivAt_path (t : ℝ) :
    HasDerivAt (path p a b) ((2 * π)⁻¹ • !₂[(a : ℝ), b]) t := by
  have h := (((hasDerivAt_id t).div_const (2 * π)).smul_const !₂[(a : ℝ), b]).const_add p
  rwa [one_div] at h

/-- After one turn the line has moved by the integral vector `(a, b)`. -/
theorem periodic_proj_path :
    Function.Periodic (fun t => FlatTorus.proj (path p a b t)) (2 * π) := fun t => by
  refine FlatTorus.proj_eq_proj_iff.2 fun i => ⟨if i = 0 then -a else -b, ?_⟩
  have hpi := Real.pi_ne_zero
  fin_cases i <;> simp [path] <;> (field_simp; ring)

/-- The points of a closed geodesic. -/
theorem line_exp (t : ℝ) : line p a b (Circle.exp t) = FlatTorus.proj (path p a b t) :=
  circleDescent_exp periodic_proj_path t

/-- The common points of two closed geodesics. -/
theorem line_exp_eq_iff {s t : ℝ} : line p a b (Circle.exp s) = line q c d (Circle.exp t) ↔
    (∃ m : ℤ, p 0 + s / (2 * π) * a = q 0 + t / (2 * π) * c + m) ∧
      ∃ n : ℤ, p 1 + s / (2 * π) * b = q 1 + t / (2 * π) * d + n := by
  rw [line_exp, line_exp, FlatTorus.proj_eq_proj_iff, Fin.forall_fin_two]
  constructor
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    exact ⟨⟨-m, by simp [path] at hm; push_cast; linarith⟩,
      -n, by simp [path] at hn; push_cast; linarith⟩
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    exact ⟨⟨-m, by simp [path]; linarith⟩, -n, by simp [path]; linarith⟩

/-- A closed geodesic is smooth. -/
theorem contMDiff_proj_path :
    ContMDiff 𝓘(ℝ) (𝓡 2) ∞ fun t => FlatTorus.proj (path p a b t) :=
  (FlatTorus.contMDiff_proj ∞).comp
    (contDiff_const.add ((contDiff_id.div_const _).smul contDiff_const)).contMDiff

/-- The velocity of a closed geodesic, read along the line. -/
theorem mfderiv_proj_path (t : ℝ) :
    mfderiv 𝓘(ℝ) (𝓡 2) (fun t => FlatTorus.proj (path p a b t)) t (1 : ℝ) =
      (2 * π)⁻¹ • !₂[(a : ℝ), b] := by
  have hm : HasMFDerivAt 𝓘(ℝ) (𝓡 2) (fun t => FlatTorus.proj (path p a b t)) t
      ((mfderiv (𝓡 2) (𝓡 2) (FlatTorus.proj (d := 2)) (path p a b t)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ ((2 * π)⁻¹ • !₂[(a : ℝ), b]))) :=
    (((FlatTorus.contMDiff_proj 1).mdifferentiableAt one_ne_zero).hasMFDerivAt).comp t
      (hasDerivAt_path t).hasFDerivAt.hasMFDerivAt
  rw [hm.mfderiv, FlatTorus.mfderiv_proj]
  exact one_smul ℝ _

/-- The velocity of a closed geodesic is constant. -/
theorem velocity_line (t : ℝ) :
    Trisection.velocity (line p a b) t = (2 * π)⁻¹ • !₂[(a : ℝ), b] := by
  rw [Trisection.velocity, show (fun θ : ℝ => line p a b (Circle.exp θ)) =
    fun t => FlatTorus.proj (path p a b t) from funext line_exp]
  exact mfderiv_proj_path t

/-- Two closed geodesics cross at each common point with the sign of the determinant of their
directions. -/
theorem isCrossing_line {s t : ℝ} {ε : ℤˣ}
    (he : line p a b (Circle.exp s) = line q c d (Circle.exp t))
    (hd : 0 < ((ε : ℤ) : ℝ) * (a * d - b * c)) :
    Trisection.IsCrossing (FlatTorus.orientation 2) (line p a b) (line q c d) s t ε := by
  refine ⟨he, fun e hor => Trisection.TorusCurves.det_pos hor ?_⟩
  rw [velocity_line, velocity_line]
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hpi : (0 : ℝ) < (2 * π)⁻¹ * (2 * π)⁻¹ := by positivity
  calc (0 : ℝ) < (2 * π)⁻¹ * (2 * π)⁻¹ * (((ε : ℤ) : ℝ) * (a * d - b * c)) := mul_pos hpi hd
    _ = _ := by ring

/-- A closed geodesic passes each of its points once. -/
theorem exists_int_of_line_eq (h : IsCoprime a b) {s t : ℝ}
    (he : line p a b (Circle.exp s) = line p a b (Circle.exp t)) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := line_exp_eq_iff.1 he
  obtain ⟨u, v, huv⟩ := h
  have hpi := Real.pi_ne_zero
  refine ⟨u * m + v * n, ?_⟩
  have huv' : (u : ℝ) * a + v * b = 1 := by exact_mod_cast huv
  have h1 : s / (2 * π) - t / (2 * π) = u * m + v * n := by
    linear_combination (u : ℝ) * hm + (v : ℝ) * hn - (s / (2 * π) - t / (2 * π)) * huv'
  push_cast
  rw [← h1]
  field_simp

/-- A closed geodesic is a smoothly embedded circle. -/
theorem isSmoothEmbedding_line (h : IsCoprime a b) :
    IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (line p a b) := by
  refine isSmoothEmbedding_circleDescent (by simp) contMDiff_proj_path periodic_proj_path
    (fun t h0 => ?_) fun s t hst => exists_int_of_line_eq (p := p) h ?_
  · have h1 := (mfderiv_proj_path (p := p) (a := a) (b := b) t).symm.trans
      (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => A (1 : ℝ)) h0)
    have hpi : (2 * π)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    have h2 := (smul_eq_zero.1 h1).resolve_left hpi
    have ha : (a : ℝ) = 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h2
    have hb : (b : ℝ) = 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h2
    obtain ⟨u, v, huv⟩ := h
    rw [Int.cast_eq_zero.1 ha, Int.cast_eq_zero.1 hb] at huv
    simp at huv
  · rw [line_exp, line_exp]
    exact hst

/-- A horizontal geodesic passes the points of its height. -/
theorem horizontal_exp (x : ℝ) : line p 1 0 (Circle.exp (2 * π * (x - p 0))) =
    FlatTorus.proj !₂[x, p 1] := by
  have hpi := Real.pi_ne_zero
  rw [line_exp]
  congr 1
  ext i
  fin_cases i <;> simp [path]

/-- A vertical geodesic passes the points over its foot. -/
theorem vertical_exp (y : ℝ) : line q 0 1 (Circle.exp (2 * π * (y - q 1))) =
    FlatTorus.proj !₂[q 0, y] := by
  have hpi := Real.pi_ne_zero
  rw [line_exp]
  congr 1
  ext i
  fin_cases i <;> simp [path]

/-- A horizontal and a vertical geodesic have exactly one common point. -/
theorem range_inter_range :
    range (line p 1 0) ∩ range (line q 0 1) = {FlatTorus.proj !₂[q 0, p 1]} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2
    ⟨⟨_, horizontal_exp (q 0)⟩, _, vertical_exp (p 1)⟩)
  rintro _ ⟨⟨u, rfl⟩, v, hv⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨t, rfl⟩ := Circle.exp_surjective v
  obtain ⟨⟨m, hm⟩, -⟩ := line_exp_eq_iff.1 hv
  have hpi := Real.pi_ne_zero
  rw [mem_singleton_iff, ← horizontal_exp]
  congr 1
  refine Circle.exp_eq_exp.2 ⟨-m, ?_⟩
  have h : s / (2 * π) = q 0 - p 0 - m := by
    simp at hm
    linarith
  rw [div_eq_iff (by positivity)] at h
  push_cast
  linarith

/-- Horizontal geodesics of different heights are disjoint. -/
theorem disjoint_horizontal (h : ∀ n : ℤ, p 1 ≠ q 1 + n) :
    Disjoint (range (line p 1 0)) (range (line q 1 0)) := by
  rw [disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨t, rfl⟩ := Circle.exp_surjective v
  obtain ⟨-, n, hn⟩ := line_exp_eq_iff.1 hv.symm
  exact h n (by simpa using hn)

/-- Vertical geodesics with different feet are disjoint. -/
theorem disjoint_vertical (h : ∀ n : ℤ, p 0 ≠ q 0 + n) :
    Disjoint (range (line p 0 1)) (range (line q 0 1)) := by
  rw [disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨t, rfl⟩ := Circle.exp_surjective v
  obtain ⟨⟨n, hn⟩, -⟩ := line_exp_eq_iff.1 hv.symm
  exact h n (by simpa using hn)

/-- Half a turn is not a number of turns. -/
theorem not_turn {m : ℤ} (h : π - 0 = m * (2 * π)) : False := by
  have h1 : π * (2 * m - 1) = 0 := by linarith
  have h2 : (2 * m - 1 : ℝ) = 0 := (mul_eq_zero.1 h1).resolve_left Real.pi_ne_zero
  have : 2 * m - 1 = 0 := by exact_mod_cast h2
  omega

/-- A horizontal and a vertical geodesic are different. -/
theorem range_ne_range : range (line p 1 0) ≠ range (line q 0 1) := fun h => by
  have hm : ∀ s, line p 1 0 (Circle.exp s) ∈ range (line p 1 0) ∩ range (line q 0 1) :=
    fun s => ⟨⟨_, rfl⟩, h ▸ ⟨_, rfl⟩⟩
  simp only [range_inter_range, mem_singleton_iff] at hm
  obtain ⟨k, hk⟩ := exists_int_of_line_eq isCoprime_one_left ((hm π).trans (hm 0).symm)
  exact not_turn hk

/-- The geodesics of the slopes `0` and `2` through one point are different. -/
theorem range_ne_range_two : range (line 0 1 0) ≠ range (line 0 1 2) := fun h => by
  have hpi := Real.pi_ne_zero
  obtain ⟨u, hu⟩ : line 0 1 2 (Circle.exp (π / 2)) ∈ range (line 0 1 0) := h ▸ ⟨_, rfl⟩
  obtain ⟨v, rfl⟩ := Circle.exp_surjective u
  obtain ⟨-, n, hn⟩ := line_exp_eq_iff.1 hu
  simp at hn
  field_simp at hn
  have : (1 : ℤ) + 2 * n = 0 := by
    have : (1 : ℝ) + 2 * n = 0 := by linarith
    exact_mod_cast this
  omega

end TorusLines

end
