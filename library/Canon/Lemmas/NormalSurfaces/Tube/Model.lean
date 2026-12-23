/-
Polar coordinates on the model of a tubed piece.
-/
import Canon.Lemmas.NormalSurface.GluingPieces
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The model of a tube in polar coordinates

In the positions of an ordering of the vertices, a point of a flat disc that crosses the edge of
the tube is determined by its last two coordinates `a` and `b`.  Round the centre `(2 r, 2 r)` of
the tube, a direction `s` (measured in turns from the direction of the edge) meets the boundary
of either disc in one point.  So the tubed model is the image of the strip `[0, 1] × [0, 3]`: the
part `u ≤ 1` covers the first punctured disc, `1 ≤ u ≤ 2` the tube, `2 ≤ u` the second disc, and
only the two ends of the strip lie on the boundary of the tetrahedron.

## Main results

* `NormalSurfaces.IsTube.exists_param`: every point of the model has such coordinates.
* `NormalSurfaces.IsTube.tubeCoords_inj`: only one pair of them, up to the seam.

This file contains lemmas and auxiliary definitions only.
-/

open Set Real

namespace NormalSurfaces

/-- The second coordinate of the point of a flat disc whose last two are `a` and `b`. -/
noncomputable def flatSol (C : Fin 4 → ℝ) (a b : ℝ) : ℝ :=
  (-(C 2 * a) - C 3 * b - C 0 * (1 - a - b)) / (C 1 - C 0)

/-- The point of a flat disc over `(a, b)`. -/
noncomputable def flatCoords (C : Fin 4 → ℝ) (a b : ℝ) : Fin 4 → ℝ :=
  ![1 - a - b - flatSol C a b, flatSol C a b, a, b]

/-- The angle of the direction `s`. -/
noncomputable def tubeAngle (s : ℝ) : ℝ :=
  2 * π * s + 5 * π / 4

/-- The rate at which the coordinates change from the centre in the direction `s`. -/
noncomputable def flatSlope (C : Fin 4 → ℝ) (r s : ℝ) (k : Fin 4) : ℝ :=
  flatCoords C (2 * r + cos (tubeAngle s)) (2 * r + sin (tubeAngle s)) k -
    flatCoords C (2 * r) (2 * r) k

/-- The reciprocal of the distance from the centre to the boundary in the direction `s`. -/
noncomputable def boundaryRate (C : Fin 4 → ℝ) (r s : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    fun k => -flatSlope C r s k / flatCoords C (2 * r) (2 * r) k

/-- The distance from the centre to the boundary of the disc in the direction `s`. -/
noncomputable def boundaryRadius (C : Fin 4 → ℝ) (r s : ℝ) : ℝ :=
  (boundaryRate C r s)⁻¹

/-- The distance from the centre at the height `u` of the strip. -/
noncomputable def tubeDist (C D : Fin 4 → ℝ) (r s u : ℝ) : ℝ :=
  r + max (1 - u) 0 * (boundaryRadius C r s - r) + max (u - 2) 0 * (boundaryRadius D r s - r)

/-- The share of the second disc at the height `u`. -/
noncomputable def tubeShare (u : ℝ) : ℝ :=
  min (max (u - 1) 0) 1

/-- The point `(s, u)` of the strip, in the positions of the ordering. -/
noncomputable def tubeCoords (C D : Fin 4 → ℝ) (r s u : ℝ) : Fin 4 → ℝ := fun k =>
  (1 - tubeShare u) * flatCoords C (2 * r + tubeDist C D r s u * cos (tubeAngle s))
      (2 * r + tubeDist C D r s u * sin (tubeAngle s)) k +
    tubeShare u * flatCoords D (2 * r + tubeDist C D r s u * cos (tubeAngle s))
      (2 * r + tubeDist C D r s u * sin (tubeAngle s)) k

/-- The coefficients of one disc of a tube with centre `(2 r, 2 r)`: it crosses the edge of the
tube, and the closed disc of radius `r` round the centre lies inside its projection. -/
structure IsTubeSide (C : Fin 4 → ℝ) (r : ℝ) : Prop where
  /-- The first end of the edge is on the negative side. -/
  neg : C 0 < 0
  /-- The second end of the edge is on the positive side. -/
  pos : 0 < C 1
  /-- The radius is positive. -/
  radius_pos : 0 < r
  /-- Over the closed small disc all coordinates are positive. -/
  inner : ∀ a b : ℝ, (a - 2 * r) ^ 2 + (b - 2 * r) ^ 2 ≤ r ^ 2 →
    ∀ k, 0 < flatCoords C a b k

/-- The coefficients of the two discs of a tube: their flat discs do not meet. -/
structure IsTube (C D : Fin 4 → ℝ) (r : ℝ) : Prop where
  /-- The first disc. -/
  fst : IsTubeSide C r
  /-- The second disc. -/
  snd : IsTubeSide D r
  /-- No point is on both discs. -/
  apart : ∀ a b : ℝ, (∀ k, 0 ≤ flatCoords C a b k) → flatSol C a b ≠ flatSol D a b

/-- The coordinates add up to one. -/
theorem sum_flatCoords (C : Fin 4 → ℝ) (a b : ℝ) : ∑ k, flatCoords C a b k = 1 := by
  simp [flatCoords, Fin.sum_univ_four]
  ring

/-- The coordinates of the strip add up to one. -/
theorem sum_tubeCoords (C D : Fin 4 → ℝ) (r s u : ℝ) : ∑ k, tubeCoords C D r s u k = 1 := by
  simp only [tubeCoords, Finset.sum_add_distrib, ← Finset.mul_sum, sum_flatCoords]
  ring

/-- Along a ray from the centre the coordinates change at the rate of its direction. -/
theorem flatCoords_ray (C : Fin 4 → ℝ) (r s ρ : ℝ) (k : Fin 4) :
    flatCoords C (2 * r + ρ * cos (tubeAngle s)) (2 * r + ρ * sin (tubeAngle s)) k =
      flatCoords C (2 * r) (2 * r) k + ρ * flatSlope C r s k := by
  fin_cases k <;> simp [flatSlope, flatCoords, flatSol] <;> ring

/-- A direction read off a point of the plane. -/
theorem exists_direction {x y ρ : ℝ} (hρ : 0 < ρ) (h : x ^ 2 + y ^ 2 = ρ ^ 2) :
    ∃ s ∈ Ico (0 : ℝ) 1, x = ρ * cos (tubeAngle s) ∧ y = ρ * sin (tubeAngle s) := by
  have hn : ‖(⟨x, y⟩ : ℂ)‖ = ρ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hρ.le, ← h, Complex.sq_norm, Complex.normSq_mk]
    ring
  set φ := Complex.arg (⟨x, y⟩ : ℂ)
  set s₀ := (φ - 5 * π / 4) / (2 * π)
  refine ⟨Int.fract s₀, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  have hθ : tubeAngle (Int.fract s₀) = φ + (-⌊s₀⌋ : ℤ) * (2 * π) := by
    rw [tubeAngle, Int.fract]
    simp only [s₀]
    push_cast
    field_simp
    ring
  rw [hθ, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  constructor
  · have := Complex.norm_mul_cos_arg (⟨x, y⟩ : ℂ)
    rw [hn] at this
    exact this.symm
  · have := Complex.norm_mul_sin_arg (⟨x, y⟩ : ℂ)
    rw [hn] at this
    exact this.symm

/-- A direction is determined by its cosine and sine up to whole turns. -/
theorem exists_int_of_direction_eq {s t : ℝ} (hc : cos (tubeAngle s) = cos (tubeAngle t))
    (hs : sin (tubeAngle s) = sin (tubeAngle t)) : ∃ m : ℤ, s = t + m := by
  obtain ⟨m, hm⟩ := (Real.Angle.angle_eq_iff_two_pi_dvd_sub).1
    (Real.Angle.cos_sin_inj hc hs)
  refine ⟨m, ?_⟩
  simp only [tubeAngle] at hm
  have h2 : 2 * π * (s - t - m) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h | h
  · linarith [pi_pos]
  · linarith

/-- The seam direction points at the edge of the tube. -/
theorem cos_sin_tubeAngle_zero :
    cos (tubeAngle 0) = -(√2 / 2) ∧ sin (tubeAngle 0) = -(√2 / 2) := by
  have h : tubeAngle 0 = π / 4 + π := by simp [tubeAngle]; ring
  rw [h, cos_add_pi, sin_add_pi, cos_pi_div_four, sin_pi_div_four]
  exact ⟨rfl, rfl⟩

/-- One turn changes nothing. -/
theorem flatSlope_one (C : Fin 4 → ℝ) (r : ℝ) : flatSlope C r 1 = flatSlope C r 0 := by
  have h : tubeAngle 1 = tubeAngle 0 + 2 * π := by simp [tubeAngle]; ring
  funext k
  simp only [flatSlope, h, cos_add_two_pi, sin_add_two_pi]

/-- The two ends of the strip in the direction of a turn are one. -/
theorem tubeCoords_one (C D : Fin 4 → ℝ) (r u : ℝ) :
    tubeCoords C D r 1 u = tubeCoords C D r 0 u := by
  have h : tubeAngle 1 = tubeAngle 0 + 2 * π := by simp [tubeAngle]; ring
  funext k
  simp only [tubeCoords, tubeDist, boundaryRadius, boundaryRate, flatSlope_one, h,
    cos_add_two_pi, sin_add_two_pi]

/-- The slope is continuous in the direction. -/
theorem continuous_flatSlope (C : Fin 4 → ℝ) (r : ℝ) (k : Fin 4) :
    Continuous fun s => flatSlope C r s k := by
  fin_cases k <;> simp [flatSlope, flatCoords, flatSol, tubeAngle] <;> fun_prop

namespace IsTubeSide

variable {C : Fin 4 → ℝ} {r : ℝ}

/-- The centre is inside. -/
theorem centre_pos (h : IsTubeSide C r) (k : Fin 4) : 0 < flatCoords C (2 * r) (2 * r) k :=
  h.inner _ _ (by nlinarith [sq_nonneg r]) k

/-- Every direction leaves the disc. -/
theorem boundaryRate_pos (h : IsTubeSide C r) (s : ℝ) : 0 < boundaryRate C r s := by
  by_contra hle
  push Not at hle
  have hk : ∀ k, 0 ≤ flatSlope C r s k := fun k => by
    have h1 := (Finset.le_sup' (fun k => -flatSlope C r s k / flatCoords C (2 * r) (2 * r) k)
      (Finset.mem_univ k)).trans hle
    rw [div_le_iff₀ (h.centre_pos k), zero_mul] at h1
    linarith
  have hsum : ∑ k, flatSlope C r s k = 0 := by
    simp [flatSlope, Finset.sum_sub_distrib, sum_flatCoords]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hk k).1 hsum
  have h2 := hz 2 (Finset.mem_univ _)
  have h3 := hz 3 (Finset.mem_univ _)
  simp [flatSlope, flatCoords] at h2 h3
  nlinarith [cos_sq_add_sin_sq (tubeAngle s)]

/-- The rate is continuous in the direction. -/
theorem continuous_boundaryRadius (h : IsTubeSide C r) :
    Continuous (boundaryRadius C r) :=
  (Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ =>
    ((continuous_flatSlope C r k).neg.div_const _)).inv₀ fun s => (h.boundaryRate_pos s).ne'

/-- A point of a ray is in the disc exactly up to the boundary. -/
theorem forall_nonneg_iff (h : IsTubeSide C r) {s ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∀ k, 0 ≤ flatCoords C (2 * r + ρ * cos (tubeAngle s)) (2 * r + ρ * sin (tubeAngle s)) k) ↔
      ρ ≤ boundaryRadius C r s := by
  rw [boundaryRadius, ← one_div, le_div_iff₀ (h.boundaryRate_pos s)]
  simp only [flatCoords_ray]
  constructor
  · intro hk
    obtain ⟨k, -, hM⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun k => -flatSlope C r s k / flatCoords C (2 * r) (2 * r) k
    rw [boundaryRate, hM, mul_div_assoc', div_le_one (h.centre_pos k)]
    linarith [hk k]
  · intro hle k
    have h1 := mul_le_mul_of_nonneg_left (Finset.le_sup'
      (fun k => -flatSlope C r s k / flatCoords C (2 * r) (2 * r) k) (Finset.mem_univ k)) hρ
    have h2 := h1.trans hle
    rw [mul_div_assoc', div_le_one (h.centre_pos k)] at h2
    linarith

/-- Short of the boundary all coordinates are positive. -/
theorem pos_of_lt (h : IsTubeSide C r) {s ρ : ℝ} (hρ : 0 ≤ ρ) (hlt : ρ < boundaryRadius C r s)
    (k : Fin 4) :
    0 < flatCoords C (2 * r + ρ * cos (tubeAngle s)) (2 * r + ρ * sin (tubeAngle s)) k := by
  rcases hρ.eq_or_lt with rfl | hρ'
  · simpa using h.centre_pos k
  have h1 := (h.forall_nonneg_iff (hρ.trans hlt.le)).2 le_rfl k
  rw [flatCoords_ray] at h1 ⊢
  have hc := h.centre_pos k
  rcases le_or_gt 0 (flatSlope C r s k) with hs | hs
  · positivity
  · nlinarith [mul_pos (sub_pos.2 hlt) (neg_pos.2 hs)]

/-- At the boundary some coordinate vanishes. -/
theorem exists_zero (h : IsTubeSide C r) (s : ℝ) :
    ∃ k, flatCoords C (2 * r + boundaryRadius C r s * cos (tubeAngle s))
      (2 * r + boundaryRadius C r s * sin (tubeAngle s)) k = 0 := by
  obtain ⟨k, -, hM⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun k => -flatSlope C r s k / flatCoords C (2 * r) (2 * r) k
  refine ⟨k, ?_⟩
  have hp := h.boundaryRate_pos s
  rw [boundaryRate, hM] at hp
  rw [flatCoords_ray, boundaryRadius, boundaryRate, hM]
  have hc := (h.centre_pos k).ne'
  have hs : flatSlope C r s k ≠ 0 := fun e => by simp [e] at hp
  field_simp
  ring

/-- The boundary is beyond the small disc. -/
theorem lt_boundaryRadius (h : IsTubeSide C r) (s : ℝ) : r < boundaryRadius C r s := by
  by_contra hle
  push Not at hle
  obtain ⟨k, hk⟩ := h.exists_zero s
  refine (h.inner _ _ ?_ k).ne' hk
  have hR : 0 < boundaryRadius C r s := inv_pos.2 (h.boundaryRate_pos s)
  nlinarith [cos_sq_add_sin_sq (tubeAngle s), mul_le_mul hle hle hR.le h.radius_pos.le]

/-- In the direction of the seam the boundary is at the edge of the tube. -/
theorem boundaryRadius_zero (h : IsTubeSide C r) : boundaryRadius C r 0 = 2 * √2 * r := by
  obtain ⟨hc, hs⟩ := cos_sin_tubeAngle_zero
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hr := h.radius_pos
  have hR : 0 ≤ boundaryRadius C r 0 := (inv_pos.2 (h.boundaryRate_pos 0)).le
  have hd : 0 < C 1 - C 0 := by linarith [h.neg, h.pos]
  refine le_antisymm ?_ ?_
  · have := (h.forall_nonneg_iff hR).2 le_rfl 2
    simp [flatCoords, hc] at this
    nlinarith [sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]
  · refine (h.forall_nonneg_iff (by positivity)).1 fun k => ?_
    have e : 2 * r + 2 * √2 * r * -(√2 / 2) = 0 := by linear_combination (-r) * h2
    rw [hc, hs, e]
    have h0 : flatSol C 0 0 = -C 0 / (C 1 - C 0) := by simp [flatSol]
    have h01 : 0 ≤ flatSol C 0 0 ∧ flatSol C 0 0 ≤ 1 := by
      rw [h0]
      exact ⟨div_nonneg (by linarith [h.neg]) hd.le,
        (div_le_one hd).2 (by linarith [h.pos])⟩
    fin_cases k <;> simp [flatCoords] <;> linarith

end IsTubeSide

/-- The three parts of the strip. -/
theorem tubeShare_cases (u : ℝ) :
    (u ≤ 1 ∧ tubeShare u = 0) ∨ (1 ≤ u ∧ u ≤ 2 ∧ tubeShare u = u - 1) ∨
      (2 ≤ u ∧ tubeShare u = 1) := by
  rcases le_or_gt u 1 with h | h
  · exact Or.inl ⟨h, by simp [tubeShare, max_eq_right (sub_nonpos.2 h)]⟩
  rcases le_or_gt u 2 with h' | h'
  · refine Or.inr (Or.inl ⟨h.le, h', ?_⟩)
    rw [tubeShare, max_eq_left (by linarith), min_eq_left (by linarith)]
  · refine Or.inr (Or.inr ⟨h'.le, ?_⟩)
    rw [tubeShare, max_eq_left (by linarith), min_eq_right (by linarith)]

namespace IsTube

variable {C D : Fin 4 → ℝ} {r : ℝ}

/-- The other disc first. -/
theorem symm (h : IsTube C D r) : IsTube D C r :=
  ⟨h.snd, h.fst, fun a b hD e => h.apart a b (fun k => by
    have := hD k
    fin_cases k <;> simp [flatCoords, e.symm] at this ⊢ <;> linarith) e.symm⟩

/-- The strip read from the other disc. -/
theorem tubeCoords_swap (C D : Fin 4 → ℝ) (r s u : ℝ) :
    tubeCoords D C r s (3 - u) = tubeCoords C D r s u := by
  have hd : tubeDist D C r s (3 - u) = tubeDist C D r s u := by
    simp only [tubeDist, show 1 - (3 - u) = u - 2 by ring, show 3 - u - 2 = 1 - u by ring]
    ring
  have hw : tubeShare (3 - u) = 1 - tubeShare u := by
    rcases tubeShare_cases u with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h2, e⟩ <;>
      rcases tubeShare_cases (3 - u) with ⟨k1, f⟩ | ⟨k1, k2, f⟩ | ⟨k2, f⟩ <;>
      linarith
  funext k
  simp only [tubeCoords, hd, hw]
  ring

/-- The distances on the three parts. -/
theorem tubeDist_cases (h : IsTube C D r) (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 3) :
    (u < 1 → r < tubeDist C D r s u ∧ tubeDist C D r s u ≤ boundaryRadius C r s ∧
      (0 < u → tubeDist C D r s u < boundaryRadius C r s)) ∧
    (1 ≤ u → u ≤ 2 → tubeDist C D r s u = r) ∧
    (2 < u → r < tubeDist C D r s u ∧ tubeDist C D r s u ≤ boundaryRadius D r s ∧
      (u < 3 → tubeDist C D r s u < boundaryRadius D r s)) := by
  have hC := sub_pos.2 (h.fst.lt_boundaryRadius s)
  have hD := sub_pos.2 (h.snd.lt_boundaryRadius s)
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h2 => ?_⟩
  · rw [tubeDist, max_eq_left (by linarith : (0 : ℝ) ≤ 1 - u),
      max_eq_right (by linarith : u - 2 ≤ 0)]
    exact ⟨by nlinarith [mul_pos (sub_pos.2 h1) hC], by nlinarith [mul_nonneg hu.1 hC.le],
      fun h0 => by nlinarith [mul_pos h0 hC]⟩
  · rw [tubeDist, max_eq_right (by linarith : 1 - u ≤ 0),
      max_eq_right (by linarith : u - 2 ≤ 0)]
    ring
  · rw [tubeDist, max_eq_right (by linarith : 1 - u ≤ 0),
      max_eq_left (by linarith : (0 : ℝ) ≤ u - 2)]
    exact ⟨by nlinarith [mul_pos (sub_pos.2 h2) hD],
      by nlinarith [mul_nonneg (sub_nonneg.2 hu.2) hD.le],
      fun h0 => by nlinarith [mul_pos (sub_pos.2 h0) hD]⟩

/-- The distance is never less than the radius. -/
theorem le_tubeDist (h : IsTube C D r) (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 3) :
    r ≤ tubeDist C D r s u := by
  obtain ⟨h1, h2, h3⟩ := h.tubeDist_cases s hu
  rcases lt_or_ge u 1 with e | e
  · exact (h1 e).1.le
  rcases le_or_gt u 2 with e' | e'
  · exact (h2 e e').ge
  · exact (h3 e').1.le

/-- The strip lies in the tetrahedron. -/
theorem tubeCoords_nonneg (h : IsTube C D r) (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 3) (k : Fin 4) :
    0 ≤ tubeCoords C D r s u k := by
  obtain ⟨h1, h2, h3⟩ := h.tubeDist_cases s hu
  have hρ : 0 ≤ tubeDist C D r s u := h.fst.radius_pos.le.trans (h.le_tubeDist s hu)
  rcases tubeShare_cases u with ⟨e1, e⟩ | ⟨e1, e2, e⟩ | ⟨e2, e⟩
  · rw [tubeCoords, e, sub_zero, one_mul, zero_mul, add_zero]
    refine (h.fst.forall_nonneg_iff hρ).2 ?_ k
    rcases e1.eq_or_lt with rfl | hlt
    · rw [h2 le_rfl one_le_two]
      exact (h.fst.lt_boundaryRadius s).le
    · exact (h1 hlt).2.1
  · rw [tubeCoords, h2 e1 e2, e]
    exact add_nonneg
      (mul_nonneg (by linarith)
        (h.fst.pos_of_lt h.fst.radius_pos.le (h.fst.lt_boundaryRadius s) k).le)
      (mul_nonneg (by linarith)
        (h.snd.pos_of_lt h.fst.radius_pos.le (h.snd.lt_boundaryRadius s) k).le)
  · rw [tubeCoords, e, sub_self, zero_mul, one_mul, zero_add]
    refine (h.snd.forall_nonneg_iff hρ).2 ?_ k
    rcases e2.eq_or_lt with rfl | hlt
    · rw [h2 one_le_two le_rfl]
      exact (h.snd.lt_boundaryRadius s).le
    · exact (h3 hlt).2.1

/-- Inside the strip all coordinates are positive. -/
theorem tubeCoords_pos (h : IsTube C D r) (s : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 3) (k : Fin 4) :
    0 < tubeCoords C D r s u k := by
  obtain ⟨h1, h2, h3⟩ := h.tubeDist_cases s (Ioo_subset_Icc_self hu)
  have hρ : 0 ≤ tubeDist C D r s u :=
    h.fst.radius_pos.le.trans (h.le_tubeDist s (Ioo_subset_Icc_self hu))
  have hC := h.fst.lt_boundaryRadius s
  have hD := h.snd.lt_boundaryRadius s
  rcases tubeShare_cases u with ⟨e1, e⟩ | ⟨e1, e2, e⟩ | ⟨e2, e⟩
  · rw [tubeCoords, e, sub_zero, one_mul, zero_mul, add_zero]
    refine h.fst.pos_of_lt hρ ?_ k
    rcases e1.eq_or_lt with rfl | hlt
    · rwa [h2 le_rfl one_le_two]
    · exact (h1 hlt).2.2 hu.1
  · rw [tubeCoords, h2 e1 e2, e]
    have a1 := h.fst.pos_of_lt h.fst.radius_pos.le hC k
    have a2 := h.snd.pos_of_lt h.fst.radius_pos.le hD k
    rcases e2.eq_or_lt with rfl | hlt
    · norm_num [a2]
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) a1)
        (mul_nonneg (by linarith) a2.le)
  · rw [tubeCoords, e, sub_self, zero_mul, one_mul, zero_add]
    refine h.snd.pos_of_lt hρ ?_ k
    rcases e2.eq_or_lt with rfl | hlt
    · rwa [h2 one_le_two le_rfl]
    · exact (h3 hlt).2.2 hu.2

/-- At the first end of the strip some coordinate vanishes. -/
theorem exists_zero_start (h : IsTube C D r) (s : ℝ) : ∃ k, tubeCoords C D r s 0 k = 0 := by
  obtain ⟨k, hk⟩ := h.fst.exists_zero s
  refine ⟨k, ?_⟩
  have hd : tubeDist C D r s 0 = boundaryRadius C r s := by
    simp [tubeDist]
  simp [tubeCoords, tubeShare, hd, hk]

/-- At the second end of the strip some coordinate vanishes. -/
theorem exists_zero_finish (h : IsTube C D r) (s : ℝ) : ∃ k, tubeCoords C D r s 3 k = 0 := by
  obtain ⟨k, hk⟩ := h.symm.exists_zero_start s
  exact ⟨k, by rwa [← sub_zero (3 : ℝ), ← tubeCoords_swap C D r s, sub_sub_cancel]⟩

/-- In the direction of the seam the ends of the strip are on the edge of the tube. -/
theorem tubeCoords_seam_start (h : IsTube C D r) :
    tubeCoords C D r 0 0 2 = 0 ∧ tubeCoords C D r 0 0 3 = 0 := by
  obtain ⟨hc, hs⟩ := cos_sin_tubeAngle_zero
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hd : tubeDist C D r 0 0 = 2 * √2 * r := by
    simp [tubeDist, h.fst.boundaryRadius_zero]
  constructor <;> simp [tubeCoords, tubeShare, hd, hc, hs, flatCoords] <;>
    linear_combination (-r) * h2

/-- The strip in the plane of the last two coordinates. -/
theorem tubeCoords_two_three (C D : Fin 4 → ℝ) (r s u : ℝ) :
    tubeCoords C D r s u 2 = 2 * r + tubeDist C D r s u * cos (tubeAngle s) ∧
      tubeCoords C D r s u 3 = 2 * r + tubeDist C D r s u * sin (tubeAngle s) := by
  constructor <;> simp [tubeCoords, flatCoords] <;> ring

/-- **The coordinates on the strip are unique up to the seam.** -/
theorem tubeCoords_inj (h : IsTube C D r) {s t u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 3)
    (hv : v ∈ Icc (0 : ℝ) 3) (he : tubeCoords C D r s u = tubeCoords C D r t v) :
    (∃ m : ℤ, s = t + m) ∧ u = v := by
  have hρ : 0 < tubeDist C D r s u := h.fst.radius_pos.trans_le (h.le_tubeDist s hu)
  have hσ : 0 < tubeDist C D r t v := h.fst.radius_pos.trans_le (h.le_tubeDist t hv)
  have e2 : tubeDist C D r s u * cos (tubeAngle s) = tubeDist C D r t v * cos (tubeAngle t) := by
    have := congrFun he 2
    rw [(tubeCoords_two_three C D r s u).1, (tubeCoords_two_three C D r t v).1] at this
    linarith
  have e3 : tubeDist C D r s u * sin (tubeAngle s) = tubeDist C D r t v * sin (tubeAngle t) := by
    have := congrFun he 3
    rw [(tubeCoords_two_three C D r s u).2, (tubeCoords_two_three C D r t v).2] at this
    linarith
  have ed : tubeDist C D r s u = tubeDist C D r t v := by
    rw [← sq_eq_sq₀ hρ.le hσ.le]
    have h2 := congrArg (· ^ 2) e2
    have h3 := congrArg (· ^ 2) e3
    simp only [mul_pow] at h2 h3
    nlinarith [cos_sq_add_sin_sq (tubeAngle s), cos_sq_add_sin_sq (tubeAngle t)]
  rw [ed] at e2 e3
  have hcos := mul_left_cancel₀ hσ.ne' e2
  have hsin := mul_left_cancel₀ hσ.ne' e3
  refine ⟨exists_int_of_direction_eq hcos hsin, ?_⟩
  have hper : ∀ E : Fin 4 → ℝ, boundaryRadius E r s = boundaryRadius E r t := fun E => by
    simp only [boundaryRadius, boundaryRate, flatSlope, hcos, hsin]
  set a := 2 * r + tubeDist C D r t v * cos (tubeAngle t) with ha
  set b := 2 * r + tubeDist C D r t v * sin (tubeAngle t) with hb
  -- the share of the second disc
  have hne : flatSol C a b ≠ flatSol D a b ∨ (2 ≤ u ∧ 2 ≤ v) := by
    obtain ⟨h1, h2, -⟩ := h.tubeDist_cases t hv
    obtain ⟨k1, k2, -⟩ := h.tubeDist_cases s hu
    by_cases hcase : u < 2 ∨ v < 2
    · refine Or.inl (h.apart a b ?_)
      refine (h.fst.forall_nonneg_iff hσ.le).2 ?_
      rcases hcase with hc | hc
      · rw [← ed, ← hper C]
        rcases lt_or_ge u 1 with e | e
        · exact (k1 e).2.1
        · exact (k2 e hc.le).trans_le (h.fst.lt_boundaryRadius s).le
      · rcases lt_or_ge v 1 with e | e
        · exact (h1 e).2.1
        · exact (h2 e hc.le).trans_le (h.fst.lt_boundaryRadius t).le
    · push Not at hcase
      exact Or.inr hcase
  have hw : tubeShare u = tubeShare v := by
    rcases hne with hne | ⟨hu2, hv2⟩
    · have e1 := congrFun he 1
      simp only [tubeCoords, ed, hcos, hsin, ← ha, ← hb] at e1
      simp only [flatCoords, Matrix.cons_val_one, Matrix.cons_val_zero] at e1
      exact mul_right_cancel₀ (sub_ne_zero.2 hne.symm)
        (by linear_combination e1 : tubeShare u * (flatSol D a b - flatSol C a b) =
          tubeShare v * (flatSol D a b - flatSol C a b))
    · rcases tubeShare_cases u with ⟨_, _⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;>
        rcases tubeShare_cases v with ⟨_, _⟩ | ⟨_, _, f⟩ | ⟨_, f⟩ <;> linarith
  have hd := hper C
  have hd' := hper D
  have hCp := sub_pos.2 (h.fst.lt_boundaryRadius t)
  have hDp := sub_pos.2 (h.snd.lt_boundaryRadius t)
  simp only [tubeDist, hd, hd'] at ed
  rcases tubeShare_cases u with ⟨u1, e⟩ | ⟨u1, u2, e⟩ | ⟨u2, e⟩ <;>
    rcases tubeShare_cases v with ⟨v1, f⟩ | ⟨v1, v2, f⟩ | ⟨v2, f⟩ <;>
    first
      | linarith
      | (rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 - u),
            max_eq_left (by linarith : (0 : ℝ) ≤ 1 - v),
            max_eq_right (by linarith : u - 2 ≤ 0), max_eq_right (by linarith : v - 2 ≤ 0)] at ed
         have := mul_right_cancel₀ hCp.ne'
           (by linarith : (1 - u) * (boundaryRadius C r t - r) =
             (1 - v) * (boundaryRadius C r t - r))
         linarith)
      | (rw [max_eq_right (by linarith : 1 - u ≤ 0), max_eq_right (by linarith : 1 - v ≤ 0),
            max_eq_left (by linarith : (0 : ℝ) ≤ u - 2),
            max_eq_left (by linarith : (0 : ℝ) ≤ v - 2)] at ed
         have := mul_right_cancel₀ hDp.ne'
           (by linarith : (u - 2) * (boundaryRadius D r t - r) =
             (v - 2) * (boundaryRadius D r t - r))
         linarith)

/-- A point of the first disc outside the small disc is on the first part of the strip. -/
theorem exists_param_fst (h : IsTube C D r) {x : Fin 4 → ℝ} (hx : ∀ k, 0 ≤ x k)
    (hxC : x = flatCoords C (x 2) (x 3)) (hout : r ^ 2 ≤ (x 2 - 2 * r) ^ 2 + (x 3 - 2 * r) ^ 2) :
    ∃ s ∈ Ico (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, tubeCoords C D r s u = x := by
  set ρ := √((x 2 - 2 * r) ^ 2 + (x 3 - 2 * r) ^ 2)
  have hr := h.fst.radius_pos
  have hρ2 : ρ ^ 2 = (x 2 - 2 * r) ^ 2 + (x 3 - 2 * r) ^ 2 := sq_sqrt (by positivity)
  have hrρ : r ≤ ρ := le_sqrt_of_sq_le hout
  have hρ : 0 < ρ := hr.trans_le hrρ
  obtain ⟨s, hs, e2, e3⟩ := exists_direction hρ hρ2.symm
  have hxx : flatCoords C (2 * r + ρ * cos (tubeAngle s)) (2 * r + ρ * sin (tubeAngle s)) = x := by
    rw [← e2, ← e3, hxC]
    congr 1 <;> simp [flatCoords]
  have hR : ρ ≤ boundaryRadius C r s :=
    (h.fst.forall_nonneg_iff hρ.le).1 fun k => by rw [hxx]; exact hx k
  have hgap := sub_pos.2 (h.fst.lt_boundaryRadius s)
  set u := (boundaryRadius C r s - ρ) / (boundaryRadius C r s - r)
  have hu : u ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hgap.le, (div_le_one hgap).2 (by linarith)⟩
  refine ⟨s, hs, u, hu, ?_⟩
  have hd : tubeDist C D r s u = ρ := by
    rw [tubeDist, max_eq_left (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u),
      max_eq_right (by linarith [hu.2] : u - 2 ≤ 0)]
    simp only [u]
    field_simp
    ring
  have hw : tubeShare u = 0 := by
    simp [tubeShare, max_eq_right (by linarith [hu.2] : u - 1 ≤ 0)]
  funext k
  simp only [tubeCoords, hd, hw, sub_zero, one_mul, zero_mul, add_zero]
  exact congrFun hxx k

/-- A point of the tube is on the middle part of the strip. -/
theorem exists_param_mid (h : IsTube C D r) {x : Fin 4 → ℝ} (hsum : ∑ k, x k = 1)
    (hon : (x 2 - 2 * r) ^ 2 + (x 3 - 2 * r) ^ 2 = r ^ 2)
    (hbetween : (x 1 - flatSol C (x 2) (x 3)) * (x 1 - flatSol D (x 2) (x 3)) ≤ 0) :
    ∃ s ∈ Ico (0 : ℝ) 1, ∃ u ∈ Icc (1 : ℝ) 2, tubeCoords C D r s u = x := by
  obtain ⟨s, hs, e2, e3⟩ := exists_direction h.fst.radius_pos hon
  have ea : x 2 = 2 * r + r * cos (tubeAngle s) := by linarith
  have eb : x 3 = 2 * r + r * sin (tubeAngle s) := by linarith
  set p := flatSol C (x 2) (x 3) with hp
  set q := flatSol D (x 2) (x 3) with hq
  have hne : q - p ≠ 0 :=
    sub_ne_zero.2 (h.apart _ _ fun k => (h.fst.inner _ _ hon.le k).le).symm
  set w := (x 1 - p) / (q - p) with hwdef
  have hpos : 0 < (q - p) ^ 2 := by positivity
  have hwx : w * (q - p) = x 1 - p := div_mul_cancel₀ _ hne
  have hw01 : 0 ≤ w ∧ w ≤ 1 := by
    have h1 : w * (w - 1) * (q - p) ^ 2 ≤ 0 := by
      linear_combination (w - 1) * (q - p) * hwx + (x 1 - p) * hwx + hbetween
    have h2 : w * (w - 1) ≤ 0 := nonpos_of_mul_nonpos_left h1 hpos
    constructor <;> nlinarith
  refine ⟨s, hs, w + 1, ⟨by linarith [hw01.1], by linarith [hw01.2]⟩, ?_⟩
  have hd : tubeDist C D r s (w + 1) = r := by
    rw [tubeDist, max_eq_right (by linarith [hw01.1] : 1 - (w + 1) ≤ 0),
      max_eq_right (by linarith [hw01.2] : w + 1 - 2 ≤ 0)]
    ring
  have hw : tubeShare (w + 1) = w := by
    rw [tubeShare, add_sub_cancel_right, max_eq_left hw01.1, min_eq_left hw01.2]
  rw [Fin.sum_univ_four] at hsum
  funext k
  simp only [tubeCoords, hd, hw, ← ea, ← eb]
  fin_cases k <;> simp [flatCoords, ← hp, ← hq] <;> linarith

/-- The strip depends continuously on its parameters. -/
theorem continuous_tubeCoords (h : IsTube C D r) (k : Fin 4) :
    Continuous fun p : ℝ × ℝ => tubeCoords C D r p.1 p.2 k := by
  have hC := h.fst.continuous_boundaryRadius
  have hD := h.snd.continuous_boundaryRadius
  fin_cases k <;> simp [tubeCoords, tubeDist, tubeShare, tubeAngle, flatCoords, flatSol] <;>
    fun_prop

end IsTube

end NormalSurfaces
