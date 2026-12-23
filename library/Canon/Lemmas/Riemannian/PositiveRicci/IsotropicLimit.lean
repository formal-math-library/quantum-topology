/-
The curvature of a three-dimensional metric against the isotropic one, and what pinching makes of it.
-/
import Canon.Lemmas.Riemannian.Coordinate.CompNorm
import Canon.Lemmas.Riemannian.Elliptisation.PlaneRicci
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree
import Canon.Lemmas.Riemannian.ThreeDim.Curvature
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Curvature near an isotropic one in dimension three

* `Riemannian.Coord.apply_curvature_sub_isotropic_le`: the difference of `R(u, v) w` and
  `(R/6) (g(v, w) u - g(u, w) v)` has squared length at most
  `16 |Ric - (R/3) g|² g(u, u) g(v, v) g(w, w)`.
* `Riemannian.Coord.norm_curvature_sub_isotropic_le`: with `|Ric - (R/3) g|² ≤ C R^(2-d)` and `g`
  comparable with `R⁻¹` times the Euclidean product the difference is of the order `R^(-d/2)`.
* `Riemannian.Coord.sq_pd_div_le`: with `|dR|² ≤ C R^(3-d)` the logarithmic derivative of `R` is of
  the same order.
-/

open Module
open scoped ContDiff Topology
open Finset

namespace Riemannian

namespace Coord

variable {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)} {y : Space 3}

/-- The traceless Ricci tensor on two vectors. -/
theorem sum_mul_tfRic (hg : IsMetricOn g U) (hy : y ∈ U) (a b : Space 3) :
    ∑ I : Fin 2 → Fin 3, (∏ s, ![a, b] s (I s)) * tfRic g I y =
      ricci g y a b - scal g y / 3 * g y a b := by
  have e : ∀ F : (Fin 2 → Fin 3) → ℝ, ∑ I, F I = ∑ i, ∑ j, F ![i, j] := fun F => by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin 3) _ _ fun I => by
      congr 1
      funext s
      fin_cases s <;> rfl
  have hgab : g y a b = ∑ i, ∑ j, a i * b j * gram g y i j := by
    rw [apply_eq_sum_vec g y a b]
    refine sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← sum_smul_vec b, map_sum, mul_sum]
    exact sum_congr rfl fun j _ => by simp [gram, mul_assoc]
  simp only [e, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, tfRic,
    ricci_eq_sum_ric hg hy, hgab, mul_sub, sum_sub_distrib, mul_sum, Nat.cast_ofNat]
  exact congrArg₂ (· - ·) rfl (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

/-- The traceless Ricci tensor on two vectors is bounded by its norm. -/
theorem abs_ricci_sub_le (hg : IsMetricOn g U) (hy : y ∈ U) (a b : Space 3) :
    |ricci g y a b - scal g y / 3 * g y a b| ≤
      √(tfSq g y) * (√(g y a a) * √(g y b b)) := by
  have h := sq_sum_le hg hy (tfRic g) ![a, b]
  rw [sum_mul_tfRic hg hy, Fin.prod_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have h0 : ∀ v, 0 ≤ g y v v := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hg.pos y hy v hv).le
  rw [← Real.sqrt_mul (h0 a), ← Real.sqrt_mul (show 0 ≤ tfSq g y from compSq_nonneg hg hy _)]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

/-- In dimension three the curvature differs from the isotropic one by the traceless Ricci
tensor. -/
theorem apply_curvature_sub_isotropic_le (hg : IsMetricOn g U) (hy : y ∈ U) (u v w : Space 3) :
    g y (curvature g y u v w - (scal g y / 6) • (g y v w • u - g y u w • v))
        (curvature g y u v w - (scal g y / 6) • (g y v w • u - g y u w • v)) ≤
      16 * tfSq g y * (g y u u * g y v v * g y w w) := by
  obtain ⟨b, hb⟩ := hg.exists_orthogonal_basis y
  set X := curvature g y u v w - (scal g y / 6) • (g y v w • u - g y u w • v) with hX
  have hR : scal g y = ∑ i, ricci g y (b i) (b i) / g y (b i) (b i) := hg.scal_eq_sum hy b hb
  have h0 : ∀ z, 0 ≤ g y z z := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · exact (hg.pos y hy z hz).le
  have hcs : ∀ a c, |g y a c| ≤ √(g y a a) * √(g y c c) := fun a c => by
    rw [← Real.sqrt_mul (h0 a), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (LinearMap.BilinForm.apply_sq_le_of_symm (bilinLM (g y))
      (fun z => h0 z) ⟨fun z x => hg.symm y z x⟩ a c)
  have hXX : g y X X =
      g y v w * (ricci g y u X - scal g y / 3 * g y u X)
        + g y u X * (ricci g y v w - scal g y / 3 * g y v w)
        - g y u w * (ricci g y v X - scal g y / 3 * g y v X)
        - g y v X * (ricci g y u w - scal g y / 3 * g y u w) := by
    have h1 : g y X X = g y (curvature g y u v w) X -
        scal g y / 6 * (g y v w * g y u X - g y u w * g y v X) := by
      nth_rw 1 [hX]
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [h1, ThreeDim.curvature_eq_ricci hg hy b hb, ← hR]
    ring
  set P := √(tfSq g y)
  set L := √(g y u u) * √(g y v v) * √(g y w w) with hL
  set N := √(g y X X)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hp : ∀ a c a' c', |g y a c * (ricci g y a' c' - scal g y / 3 * g y a' c')| ≤
      (√(g y a a) * √(g y c c)) * (P * (√(g y a' a') * √(g y c' c'))) := fun a c a' c' => by
    rw [abs_mul]
    exact mul_le_mul (hcs a c) (abs_ricci_sub_le hg hy a' c') (abs_nonneg _) (by positivity)
  have t1 := abs_le.1 (hp v w u X)
  have t2 := abs_le.1 (hp u X v w)
  have t3 := abs_le.1 (hp u w v X)
  have t4 := abs_le.1 (hp v X u w)
  have hNL : g y X X ≤ 4 * P * L * N := by
    rw [hXX, hL]
    nlinarith [t1.2, t2.2, t3.1, t4.1]
  have hN : N ≤ 4 * P * L := by
    have hsq : N ^ 2 = g y X X := Real.sq_sqrt (h0 X)
    rcases (Real.sqrt_nonneg (g y X X)).eq_or_lt with hz | hz
    · calc N = 0 := hz.symm
        _ ≤ _ := by positivity
    · exact le_of_mul_le_mul_right (by nlinarith [hNL, hsq]) hz
  calc g y X X = N ^ 2 := (Real.sq_sqrt (h0 X)).symm
    _ ≤ (4 * P * L) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hN 2
    _ = _ := by
      rw [hL, mul_pow, mul_pow, mul_pow, mul_pow,
        show P ^ 2 = tfSq g y from Real.sq_sqrt (compSq_nonneg hg hy _),
        Real.sq_sqrt (h0 u), Real.sq_sqrt (h0 v), Real.sq_sqrt (h0 w)]
      norm_num

/-- Under pinching, where the metric is comparable with `R⁻¹` times the Euclidean product, the
curvature differs from the isotropic one by a multiple of `R^(-d/2)`. -/
theorem norm_curvature_sub_isotropic_le (hg : IsMetricOn g U) (hy : y ∈ U) {C c d : ℝ}
    (hR : 0 < scal g y) (hc : 0 < c) (hP : tfSq g y ≤ C * scal g y ^ (2 - d))
    (hlo : ∀ v, c * ‖v‖ ^ 2 ≤ scal g y * g y v v)
    (hhi : ∀ v, scal g y * g y v v ≤ c⁻¹ * ‖v‖ ^ 2) (u v w : Space 3) :
    ‖curvature g y u v w - (scal g y / 6) • (g y v w • u - g y u w • v)‖ ^ 2 ≤
      16 * C / c ^ 4 * (‖u‖ * ‖v‖ * ‖w‖) ^ 2 * scal g y ^ (-d) := by
  set R := scal g y
  set X := curvature g y u v w - (R / 6) • (g y v w • u - g y u w • v)
  have h0 : ∀ z, 0 ≤ R * g y z z := fun z => le_trans (by positivity) (hlo z)
  have hC : 0 ≤ C * R ^ (2 - d) := le_trans (compSq_nonneg hg hy _) hP
  have hX : R * g y X X ≤ 16 * C * R ^ (-d) * ((R * g y u u) * (R * g y v v) * (R * g y w w)) := by
    have h1 := mul_le_mul_of_nonneg_left
      ((apply_curvature_sub_isotropic_le hg hy u v w).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by norm_num : (0 : ℝ) ≤ 16))
          (by have := h0 u; have := h0 v; have := h0 w
              have hh : ∀ z, 0 ≤ g y z z := fun z => nonneg_of_mul_nonneg_right (h0 z) hR
              exact mul_nonneg (mul_nonneg (hh u) (hh v)) (hh w)))) hR.le
    refine h1.trans (le_of_eq ?_)
    rw [show (2 - d : ℝ) = -d + (2 : ℕ) by norm_num; ring, Real.rpow_add_natCast hR.ne']
    ring
  have h16 : 0 ≤ 16 * C * R ^ (-d) := by
    have : 0 ≤ C := nonneg_of_mul_nonneg_left hC (Real.rpow_pos_of_pos hR _)
    positivity
  have key : c * ‖X‖ ^ 2 ≤
      16 * C * R ^ (-d) * ((c⁻¹ * ‖u‖ ^ 2) * (c⁻¹ * ‖v‖ ^ 2) * (c⁻¹ * ‖w‖ ^ 2)) :=
    (hlo X).trans <| hX.trans <| mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul (hhi u) (hhi v) (h0 v) (by positivity)) (hhi w) (h0 w)
        (by positivity)) h16
  calc ‖X‖ ^ 2 = (c * ‖X‖ ^ 2) / c := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right key hc.le
    _ = _ := by field_simp

/-- With `|dR|² ≤ C R^(3-d)` the logarithmic derivative of `R` is of the order `R^(-d/2)`. -/
theorem sq_pd_div_le (hg : IsMetricOn g U) (hy : y ∈ U) {C c d : ℝ} (hR : 0 < scal g y)
    (hdR : gradInner g (scal g) (scal g) y ≤ C * scal g y ^ (3 - d))
    (hhi : ∀ v, scal g y * g y v v ≤ c * ‖v‖ ^ 2) (i : Fin 3) :
    (pd i (scal g) y / scal g y) ^ 2 ≤ C * c * scal g y ^ (-d) := by
  set R := scal g y
  have hgi : 0 ≤ gram g y i i :=
    (hg.pos y hy (vec i) (by simp)).le
  have hC : 0 ≤ C * R ^ (3 - d) := by
    refine le_trans ?_ hdR
    rw [← compInner_pd]
    exact compSq_nonneg hg hy _
  have h2 : R * gram g y i i ≤ c := by
    have := hhi (vec i)
    simpa [gram] using this
  have h3 : pd i (scal g) y ^ 2 * R ≤ C * R ^ (3 - d) * c := by
    calc pd i (scal g) y ^ 2 * R ≤ C * R ^ (3 - d) * gram g y i i * R :=
          mul_le_mul_of_nonneg_right ((sq_pd_le hg hy _ i).trans
            (mul_le_mul_of_nonneg_right hdR hgi)) hR.le
      _ = C * R ^ (3 - d) * (R * gram g y i i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hC
  rw [show (3 - d : ℝ) = -d + (3 : ℕ) by norm_num; ring, Real.rpow_add_natCast hR.ne'] at h3
  rw [div_pow, div_le_iff₀ (pow_pos hR 2)]
  refine le_of_mul_le_mul_right (h3.trans (le_of_eq ?_)) hR
  ring

end Coord

end Riemannian
