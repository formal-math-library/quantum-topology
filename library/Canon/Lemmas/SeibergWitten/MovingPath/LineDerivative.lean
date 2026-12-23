/-
The covariant derivative of the part of a solution along the vacuum.
-/
import Canon.Lemmas.SeibergWitten.LargeField.VortexChart
import Canon.Lemmas.SeibergWitten.MovingPath.FieldCoordinate
import Canon.Lemmas.SeibergWitten.MovingPath.Holomorphic
import Canon.Lemmas.SeibergWitten.MovingPath.PointBounds

/-!
# The derivative of the part along the vacuum

The part of a solution along the vacuum is a multiple of the vacuum. For a solution of the expected
size its covariant derivative is nearly complex linear for the complex structure given by the field.

## Main definition

* `SeibergWitten.MovingPath.vacuumDeriv`: the derivative, as a complex number.

## Main result

* `SeibergWitten.MovingPath.exists_norm_sum_smul_vacuumDeriv_le`
-/

open Complex Filter Manifold FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y)

/-- The covariant derivative of the part of a path of spinors along the vacuum in the direction `i`
of the time or of the frame, in terms of the length `l` of the vacuum and its unit element `q`. -/
def vacuumDeriv (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y) (q : ℍ[ℝ])
    (i : Option (Fin 3)) (t : ℝ) (y : Y) : ℂ :=
  spinorInner (direction he u y)
      (covariantPath he u (fun t => (z t).1) i (alphaField he u v z) t y) q / √(l t y) -
    (pathDeriv e i l t y / (2 * l t y) : ℝ) *
      (spinorInner (direction he u y) ((z t).2 y) q / √(l t y))

variable {he u}

/-- The covariant derivative in other directions. -/
theorem sum_smul_vacuumDeriv {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ}
    {z : ℝ → MonopoleFloer.Field Y} {q : ℍ[ℝ]} {t : ℝ} {y : Y} (c : Option (Fin 3) → ℝ) :
    ∑ i, c i • vacuumDeriv he u l v z q i t y = spinorInner (direction he u y)
        (∑ i, c i • covariantPath he u (fun t => (z t).1) i (alphaField he u v z) t y) q /
          √(l t y) - ((∑ i, c i * pathDeriv e i l t y) / (2 * l t y) : ℝ) *
      (spinorInner (direction he u y) ((z t).2 y) q / √(l t y)) := by
  have h1 (f : Option (Fin 3) → ℍ[ℝ]) : spinorInner (direction he u y) (∑ i, c i • f i) q =
      ∑ i, c i • spinorInner (direction he u y) (f i) q := by
    simp only [spinorInner_eq, Finset.sum_mul, sum_inner, smul_mul_assoc, real_inner_smul_left]
    apply Complex.ext <;> simp
  simp only [vacuumDeriv, smul_sub, Finset.sum_sub_distrib, h1, Finset.sum_div, ofReal_sum,
    Finset.sum_mul, mul_div_assoc, ofReal_mul, real_smul, mul_assoc]

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- **The covariant derivative** of a solution: it is nearly complex linear. -/
theorem exists_norm_sum_smul_vacuumDeriv_le [CompactSpace Y] (D κ : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ l v r z t y q, 1 ≤ r → IsFieldAt e D l v t y → IsBoundedAt he u l v κ r z t y →
    ‖alphaField he u v z t y‖ ^ 2 ≤ 2 * l t y → ‖q‖ = 1 →
    imQ (v t y) * q = q * imQ (direction he u y) → ∀ ξ : ℍ[ℝ],
      ‖∑ i, ⟪ξ, pathUnit i⟫ • vacuumDeriv he u l v z q i t y‖ ≤ C * √r * ‖ξ‖ ∧
        ‖∑ i, ⟪imQ (v t y) * ξ, pathUnit i⟫ • vacuumDeriv he u l v z q i t y -
          I * ∑ i, ⟪ξ, pathUnit i⟫ • vacuumDeriv he u l v z q i t y‖ ≤ C * ‖ξ‖ := by
  by_cases hc : 1 ≤ D ∧ 0 ≤ κ
  swap
  · exact ⟨0, le_rfl, fun l v r z t y q _ hv hz => absurd ⟨hv.length_bounds.1, hz.nonneg⟩ hc⟩
  obtain ⟨hD, hκ⟩ := hc
  obtain ⟨Q, hQ0, hQ⟩ := exists_norm_sum_inner_smul_covariantPath_le (he := he) hdir hn D
  refine ⟨8 * D * (D + 2 * κ + 1) + 2 * D * Q * (κ + 1 + 2 * D) + 3 * D ^ 2, by positivity, ?_⟩
  intro l v r z t y q hr hv hz hα hq1 hq ξ
  obtain ⟨-, hl, hlD⟩ := hv.length_bounds
  have hv1 := hv.eventually_dotProduct_self.self_of_nhds
  have hsL : 0 < √(l t y) := Real.sqrt_pos.2 hl
  have hr0 : 0 ≤ r := by linarith
  set w : ℂ := spinorInner (direction he u y) ((z t).2 y) q / √(l t y) with hwdef
  have hw : ‖w‖ ≤ 2 := by
    have h1 := norm_fieldCoordinate (l := l) (v := v) (z := z) (Φ := fun _ => (t, y))
      (q := fun _ => q) (p := 0) hn hv1 hq1 hq
    rw [fieldCoordinate] at h1
    rw [hwdef, h1, div_le_iff₀ hsL]
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, Real.sq_sqrt hl.le]
    linarith
  have hβ : gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y ≤ κ + 1 := by
    have h1 := hz.gradientNorm_sq_betaField_le
    have h2 := sq_nonneg (gradientNorm he u (fun t => (z t).1) (betaField he u v z) t y - 1)
    linarith
  have hφ : gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ≤ (D + κ) * √r := by
    refine (abs_le_of_sq_le_sq' (hz.gradientNorm_sq_le.trans ?_) (by positivity)).2
    have h1 : κ / r ≤ κ := div_le_self hκ hr
    have h2 : defect l z t y ≤ l t y := sub_le_self _ (sq_nonneg _)
    rw [mul_pow, Real.sq_sqrt hr0]
    calc _ ≤ κ * r * (D + κ) := by gcongr; linarith
      _ ≤ (D + κ) * r * (D + κ) := by gcongr; linarith
      _ = _ := by ring
  have hα' : gradientNorm he u (fun t => (z t).1) (alphaField he u v z) t y ≤
      (D + 2 * κ + 1) * √r := by
    have h1 : alphaField he u v z = fun t y => (z t).2 y - betaField he u v z t y :=
      funext fun t => funext fun y => eq_sub_of_add_eq (alphaField_add_betaField t y)
    have h2 := gradientNorm_sub_le (he := he) (u := u) (a := fun t => (z t).1)
      (f := fun t => (z t).2) hz.smooth.2
      (isSmoothFunctionFamily_betaField (he := he) (u := u) hdir hv.smooth_direction hz.smooth) t y
    rw [← h1] at h2
    have h3 : (κ + 1) * 1 ≤ (κ + 1) * √r := by
      gcongr
      exact Real.one_le_sqrt.2 hr
    linarith
  have hL : (√(l t y))⁻¹ ≤ D := by
    rw [inv_le_iff_one_le_mul₀ hsL, ← one_le_sq_iff₀ (by positivity), mul_pow, Real.sq_sqrt hl.le]
    have := mul_le_mul hD hv.one_le zero_le_one (by linarith)
    linarith
  have hx (i : Option (Fin 3)) (ξ : ℍ[ℝ]) : |⟪ξ, pathUnit i⟫| ≤ ‖ξ‖ := by
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    rw [norm_pathUnit, mul_one]
  have hd (ξ : ℍ[ℝ]) : |(∑ i, ⟪ξ, pathUnit i⟫ * pathDeriv e i l t y) / (2 * l t y)| ≤
      D ^ 2 * ‖ξ‖ / 2 := by
    have h1 : |∑ i, ⟪ξ, pathUnit i⟫ * pathDeriv e i l t y| ≤ ‖ξ‖ * D := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h2 := (sum_derivSize_pathDeriv_le (e := e) 0 l t y).trans
        ((derivSize_mono (by simp) l _ _).trans hv.derivSize_length_le)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (norm_nonneg ξ))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hx i ξ) (abs_nonneg _)
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * l t y), div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left hv.one_le (by positivity : 0 ≤ ‖ξ‖ * D)
    linarith
  have hdw (ξ : ℍ[ℝ]) : ‖(((∑ i, ⟪ξ, pathUnit i⟫ * pathDeriv e i l t y) / (2 * l t y) : ℝ) : ℂ) *
      w‖ ≤ D ^ 2 * ‖ξ‖ := by
    rw [norm_mul, norm_real]
    calc _ ≤ D ^ 2 * ‖ξ‖ / 2 * 2 := by gcongr; exact hd ξ
      _ = _ := by ring
  have hs (ψ : ℍ[ℝ]) : ‖spinorInner (direction he u y) ψ q / √(l t y)‖ ≤ 2 * ‖ψ‖ * D := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hsL.le, div_eq_mul_inv]
    gcongr
    exact norm_spinorInner_le (hn _) ψ hq1
  simp only [sum_smul_vacuumDeriv, ← hwdef]
  constructor
  · refine (norm_sub_le _ _).trans ((add_le_add (hs _) (hdw ξ)).trans ?_)
    have h1 (i : Option (Fin 3)) : ‖⟪ξ, pathUnit i⟫ •
        covariantPath he u (fun t => (z t).1) i (alphaField he u v z) t y‖ ≤
          ‖ξ‖ * ((D + 2 * κ + 1) * √r) := by
      rw [norm_smul]
      exact mul_le_mul (hx i ξ) ((norm_covariantPath_le i _ _).trans hα') (norm_nonneg _)
        (norm_nonneg _)
    have h2 := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => h1 i)
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at h2
    push_cast at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2 * D)
    have h4 : D ^ 2 * ‖ξ‖ * 1 ≤ D ^ 2 * ‖ξ‖ * √r := by
      gcongr
      exact Real.one_le_sqrt.2 hr
    have h5 : 0 ≤ (2 * D * Q * (κ + 1 + 2 * D) + 2 * D ^ 2) * √r * ‖ξ‖ := by positivity
    linarith
  · have h1 := hQ l v r z t y hv hz.toIsPathAt ξ
    have h2 : ‖alphaField he u v z t y‖ ≤ 2 * D := by
      refine (abs_le_of_sq_le_sq' (hα.trans ?_) (by positivity)).2
      have := mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ D)
      linarith
    have h3 := h1.trans (mul_le_mul_of_nonneg_left (add_le_add hβ h2)
      (mul_nonneg hQ0 (norm_nonneg ξ)))
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2 * D)
    have h5 : ‖imQ (v t y) * ξ‖ = ‖ξ‖ := by rw [norm_mul, norm_imQ hv1, one_mul]
    have h7 : 0 ≤ (8 * D * (D + 2 * κ + 1) + D ^ 2) * ‖ξ‖ := by positivity
    have h8 := hdw (imQ (v t y) * ξ)
    rw [h5] at h8
    rw [mul_sub, sub_sub_sub_comm, ← mul_div_assoc, ← sub_div,
      spinorInner_sub_I_mul (hn _)]
    refine (norm_sub_le _ _).trans ((add_le_add (hs _) ((norm_sub_le _ _).trans
      (add_le_add h8 (d := D ^ 2 * ‖ξ‖) ?_))).trans ?_)
    · rw [norm_mul, norm_I, one_mul]
      exact hdw ξ
    · linarith

end SeibergWitten.MovingPath
