/-
Complex coordinates of the tangent spaces near a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalDiscs
import Canon.Lemmas.SeibergWitten.VortexSurface.PlaneDerivative

/-!
# Coordinates near a holomorphic curve

Let `σ` be a section that is zero on a holomorphic curve, and consider planes that are nearly
orthogonal to the normal vectors of the curve. Near a point of the curve the tangent spaces have two
complex coordinates. The second one is the derivative of a component of `σ`. Where it is zero, the
vectors are nearly in the planes, up to a multiple of `σ`.

## Main results

* `SeibergWitten.VortexSurface.exists_coordinates`: the coordinates of one tangent space.
* `SeibergWitten.VortexSurface.norm_alphaPart_le_of_slow`: vectors along which `σ` is constant.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_norm_alphaPart_le`: such vectors near the
  curve.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_slow_coordinates`: the coordinates near a
  point.
-/

open Manifold Module MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Planes are isometric to the complex numbers. -/
theorem exists_linearIsometryEquiv_complex {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (h : finrank ℝ V = 2) : Nonempty (V ≃ₗᵢ[ℝ] ℂ) := by
  have : FiniteDimensional ℝ V := .of_finrank_pos (by omega)
  exact ⟨((stdOrthonormalBasis ℝ V).reindex (finCongr h)).equiv Complex.orthonormalBasisOneI
    (Equiv.refl _)⟩

/-- The projection to the line is symmetric. -/
theorem inner_alphaPart (v n : Fin 3 → ℝ) (p q : ℍ[ℝ]) :
    ⟪alphaPart v n p, q⟫ = ⟪p, alphaPart v n q⟫ := by
  simp [alphaPart, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The projection to the line does not increase the length. -/
private theorem norm_alphaPart_le {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (q : ℍ[ℝ]) :
    ‖alphaPart v n q‖ ≤ ‖q‖ := by
  have h1 := norm_betaPart_le (a := -v) (by simpa) hn q
  have h2 : imQ (-v) = -imQ v := map_neg imQCLM v
  rwa [betaPart, h2, neg_mul, neg_mul, ← sub_eq_add_neg] at h1

variable {v m n : Fin 3 → ℝ} {D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {N : ℍ[ℝ] → ℍ[ℝ]} {c : ℝ}

/-- Coordinates with a given derivative along the normal vectors. -/
theorem exists_coordinates (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (hN : ∀ w h, ⟪N w, h⟫ = ⟪w, D h⟫)
    (hc : 0 < c) (hNc : ∀ w ∈ lineSpace v n, c * ‖w‖ ≤ ‖N w‖) : ∃ S T : ℍ[ℝ] →L[ℝ] ℂ,
      (∀ h, ‖S h‖ ≤ ‖h‖) ∧ (∀ h, ‖T h‖ ≤ ‖h‖) ∧ (∀ h, T h = 0 → alphaPart v n h = 0) ∧
      ∀ h, ‖h‖ ≤ ‖S h‖ + c⁻¹ * ‖T (D h)‖ := by
  have hα (h : ℍ[ℝ]) : ‖alphaPart v n h‖ ≤ ‖h‖ := norm_alphaPart_le hv hn h
  obtain ⟨J₁⟩ := exists_linearIsometryEquiv_complex (finrank_lineSpace hv hn)
  set A := ((ContinuousLinearMap.adjoint D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]).domRestrict
    (lineSpace v n) with hA
  have hAN (w : lineSpace v n) : A w = N w := by
    refine ext_inner_right ℝ fun h => ?_
    rw [hN]
    exact ContinuousLinearMap.adjoint_inner_left D h w
  have hAi : Function.Injective A := (injective_iff_map_eq_zero _).2 fun w hw => by
    have h1 := hNc w w.2
    rw [← hAN, hw, norm_zero] at h1
    exact norm_le_zero_iff.1 (le_of_mul_le_mul_left (by simpa using h1) hc)
  have hM : finrank ℝ (LinearMap.range A)ᗮ = 2 := by
    have h1 := (LinearMap.range A).finrank_add_finrank_orthogonal
    rw [LinearMap.finrank_range_of_inj hAi, finrank_lineSpace hv hn,
      Quaternion.finrank_eq_four] at h1
    omega
  obtain ⟨J₂⟩ := exists_linearIsometryEquiv_complex hM
  set α := (alphaMap v n).codRestrict (lineSpace v n) (isProj_alphaMap hv hn).map_mem
  set T := (J₁.toContinuousLinearEquiv : lineSpace v n →L[ℝ] ℂ) ∘L α
  have hT (h : ℍ[ℝ]) : ‖T h‖ = ‖alphaPart v n h‖ := J₁.norm_map (α h)
  refine ⟨(J₂.toContinuousLinearEquiv : _ →L[ℝ] ℂ) ∘L (LinearMap.range A)ᗮ.orthogonalProjectionOnto,
    T, fun h => ?_, fun h => (hT h).trans_le (hα h), fun h hh => ?_, fun h => ?_⟩
  · exact (J₂.norm_map _).trans_le (Submodule.norm_orthogonalProjectionOnto_apply_le _ h)
  · rw [← norm_eq_zero, ← hT, hh, norm_zero]
  · obtain ⟨w, hw⟩ := (LinearMap.range A).starProjection_apply_mem h
    have h1 : ‖(LinearMap.range A).starProjection h‖ ≤ c⁻¹ * ‖alphaPart v n (D h)‖ := by
      have h2 := (LinearMap.range A).starProjection_inner_eq_zero h _
        ((LinearMap.range A).starProjection_apply_mem h)
      have h3 : alphaPart v n w = w := (isProj_alphaMap hv hn).map_id _ w.2
      rw [inner_sub_left, sub_eq_zero, real_inner_self_eq_norm_sq, ← hw, hAN, real_inner_comm, hN,
        ← h3, inner_alphaPart, h3] at h2
      have h4 := hNc w w.2
      have h5 := h2.ge.trans (real_inner_le_norm _ _)
      rw [← hw, hAN]
      rw [← div_eq_inv_mul, le_div_iff₀ hc]
      rcases (norm_nonneg (N w)).eq_or_lt with h6 | h6
      · rw [← h6, zero_mul]
        exact norm_nonneg _
      · refine le_of_mul_le_mul_left ?_ h6
        nlinarith [norm_nonneg (alphaPart v n (D h))]
    have h2 := norm_add_le ((LinearMap.range A).starProjection h)
      ((LinearMap.range A)ᗮ.starProjection h)
    rw [Submodule.starProjection_add_starProjection_orthogonal] at h2
    rw [hT]
    exact h2.trans ((add_comm _ _).trans_le (add_le_add (J₂.norm_map _).ge h1))

/-- The component across the planes of a vector along which the section changes slowly. -/
theorem norm_alphaPart_le_of_slow (hv : v ⬝ᵥ v = 1) (hm : m ⬝ᵥ m = 1) (hn : n ⬝ᵥ n = 1)
    (hN : ∀ w h, ⟪N w, h⟫ = ⟪w, D h⟫) (hc : 0 < c) (hNc : ∀ w ∈ lineSpace v n, c * ‖w‖ ≤ ‖N w‖)
    {a b : ℝ} (ha0 : 0 ≤ a) (hac : a ≤ c)
    (ha : ∀ w ∈ lineSpace v n, ‖N w * imQ m - imQ v * N w‖ ≤ a * ‖w‖)
    {h : ℍ[ℝ]} (hb : ‖alphaPart v n (D h)‖ ≤ b * ‖h‖) :
    ‖alphaPart v m h‖ ≤ 2 * c⁻¹ * (a + b) * ‖h‖ := by
  set A := ((ContinuousLinearMap.adjoint D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) with hA
  have hAN (w : ℍ[ℝ]) : A w = N w := by
    refine ext_inner_right ℝ fun h => ?_
    rw [hN]
    exact ContinuousLinearMap.adjoint_inner_left D h w
  have hP := isProj_alphaMap hv hm
  have h1 (w : ℍ[ℝ]) (hw : w ∈ lineSpace v n) : ‖betaPart v m (N w)‖ ≤ a / 2 * ‖w‖ := by
    have h2 : betaPart v m (N w) = (1 / 2 : ℝ) • (imQ v * (N w * imQ m - imQ v * N w)) := by
      rw [betaPart, mul_sub, ← mul_assoc, ← mul_assoc, imQ_mul_self_of_dotProduct_self hv,
        neg_one_mul, sub_neg_eq_add, add_comm]
    rw [h2, norm_smul, norm_mul, norm_imQ hv, one_mul, Real.norm_of_nonneg (by norm_num)]
    linarith [ha w hw]
  have h2 (w : ℍ[ℝ]) (hw : w ∈ lineSpace v n) : c / 2 * ‖w‖ ≤ ‖alphaPart v m (N w)‖ := by
    have h3 := norm_add_le (alphaPart v m (N w)) (betaPart v m (N w))
    rw [alphaPart_add_betaPart] at h3
    nlinarith [h1 w hw, hNc w hw, norm_nonneg w]
  let F : lineSpace v n →ₗ[ℝ] lineSpace v m :=
    (((alphaMap v m : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) ∘ₗ A).codRestrict (lineSpace v m) fun w =>
      hP.map_mem _).domRestrict (lineSpace v n)
  have hF (w : lineSpace v n) : (F w : ℍ[ℝ]) = alphaPart v m (N w) := by
    rw [← hAN]
    rfl
  have hFi : Function.Injective F := (injective_iff_map_eq_zero _).2 fun w hw => by
    have h3 := h2 w w.2
    rw [← hF, hw, ZeroMemClass.coe_zero, norm_zero] at h3
    exact norm_le_zero_iff.1 (le_of_mul_le_mul_left (by simpa using h3) (half_pos hc))
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((finrank_lineSpace hv hn).trans (finrank_lineSpace hv hm).symm)).1 hFi
      ⟨alphaPart v m h, hP.map_mem h⟩
  have h3 : alphaPart v m h = alphaPart v m (N w) := by rw [← hF, hw]
  have h4 : alphaPart v n w = w := (isProj_alphaMap hv hn).map_id _ w.2
  have h5 : alphaPart v m (alphaPart v m h) = alphaPart v m h := hP.map_id _ (hP.map_mem h)
  have h6 : ‖alphaPart v m h‖ ^ 2 =
      ⟪(w : ℍ[ℝ]), alphaPart v n (D h)⟫ - ⟪betaPart v m (N w), h⟫ := by
    rw [← inner_alphaPart, h4, ← hN, ← inner_sub_left,
      sub_eq_of_eq_add (alphaPart_add_betaPart v m (N w)).symm, ← h3, ← real_inner_self_eq_norm_sq,
      inner_alphaPart, h5, real_inner_comm]
  have h7 := (real_inner_le_norm (w : ℍ[ℝ]) (alphaPart v n (D h))).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  have h8 := (neg_le_abs _).trans ((abs_real_inner_le_norm (betaPart v m (N w)) h).trans
    (mul_le_mul_of_nonneg_right (h1 w w.2) (norm_nonneg h)))
  have h9 := h2 w w.2
  rw [← h3] at h9
  have h10 := (norm_nonneg _).trans hb
  have h11 : 0 ≤ a * ‖h‖ := by positivity
  rw [show 2 * c⁻¹ * (a + b) * ‖h‖ = 2 * ((a + b) * ‖h‖) / c by ring, le_div_iff₀ hc]
  rcases (norm_nonneg (alphaPart v m h)).eq_or_lt with h12 | h12
  · rw [← h12, zero_mul]
    linarith
  · refine le_of_mul_le_mul_left ?_ h12
    nlinarith [norm_nonneg (w : ℍ[ℝ])]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {d K : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]}

/-- Near the curve the normal vectors are not much shorter than their sections. -/
private theorem exists_le_norm_normalVector (hσ : IsNormalSection he u v Ω σ P B) :
    ∃ s > 0, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ ≤ s → ∀ w ∈ lineSpace (v t y) (direction he u y),
      1 / 2 * ‖w‖ ≤ ‖normalVector e σ t y w‖ := by
  obtain ⟨C, hC⟩ := hσ.exists_normalVector_le
  refine ⟨(2 * (|C| + 1))⁻¹, by positivity, fun t y hp hpσ w hw => ?_⟩
  have h1 := (abs_le.1 (hC t y hp w hw)).1
  have h2 : C * ‖σ t y‖ ^ 2 ≤ 3 / 4 := by
    have h3 := mul_le_mul_of_nonneg_right hpσ (show 0 ≤ 2 * (|C| + 1) by positivity)
    rw [inv_mul_cancel₀ (by positivity)] at h3
    have h4 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ‖σ t y‖)
    nlinarith [abs_nonneg C, norm_nonneg (σ t y), mul_nonneg (abs_nonneg C) (norm_nonneg (σ t y))]
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖w‖)]

/-- **Vectors along which the section is nearly constant** are nearly in the planes. -/
theorem IsNormalSection.exists_norm_alphaPart_le (hσ : IsNormalSection he u v Ω σ P B)
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hm1 : ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → m t y ⬝ᵥ m t y = 1)
    (hm2 : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → ∀ w : ℍ[ℝ],
      imQ (v t y) * w = w * imQ (direction he u y) →
        ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
          C * ‖σ t y‖ * ‖w‖) :
    ∃ M, 0 ≤ M ∧ ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → ∀ h, ‖alphaPart (v t y) (m t y) h‖ ≤
      M * (‖σ t y‖ * ‖h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖) := by
  obtain ⟨s, hs0, hs⟩ := exists_le_norm_normalVector hσ
  obtain ⟨C, hC⟩ := hm2
  obtain ⟨a, ha⟩ : ∃ a, a = min s (2 * (|C| + 1))⁻¹ := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ lt_min hs0 (by positivity)
  refine ⟨4 * (|C| + 1) + a⁻¹, by positivity, fun t y hp hpd h => ?_⟩
  have h0 := norm_nonneg (alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h))
  have h1 : 0 ≤ ‖σ t y‖ * ‖h‖ := by positivity
  rcases eq_or_ne h 0 with rfl | hh
  · rw [show alphaPart (v t y) (m t y) 0 = 0 from (alphaMap (v t y) (m t y)).map_zero, norm_zero]
    positivity
  rcases le_or_gt ‖σ t y‖ a with hpa | hpa
  · have h2 : |C| * ‖σ t y‖ ≤ 1 / 2 := by
      have h3 := mul_le_mul_of_nonneg_right (hpa.trans (ha.trans_le (min_le_right _ _)))
        (show 0 ≤ 2 * (|C| + 1) by positivity)
      rw [inv_mul_cancel₀ (by positivity)] at h3
      nlinarith [norm_nonneg (σ t y)]
    have h3 := norm_alphaPart_le_of_slow (hv1 t y) (hm1 t y hp hpd) (hn1 y)
      (inner_normalVector (t, y)) one_half_pos
      (hs t y hp (hpa.trans (ha.trans_le (min_le_left _ _)))) (a := |C| * ‖σ t y‖)
      (by positivity) h2
      (fun w hw => (hC t y hp hpd w hw).trans (by gcongr; exact le_abs_self C)) (h := h)
      (b := ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖ / ‖h‖)
      (by rw [derivMap_apply, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hh)])
    rw [one_div, inv_inv, mul_assoc, add_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hh)] at h3
    have h4 : 0 ≤ a⁻¹ * (‖σ t y‖ * ‖h‖ +
      ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖) := by positivity
    nlinarith [mul_nonneg (abs_nonneg C) h0]
  · have h2 := norm_alphaPart_le (hv1 t y) (hm1 t y hp hpd) h
    have h3 : ‖h‖ ≤ a⁻¹ * (‖σ t y‖ * ‖h‖) := by
      rw [← mul_assoc]
      refine le_mul_of_one_le_left (norm_nonneg h) ?_
      rw [← div_eq_inv_mul, one_le_div ha0]
      exact hpa.le
    have h4 : 0 ≤ 4 * (|C| + 1) * (‖σ t y‖ * ‖h‖ +
      ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖) := by positivity
    have h5 := mul_nonneg (inv_pos.2 ha0).le h0
    linarith

/-- Near a point of the curve there are two complex coordinates of the tangent space, such that the
vectors along which the second one of the section is constant are nearly in the planes. -/
theorem IsNormalSection.exists_slow_coordinates (hσ : IsNormalSection he u v Ω σ P B)
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hK : HasFieldBounds he u v σ P B K)
    (hm1 : ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → m t y ⬝ᵥ m t y = 1)
    (hm2 : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → ∀ w : ℍ[ℝ],
      imQ (v t y) * w = w * imQ (direction he u y) →
        ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
          C * ‖σ t y‖ * ‖w‖) :
    ∃ s > 0, ∃ M, 0 ≤ M ∧ ∀ t₀ y₀, (t₀, y₀) ∈ Ω → ‖σ t₀ y₀‖ ≤ s → ∃ S T : ℍ[ℝ] →L[ℝ] ℂ,
      (∀ h, ‖S h‖ ≤ ‖h‖) ∧ (∀ h, ‖T h‖ ≤ ‖h‖) ∧
      (∀ h, ‖h‖ ≤ ‖S h‖ + 2 * ‖T (pathDeriv e σ t₀ y₀ h)‖) ∧
      ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d →
        (∀ q, ‖alphaPart (v t y) (direction he u y) q - alphaPart (v t₀ y₀) (direction he u y₀) q‖ ≤
          1 / 2 * ‖q‖) → ∀ h, T (pathDeriv e σ t y h) = 0 →
            ‖alphaPart (v t y) (m t y) h‖ ≤ M * ‖σ t y‖ * ‖h‖ := by
  obtain ⟨s, hs0, hN⟩ := exists_le_norm_normalVector hσ
  obtain ⟨M, hM0, hM⟩ := hσ.exists_norm_alphaPart_le hn1 hv1 hm1 hm2
  refine ⟨s, hs0, M * (1 + K), by have := hK.one_le; positivity, fun t₀ y₀ hp₀ hσ₀ => ?_⟩
  obtain ⟨S, T, hS, hT, hTα, hST⟩ := exists_coordinates (hv1 t₀ y₀) (hn1 y₀)
    (D := derivMap e σ (t₀, y₀)) (N := normalVector e σ t₀ y₀)
    (inner_normalVector (t₀, y₀)) one_half_pos (hN t₀ y₀ hp₀ hσ₀)
  simp only [derivMap_apply, one_div, inv_inv] at hST
  refine ⟨S, T, hS, hT, hST, fun t y hp hpd hα h hh => (hM t y hp hpd h).trans ?_⟩
  have h1 := hTα _ hh
  have h2 := hα (pathDeriv e σ t y h)
  rw [h1, sub_zero] at h2
  have h3 := norm_add_le (alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h))
    (betaPart (v t y) (direction he u y) (pathDeriv e σ t y h))
  rw [alphaPart_add_betaPart] at h3
  have h4 := hK.norm_betaPart_le t y h
  rw [mul_assoc M, mul_assoc M]
  refine mul_le_mul_of_nonneg_left ?_ hM0
  linarith

end SeibergWitten.VortexSurface
