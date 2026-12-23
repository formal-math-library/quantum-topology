/-
The sizes of a solution and of its curvature at a point.
-/
import Canon.Lemmas.SeibergWitten.LargeField.LineCurvatureBounds
import Canon.Lemmas.SeibergWitten.MovingPath.Parts

/-!
# Sizes at a point

For a solution of the expected size the part of the spinor along the vacuum determines the
self-dual part of the curvature, up to terms of the size of the root of the strength `r`.

## Main result

* `SeibergWitten.MovingPath.exists_point_bounds`
-/

open Filter Manifold FurtherProofs.MonopoleKnot Set Topology SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {t : ℝ}
  {y : Y} {D : ℝ}

/-- The length of a field and the bound of its derivatives. -/
theorem IsFieldAt.length_bounds (h : IsFieldAt e D l v t y) :
    1 ≤ D ∧ 0 < l t y ∧ l t y ≤ D := by
  have h1 := h.one_le
  have h2 := (norm_le_derivSize (e := e) 3 l t y).trans h.derivSize_length_le
  have h3 := (le_abs_self _).trans h2
  have h4 : 0 ≤ D := (norm_nonneg _).trans h2
  have h5 : 0 < l t y := pos_of_mul_pos_right (one_pos.trans_le h1) h4
  exact ⟨by nlinarith, h5, h3⟩

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {κ r : ℝ} {z : ℝ → MonopoleFloer.Field Y}

theorem IsBoundedAt.nonneg (h : IsBoundedAt he u l v κ r z t y) : 0 ≤ κ :=
  (sq_nonneg _).trans h.gradientNorm_sq_betaField_le

/-- The self-dual part of the curvature of a solution. -/
theorem IsPathAt.selfDual_eq (h : IsPathAt he u l v r z t y) :
    (imQ fun k => deriv (fun s => (z s).1 y k) t + MonopoleFloer.starCurvature he u (z t).1 y k) =
      r • (imQ (spinorVector (direction he u y) ((z t).2 y)) - l t y • imQ (v t y)) := by
  simp only [← imQCLM_apply]
  rw [← map_smul, ← map_sub, ← map_smul]
  congr 1
  funext k
  rw [h.deriv_form.self_of_nhds k]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The sizes of the spinor and of the curvature** at a point. The number `s` is the difference of
the squares of the lengths of the vacuum and `α`, in terms of the vacuum. -/
theorem exists_point_bounds (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (D κ : ℝ) :
    ∃ S, 1 ≤ S ∧ ∀ r, S ≤ r → ∀ l v z t y, IsFieldAt e D l v t y → IsBoundedAt he u l v κ r z t y →
      ∀ P s, (P = imQ fun k => deriv (fun s => (z s).1 y k) t +
        MonopoleFloer.starCurvature he u (z t).1 y k) →
      s = 1 - ‖alphaField he u v z t y‖ ^ 2 / l t y →
        ‖alphaField he u v z t y‖ ^ 2 ≤ 2 * l t y ∧ 1 ≤ r * s + S ∧ ‖P‖ ≤ S * (r * s + S) ∧
        ‖P * imQ (v t y) - imQ (v t y) * P‖ ≤ S * √r ∧ ⟪P, imQ (v t y)⟫ ≤ -(r * (l t y * s)) ∧
        -(r * (l t y * s)) - S ≤ ⟪P, imQ (v t y)⟫ ∧
        ‖imQ (antiSelfDual he u (fun t => (z t).1) t y)‖ ≤
          r * (l t y * s) + excess he u l r z t y ∧ excess he u l r z t y ≤ S * √r := by
  by_cases hDκ : 1 ≤ D ∧ 0 ≤ κ
  swap
  · exact ⟨1, le_rfl, fun r _ l v z t y hv hz => absurd ⟨hv.length_bounds.1, hz.nonneg⟩ hDκ⟩
  obtain ⟨hD, hκ⟩ := hDκ
  have hDκ : κ ≤ D * κ := le_mul_of_one_le_left hκ hD
  set S := 9 * (D * κ) + 9 * D with hSdef
  refine ⟨S, by linarith, fun r hr l v z t y hv hz P s hP hs => ?_⟩
  obtain ⟨-, hl, hlD⟩ := hv.length_bounds
  have hDl := hv.one_le
  have hv1 := hv.eventually_dotProduct_self.self_of_nhds
  have hr0 : 0 < r := by linarith
  have h1 : ‖(z t).2 y‖ ^ 2 = ‖alphaField he u v z t y‖ ^ 2 + ‖betaField he u v z t y‖ ^ 2 :=
    norm_sq_eq hv1 (hn y)
  have h2 := hz.defect_nonneg
  have h3 := hz.norm_sq_betaField_le
  have h4 : defect l z t y = l t y - ‖(z t).2 y‖ ^ 2 := rfl
  have h5 : ‖imQ (antiSelfDual he u (fun t => (z t).1) t y)‖ ≤
      excess he u l r z t y + r * defect l z t y := by
    rw [excess, sub_add_cancel]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have h6 := hz.excess_le
  rw [hz.selfDual_eq] at hP
  have h7 := norm_commutator_spinorVector_le hv1 (hn y) ((z t).2 y)
  have h8 : ⟪imQ (spinorVector (direction he u y) ((z t).2 y)), imQ (v t y)⟫ =
      ‖alphaField he u v z t y‖ ^ 2 - ‖betaField he u v z t y‖ ^ 2 := by
    rw [inner_imQ, sum_spinorVector_mul]
    rfl
  change _ ≤ 4 * (‖alphaField he u v z t y‖ * ‖betaField he u v z t y‖) at h7
  set A := ‖alphaField he u v z t y‖
  set B := ‖betaField he u v z t y‖
  set L := l t y
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hLs : L * s = L - A ^ 2 := by
    rw [hs]
    field_simp
  -- the defect, in terms of `1 / r`
  obtain ⟨X, hX⟩ : ∃ X, X = r * (L - A ^ 2 - B ^ 2) + κ := ⟨_, rfl⟩
  have hXr : defect l z t y + κ / r = X / r := by
    rw [h4, h1, hX]
    field_simp
    ring
  rw [hXr] at h2 h3
  have hX0 : 0 ≤ X := by
    have := mul_nonneg h2 hr0.le
    rwa [div_mul_cancel₀ _ hr0.ne'] at this
  have hXD : X / r ≤ D + 1 := by
    rw [div_le_iff₀ hr0, hX]
    have e1 : r * (L - A ^ 2 - B ^ 2) ≤ r * D := by
      gcongr
      linarith [sq_nonneg A, sq_nonneg B]
    linarith
  have hB2 : r * B ^ 2 ≤ 2 * (D * κ) := by
    have e1 : κ * (X / r) ≤ κ * (D + 1) := by gcongr
    linarith
  have hrB : 0 ≤ r * B ^ 2 := by positivity
  have e1 : r * (L * s) = X - κ + r * B ^ 2 := by
    rw [hLs, hX]
    ring
  have hrs : 0 ≤ r * s + D * κ := by
    have e2 : 0 ≤ L * (r * s + D * κ) := by
      have e3 : κ * 1 ≤ κ * (D * L) := by gcongr
      linarith
    exact nonneg_of_mul_nonneg_right e2 hl
  have hrLs : r * (L * s) ≤ D * (r * s + D * κ) := by
    have e2 := mul_le_mul_of_nonneg_right hlD hrs
    have e3 : 0 ≤ L * (D * κ) := by positivity
    linarith
  have hA2 : A ^ 2 ≤ 2 * L := by
    have e2 : S * L ≤ r * L := by gcongr
    have e3 : κ * 1 ≤ κ * (D * L) := by gcongr
    have e4 : r * (A ^ 2 - L) ≤ r * L := by
      have e5 : 0 ≤ D * L := by positivity
      linarith
    linarith [le_of_mul_le_mul_left e4 hr0]
  -- the products of the two parts
  have hAB : (r * (A * B)) ^ 2 ≤ 2 * L * κ * X ∧ 16 * (r * (A * B)) ^ 2 ≤ (S * √r) ^ 2 := by
    have e2 : (r * A ^ 2) * (r * B ^ 2) ≤ (r * (2 * L)) * (κ * (X / r)) := by gcongr
    have e3 : (r * (2 * L)) * (κ * (X / r)) = 2 * L * κ * X := by field_simp
    have e4 : (r * A ^ 2) * (r * B ^ 2) ≤ (r * (2 * D)) * (2 * (D * κ)) := by
      gcongr
      linarith
    have e5 : 64 * D ^ 2 * κ ≤ S ^ 2 := by
      rw [hSdef]
      have e6 : 0 ≤ 81 * D ^ 2 * κ ^ 2 + 98 * D ^ 2 * κ + 81 * D ^ 2 := by positivity
      linarith
    have e6 := mul_le_mul_of_nonneg_right e5 hr0.le
    rw [mul_pow S, Real.sq_sqrt hr0.le]
    constructor <;> linarith
  have hin : ⟪P, imQ (v t y)⟫ = -(r * (L * s)) - r * B ^ 2 := by
    rw [hP, real_inner_smul_left, inner_sub_left, real_inner_smul_left, h8,
      real_inner_self_eq_norm_sq, norm_imQ hv1, hLs]
    ring
  have hcom : ‖P * imQ (v t y) - imQ (v t y) * P‖ ≤ 4 * (r * (A * B)) := by
    have e2 : P * imQ (v t y) - imQ (v t y) * P =
        r • (imQ (spinorVector (direction he u y) ((z t).2 y)) * imQ (v t y) -
          imQ (v t y) * imQ (spinorVector (direction he u y) ((z t).2 y))) := by
      rw [hP]
      simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, smul_sub]
      abel
    rw [e2, norm_smul, Real.norm_of_nonneg hr0.le]
    calc _ ≤ r * (4 * (A * B)) := by gcongr
      _ = _ := by ring
  refine ⟨hA2, by linarith, ?_, ?_, by linarith, by linarith, ?_, ?_⟩
  · have e2 := (norm_sq_eq_add_commutator hv1 P).2
    have e3 : P.re = 0 := by
      rw [hP]
      simp [imQ_re]
    have e4 := pow_le_pow_left₀ (norm_nonneg _) hcom 2
    have e5 : L * (κ * X) ≤ D * (κ * X) := by gcongr
    rw [norm_sub_rev, e3, hin, e1] at e2
    have e6 : ‖P‖ ≤ X + κ + 8 * (D * κ) := by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      have e7 : (X - κ + 2 * (r * B ^ 2)) ^ 2 ≤ (X + κ + 4 * (D * κ)) ^ 2 :=
        sq_le_sq' (by linarith) (by linarith)
      have e8 : 0 ≤ D * κ * (8 * κ + 48 * (D * κ)) := by positivity
      linarith [hAB.1]
    have e7 : 0 ≤ (S - D) * (r * s + D * κ) := mul_nonneg (by linarith) hrs
    have e8 : S * (9 * D) ≤ S * (S - D * κ) := by gcongr; linarith
    have e9 : S * 1 ≤ S * D := by gcongr
    linarith
  · refine hcom.trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    linarith
  · rw [e1]
    rw [h4, h1] at h5
    linarith
  · refine h6.trans ?_
    gcongr
    linarith

end SeibergWitten.MovingPath
