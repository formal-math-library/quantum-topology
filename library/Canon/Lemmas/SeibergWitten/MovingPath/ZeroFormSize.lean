/-
The size of the closed two-form of the zeros of a path of spinors.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.SeibergWitten.LargeField.FrameEstimates
import Canon.Lemmas.SeibergWitten.LargeField.VortexChart
import Canon.Lemmas.SeibergWitten.MovingPath.FieldCoordinate
import Canon.Lemmas.SeibergWitten.MovingPath.FieldLength
import Canon.Lemmas.SeibergWitten.MovingPath.PartGradient
import Canon.Lemmas.SeibergWitten.MovingPath.PathCurrent
import Canon.Lemmas.SeibergWitten.MovingPath.StaticField
import Canon.Lemmas.SeibergWitten.MovingPath.UnitSection
import Canon.Lemmas.SeibergWitten.MovingPath.VacuumCurvature

/-!
# The size of the two-form of the zeros

The closed two-form of the zeros of a path of spinors is a quadratic function of the covariant
derivatives of the spinors, up to the curvature. So its length is bounded by the density of the
energy, with a constant that does not depend on the field: where the field `w` is small the energy
is divided by the length of `w`.

## Main result

* `SeibergWitten.MovingPath.exists_norm_ofForm_le`: the size of the two-form of the zeros.
-/

open EmbeddedContact Filter Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField Topology
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivatives of the length and the direction of a field, at a point. -/
theorem derivSize_le_of_smul_eq {w v : ℝ → Y → Fin 3 → ℝ} {l : ℝ → Y → ℝ}
    (hl : IsSmoothFunctionFamily l) (hv : IsSmoothFunctionFamily v)
    (hw : ∀ t y, l t y • v t y = w t y) {t : ℝ} {y : Y}
    (hv1 : ∀ᶠ p in 𝓝 (t, y), v p.1 p.2 ⬝ᵥ v p.1 p.2 = 1) (h0 : 0 < l t y) :
    derivSize e 1 l t y ≤ 3 * derivSize e 1 w t y ∧
      l t y * derivSize e 1 v t y ≤ 4 * derivSize e 1 w t y := by
  have h1 := hv1.self_of_nhds
  have h2 (k : Fin 3) : |v t y k| ≤ 1 := abs_le_one_iff_mul_self_le_one.2
    ((Finset.single_le_sum (f := fun k => v t y k * v t y k) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ k)).trans_eq h1)
  have h3 : ‖v t y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 h2
  have h4 (x : Fin 3 → ℝ) : |v t y ⬝ᵥ x| ≤ 3 * ‖x‖ :=
    (norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (h2 k) (norm_le_pi_norm x k)).trans_eq
      (by simp)
  have h5 (i : Option (Fin 3)) : pathDeriv e i w t y =
      pathDeriv e i l t y • v t y + l t y • pathDeriv e i v t y := by
    rw [← funext fun t => funext (hw t), pathDeriv_smul hl hv]
    exact add_comm _ _
  have h6 (i : Option (Fin 3)) : v t y ⬝ᵥ pathDeriv e i v t y = 0 := by
    have h7 := congrFun (congrFun (pathDeriv_bilin (e := e)
      (dotProductBilin ℝ ℝ).toContinuousBilinearMap hv hv i) t) y
    rw [pathDeriv_congr (g := fun _ _ => 1) hv1, pathDeriv_const] at h7
    change 0 = pathDeriv e i v t y ⬝ᵥ v t y + v t y ⬝ᵥ pathDeriv e i v t y at h7
    rw [dotProduct_comm] at h7
    linarith
  have h7 (i : Option (Fin 3)) : |pathDeriv e i l t y| ≤ 3 * ‖pathDeriv e i w t y‖ := by
    refine le_of_eq_of_le ?_ (h4 _)
    rw [h5, dotProduct_add, dotProduct_smul, dotProduct_smul, h1, h6]
    simp
  have h8 (i : Option (Fin 3)) : l t y * ‖pathDeriv e i v t y‖ ≤ 4 * ‖pathDeriv e i w t y‖ := by
    rw [← Real.norm_of_nonneg h0.le, ← norm_smul, ← sub_eq_of_eq_add' (h5 i)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    have := mul_le_mul (h7 i) h3 (norm_nonneg _) (by positivity)
    rw [Real.norm_eq_abs]
    linarith
  have h9 : l t y ≤ 3 * ‖w t y‖ := by
    refine (le_abs_self _).trans (le_of_eq_of_le ?_ (h4 _))
    rw [← hw, dotProduct_smul, h1, smul_eq_mul, mul_one]
  have h10 : l t y * ‖v t y‖ = ‖w t y‖ := by
    rw [← hw, norm_smul, Real.norm_of_nonneg h0.le]
  simp only [derivSize, mul_add, Finset.mul_sum]
  refine ⟨add_le_add ((Real.norm_of_nonneg h0.le).trans_le h9) (Finset.sum_le_sum fun i _ => h7 i),
    add_le_add (by linarith [norm_nonneg (w t y)]) (Finset.sum_le_sum fun i _ => h8 i)⟩

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn

/-- The derivatives of the part along the vacuum. -/
theorem exists_norm_covariantPath_alphaField_le [CompactSpace Y] : ∃ C, 0 ≤ C ∧ ∀ v z t y i,
    IsSmoothFunctionFamily v → MonopoleFloer.IsSmoothFamily z → v t y ⬝ᵥ v t y = 1 →
      ‖covariantPath he u (fun t => (z t).1) i (alphaField he u v z) t y‖ ≤
        gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y +
          C * derivSize e 1 v t y * ‖(z t).2 y‖ := by
  obtain ⟨C, hC, h⟩ := exists_derivSize_unitPath_le he 0
  refine ⟨C * ‖imQCLM‖, by positivity, fun v z t y i hv hz hv1 => ?_⟩
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  have hq := isSmoothFunctionFamily_imQ hv
  have h1 : alphaField he u v z = fun t y => (1 / 2 : ℝ) • (z t).2 y +
      (-(1 / 2) : ℝ) • (imQ (v t y) * (z t).2 y * imQ (direction he u y)) := by
    funext t y
    rw [alphaField, alphaPart]
    module
  have h2 := norm_covariantPath_mul_mul_le (a := fun t => (z t).1) hdir hn hq hφ
    ((h _ hq i t y).trans (mul_le_mul_of_nonneg_left (derivSize_clm_le he imQCLM 1 hv t y) hC))
    (norm_imQ hv1).le
  have h3 := norm_covariantPath_le (he := he) (u := u) (a := fun t => (z t).1)
    (f := fun t => (z t).2) i t y
  have h4 := mul_nonneg (mul_nonneg hC (mul_nonneg (norm_nonneg imQCLM)
    (derivSize_nonneg (e := e) 1 v t y))) (norm_nonneg ((z t).2 y))
  rw [h1, covariantPath_add i (hφ.const_smul _) ((isSmoothFunctionFamily_mul_mul hdir hq
    hφ).const_smul _), covariantPath_const_smul _ i hφ, covariantPath_const_smul _ i
      (isSmoothFunctionFamily_mul_mul hdir hq hφ)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  norm_num
  linarith

/-- The covariant derivative of the coordinate of any path. -/
theorem exists_norm_covariantDeriv_fieldCoordinate_le [CompactSpace Y] : ∃ C, 0 ≤ C ∧
    ∀ l v z V Φ q, IsSmoothFunctionFamily l → IsSmoothFunctionFamily v →
    MonopoleFloer.IsSmoothFamily z → IsOpen V →
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V → ContDiffOn ℝ ∞ q V →
    (∀ p ∈ V, 0 < l (Φ p).1 (Φ p).2) → (∀ p ∈ V, ‖q p‖ = 1 ∧
      v (Φ p).1 (Φ p).2 ⬝ᵥ v (Φ p).1 (Φ p).2 = 1 ∧
        imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) →
    ∀ p ∈ V, ∀ x : ℂ × ℂ, ‖boxQuaternion he Φ p x‖ ≤ 1 →
      ‖covariantDeriv (lineConnection he u (fun t => (z t).1) Φ q)
          (fieldCoordinate he u l z Φ q) p x‖ ≤
        C * (gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) (Φ p).1 (Φ p).2 +
          (derivSize e 1 v (Φ p).1 (Φ p).2 + derivSize e 1 l (Φ p).1 (Φ p).2 / l (Φ p).1 (Φ p).2) *
            ‖(z (Φ p).1).2 (Φ p).2‖) / √(l (Φ p).1 (Φ p).2) := by
  obtain ⟨C, hC, h⟩ := exists_norm_covariantPath_alphaField_le (he := he) hdir hn
  refine ⟨8 + 8 * C, by positivity, fun l v z V Φ q hl hv hz hV hΦ hq hl0 hq1 p hp x hx => ?_⟩
  obtain ⟨hqp, hv1, hvq⟩ := hq1 p hp
  have hlp := hl0 p hp
  have hsl := Real.sqrt_pos.2 hlp
  have hx (i : Option (Fin 3)) : |boxComponent he Φ p i x| ≤ 1 := by
    rw [← inner_boxQuaternion]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rwa [norm_pathUnit, mul_one]
  set φ := (z (Φ p).1).2 (Φ p).2
  set G := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) (Φ p).1 (Φ p).2
  set d := derivSize e 1 v (Φ p).1 (Φ p).2
  set d' := derivSize e 1 l (Φ p).1 (Φ p).2
  have hG : 0 ≤ G := gradientNorm_nonneg _ _
  have hd : 0 ≤ d := derivSize_nonneg _ _ _ _
  have hd' : 0 ≤ d' := derivSize_nonneg _ _ _ _
  have h1 : ‖∑ i, boxComponent he Φ p i x • covariantPath he u (fun t => (z t).1) i
      (alphaField he u v z) (Φ p).1 (Φ p).2‖ ≤ 4 * (G + C * d * ‖φ‖) := by
    refine (norm_sum_le_of_le _ fun i _ => (norm_smul_le _ _).trans (mul_le_mul (hx i)
      (h v z _ _ i hv hz hv1) (norm_nonneg _) zero_le_one)).trans_eq ?_
    simp
    ring
  have h2 (ψ : ℍ[ℝ]) : ‖spinorInner (direction he u (Φ p).2) ψ (q p) / √(l (Φ p).1 (Φ p).2)‖ ≤
      2 * ‖ψ‖ / √(l (Φ p).1 (Φ p).2) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsl.le]
    gcongr
    exact norm_spinorInner_le (hn _) ψ hqp
  have h3 : |(∑ i, boxComponent he Φ p i x * pathDeriv e i l (Φ p).1 (Φ p).2) /
      (2 * l (Φ p).1 (Φ p).2)| ≤ d' / l (Φ p).1 (Φ p).2 := by
    have h4 : |∑ i, boxComponent he Φ p i x * pathDeriv e i l (Φ p).1 (Φ p).2| ≤ d' := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
        (sum_derivSize_pathDeriv_le (e := e) 0 l _ _))
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hx i)
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * l (Φ p).1 (Φ p).2)]
    gcongr
    linarith
  rw [covariantDeriv_fieldCoordinate hn hdir hΦ hq hl hl0 hz hV hv (fun p hp => (hq1 p hp).2.1)
    (fun p hp => ⟨(hq1 p hp).1, (hq1 p hp).2.2⟩) hp x]
  refine (norm_sub_le _ _).trans ((add_le_add (h2 _) ((norm_mul_le _ _).trans (mul_le_mul
    (b := d' / l (Φ p).1 (Φ p).2) ?_ (h2 φ) (norm_nonneg _) (by positivity)))).trans ?_)
  · rwa [Complex.norm_real]
  · rw [mul_div_assoc', ← add_div]
    gcongr
    have h4 : 0 ≤ d' / l (Φ p).1 (Φ p).2 * ‖φ‖ := by positivity
    have h5 : 0 ≤ d * ‖φ‖ := by positivity
    have h6 := mul_nonneg hC h4
    have h7 := mul_nonneg hC hG
    linarith

/-- The size of the two-form of the zeros in coordinates. -/
theorem exists_abs_windingForm_le [CompactSpace Y] [T2Space Y] : ∃ C, 0 ≤ C ∧
    ∀ l v z V Φ q, IsSmoothFunctionFamily l → IsSmoothFunctionFamily v →
    MonopoleFloer.IsSmoothFamily z → IsOpen V →
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V → ContDiffOn ℝ ∞ q V →
    (∀ p ∈ V, 0 < l (Φ p).1 (Φ p).2) → (∀ p ∈ V, ‖q p‖ = 1 ∧
      v (Φ p).1 (Φ p).2 ⬝ᵥ v (Φ p).1 (Φ p).2 = 1 ∧
        imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) →
    ∀ p ∈ V, ∀ x y : ℂ × ℂ, ‖boxQuaternion he Φ p x‖ ≤ 1 → ‖boxQuaternion he Φ p y‖ ≤ 1 →
      |windingForm (fieldCoordinate he u l z Φ q) (lineConnection he u (fun t => (z t).1) Φ q) p
          ![x, y]| ≤
        C * ((gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) (Φ p).1 (Φ p).2 ^ 2 +
            (derivSize e 1 v (Φ p).1 (Φ p).2 +
              derivSize e 1 l (Φ p).1 (Φ p).2 / l (Φ p).1 (Φ p).2) ^ 2 *
                ‖(z (Φ p).1).2 (Φ p).2‖ ^ 2) / l (Φ p).1 (Φ p).2 +
          ∑ k, (|deriv (fun s => (z s).1 (Φ p).2 k) (Φ p).1| +
            |MonopoleFloer.starCurvature he u (z (Φ p).1).1 (Φ p).2 k|) +
          (1 + derivSize e 1 v (Φ p).1 (Φ p).2 ^ 2)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_covariantDeriv_fieldCoordinate_le (he := he) hdir hn
  obtain ⟨C₂, hC₂, h₂⟩ := exists_abs_connectionCurvature_sub_le (he := he) hdir hn
  refine ⟨64 * C₁ ^ 2 + 1 + C₂, by positivity,
    fun l v z V Φ q hl hv hz hV hΦ hq hl0 hq1 p hp x y hx hy => ?_⟩
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.1
  have hlp := hl0 p hp
  have h3 := two_pi_mul_windingForm hV (contDiffOn_fieldCoordinate hdir hΦ hq hl hl0 hz)
    (contDiffOn_lineConnection hdir hV hΦ hq ha) hp x y
  have h4 := h₁ l v z V Φ q hl hv hz hV hΦ hq hl0 hq1 p hp
  have h5 := h₂ _ v V Φ q ha hv hV hΦ hq hq1 p hp x y
  set A := lineConnection he u (fun t => (z t).1) Φ q
  set c := fieldCoordinate he u l z Φ q
  set φ := (z (Φ p).1).2 (Φ p).2
  set G := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) (Φ p).1 (Φ p).2
  set N := derivSize e 1 v (Φ p).1 (Φ p).2 + derivSize e 1 l (Φ p).1 (Φ p).2 / l (Φ p).1 (Φ p).2
  set S := ∑ k, (|deriv (fun s => (z s).1 (Φ p).2 k) (Φ p).1| +
    |MonopoleFloer.starCurvature he u (z (Φ p).1).1 (Φ p).2 k|)
  have hS (k : Fin 3) : |deriv (fun s => (z s).1 (Φ p).2 k) (Φ p).1| +
      |MonopoleFloer.starCurvature he u (z (Φ p).1).1 (Φ p).2 k| ≤ S :=
    Finset.single_le_sum (f := fun k => |deriv (fun s => (z s).1 (Φ p).2 k) (Φ p).1| +
      |MonopoleFloer.starCurvature he u (z (Φ p).1).1 (Φ p).2 k|) (fun k _ => by positivity)
      (Finset.mem_univ k)
  set D := C₁ * (G + N * ‖φ‖) / √(l (Φ p).1 (Φ p).2)
  have hD : D ^ 2 ≤ 2 * C₁ ^ 2 * ((G ^ 2 + N ^ 2 * ‖φ‖ ^ 2) / l (Φ p).1 (Φ p).2) := by
    rw [div_pow, Real.sq_sqrt hlp.le, mul_div_assoc']
    gcongr
    linarith [mul_nonneg (sq_nonneg C₁) (sq_nonneg (G - N * ‖φ‖))]
  have h6 : |16 * deriv Real.smoothTransition (8 * ‖c p‖ ^ 2 - 5) *
      (conj (covariantDeriv A c p x) * covariantDeriv A c p y).im| ≤ 32 * D ^ 2 := by
    have h7 := (Complex.abs_im_le_norm _).trans (norm_mul_le_of_le
      ((Complex.norm_conj _).trans_le (h4 x hx)) (h4 y hy))
    have h8 : |16 * deriv Real.smoothTransition (8 * ‖c p‖ ^ 2 - 5)| ≤ 32 := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) Real.smoothTransition.monotone.deriv_nonneg)]
      linarith [Real.deriv_smoothTransition_le_two (8 * ‖c p‖ ^ 2 - 5)]
    rw [abs_mul, sq D]
    exact mul_le_mul h8 h7 (abs_nonneg _) (by norm_num)
  have h7 {w : Fin 3 → ℝ} {a b : ℍ[ℝ]} (hw : ∀ k, |w k| ≤ S) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      |⟪imQ w, a * b⟫| ≤ 2 * S := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_ |>.trans
      (norm_imQ_le_of_abs_le hw))
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb
  have h8 : |connectionCurvature A p x y| ≤
      S + C₂ * (1 + derivSize e 1 v (Φ p).1 (Φ p).2 ^ 2) := by
    have h9 := h7 (w := fun k => deriv (fun s => (z s).1 (Φ p).2 k) (Φ p).1 +
      MonopoleFloer.starCurvature he u (z (Φ p).1).1 (Φ p).2 k)
      (fun k => (abs_add_le _ _).trans (hS k)) hy ((norm_star _).trans_le hx)
    have h10 := h7 (w := antiSelfDual he u (fun t => (z t).1) (Φ p).1 (Φ p).2)
      (fun k => (abs_sub _ _).trans (hS k)) ((norm_star _).trans_le hx) hy
    have h11 : C₂ * (1 + derivSize e 1 v (Φ p).1 (Φ p).2 ^ 2) * ‖boxQuaternion he Φ p x‖ *
        ‖boxQuaternion he Φ p y‖ ≤ C₂ * (1 + derivSize e 1 v (Φ p).1 (Φ p).2 ^ 2) := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ hx (norm_nonneg _) hy)
    rw [abs_le] at h5 h9 h10 ⊢
    constructor <;> linarith
  have h9 : |(1 - Real.smoothTransition (8 * ‖c p‖ ^ 2 - 5)) * connectionCurvature A p x y| ≤
      S + C₂ * (1 + derivSize e 1 v (Φ p).1 (Φ p).2 ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _
      (Real.smoothTransition.nonneg _))).trans h8
  have h10 : |windingForm c A p ![x, y]| ≤ |2 * Real.pi * windingForm c A p ![x, y]| := by
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) ((by linarith [Real.pi_gt_three] :
      (1 : ℝ) ≤ 2 * Real.pi).trans (le_abs_self _))
  refine h10.trans ?_
  rw [h3]
  refine (abs_sub _ _).trans ((add_le_add h6 h9).trans ?_)
  have h11 : 0 ≤ (G ^ 2 + N ^ 2 * ‖φ‖ ^ 2) / l (Φ p).1 (Φ p).2 := by positivity
  have h12 : 0 ≤ S := (by positivity : (0 : ℝ) ≤ _).trans (hS 0)
  have h13 := mul_nonneg hC₂ h11
  have h14 := mul_nonneg hC₂ h12
  have h15 := mul_nonneg (sq_nonneg C₁) h12
  have h16 := mul_nonneg (sq_nonneg C₁)
    (by positivity : 0 ≤ 1 + derivSize e 1 v (Φ p).1 (Φ p).2 ^ 2)
  have h17 := sq_nonneg (derivSize e 1 v (Φ p).1 (Φ p).2)
  linarith

omit hdir hn in
/-- The components of a two-form are its values on vectors of unit length in coordinates. -/
theorem norm_ofForm_le_of_boxForm {Φ : ℂ × ℂ → ℝ × Y} {p : ℂ × ℂ}
    {τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ} {B : ℝ}
    (hΦ : Function.Injective (boxQuaternion he Φ p)) (h : ∀ x y, ‖boxQuaternion he Φ p x‖ ≤ 1 →
      ‖boxQuaternion he Φ p y‖ ≤ 1 → |boxForm Φ τ p ![x, y]| ≤ B) :
    ‖(PathForm.ofForm e τ).1 (Φ p).1 (Φ p).2‖ + ‖(PathForm.ofForm e τ).2 (Φ p).1 (Φ p).2‖ ≤
      2 * B := by
  have hs : Function.Surjective (boxQuaternion he Φ p) := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hΦ
    simp [Module.finrank_prod, Quaternion.finrank_eq_four]
  choose X hX using fun i : Option (Fin 3) => hs (pathUnit i)
  have hX1 (i : Option (Fin 3)) : ‖boxQuaternion he Φ p (X i)‖ ≤ 1 := by rw [hX, norm_pathUnit]
  have h1 (i j : Option (Fin 3)) : boxComponent he Φ p j (X i) = if j = i then 1 else 0 := by
    rw [← inner_boxQuaternion, hX, inner_pathUnit]
  have h2 (i : Option (Fin 3)) : (boxDeriv Φ p (X i)).2 =
      ∑ k, boxComponent he Φ p (some k) (X i) • e k (Φ p).2 := by
    have h3 := (he.toBasisAt (mem_univ (Φ p).2)).sum_equivFun (boxDeriv Φ p (X i)).2
    simp only [IsLocalFrameOn.toBasisAt_coe] at h3
    exact h3.symm
  have h3 : boxDeriv Φ p (X none) = (1, 0) := by
    refine Prod.ext ((h1 none none).trans (if_pos rfl)) ((h2 none).trans ?_)
    simp [h1]
    rfl
  have h4 (k : Fin 3) : boxDeriv Φ p (X (some k)) = (0, e k (Φ p).2) := by
    refine Prod.ext ((h1 (some k) none).trans (if_neg (by simp))) ((h2 (some k)).trans ?_)
    simp [h1]
    rfl
  have h5 (i j : Option (Fin 3)) :
      |τ (Φ p) ![boxDeriv Φ p (X i), boxDeriv Φ p (X j)]| ≤ B := by
    refine le_of_eq_of_le (congrArg (fun m => |τ (Φ p) m|) ?_) (h _ _ (hX1 i) (hX1 j))
    exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have hB : 0 ≤ B := (abs_nonneg _).trans (h5 none none)
  rw [two_mul]
  refine add_le_add ((pi_norm_le_iff_of_nonneg hB).2 fun k => ?_)
    ((pi_norm_le_iff_of_nonneg hB).2 fun k => ?_)
  · have h6 := h5 none (some k)
    rwa [h3, h4] at h6
  · have h6 := h5 (some (k + 1)) (some (k + 2))
    rwa [h4, h4] at h6

/-- **The size of the two-form of the zeros.** -/
theorem exists_norm_ofForm_le [CompactSpace Y] [T2Space Y] : ∃ C, 0 ≤ C ∧ ∀ w z τ t y,
    IsSmoothFunctionFamily w → IsSmoothFamily z → IsZeroForm he u w z τ → w t y ≠ 0 →
      ‖(PathForm.ofForm e τ).1 t y‖ + ‖(PathForm.ofForm e τ).2 t y‖ ≤
        C * ((gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 + ‖(z t).2 y‖ ^ 2 *
            (1 + derivSize e 1 w t y / √(w t y ⬝ᵥ w t y)) ^ 2) / √(w t y ⬝ᵥ w t y) +
          ∑ k, (|deriv (fun s => (z s).1 y k) t| + |MonopoleFloer.starCurvature he u (z t).1 y k|) +
          (1 + derivSize e 1 w t y / √(w t y ⬝ᵥ w t y)) ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_abs_windingForm_le (he := he) hdir hn
  refine ⟨2 * (49 * C), by positivity, fun w z τ t y hw hz hτ h0 => ?_⟩
  let _ := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hm : 0 < √(w t y ⬝ᵥ w t y) := Real.sqrt_pos.2
    ((Finset.sum_nonneg fun k _ => mul_self_nonneg (w t y k)).lt_of_ne'
      (dotProduct_self_eq_zero.not.2 h0))
  obtain ⟨D, hD⟩ := exists_isFieldAt he (half_pos hm) (derivSize e 3 w t y)
  obtain ⟨l, v, hlv, hl⟩ := hD w hw
  obtain ⟨hlm, hF⟩ := hl t y (half_le_self hm.le)
  replace hF := hF le_rfl
  have hls := hF.smooth_length
  have hvs := hF.smooth_direction
  obtain ⟨h1, h2⟩ := derivSize_le_of_smul_eq (e := e) hls hvs (fun t y => (hlv t y).2)
    hF.eventually_dotProduct_self (hlv t y).1
  have hW : ∀ᶠ p in 𝓝 (t, y), √(w t y ⬝ᵥ w t y) / 2 < √(w p.1 p.2 ⬝ᵥ w p.1 p.2) ∧
      ‖imQ (v p.1 p.2) - imQ (v t y)‖ + ‖imQ (direction he u p.2) - imQ (direction he u y)‖ < 1 ∧
        v p.1 p.2 ⬝ᵥ v p.1 p.2 = 1 := by
    have c1 : Continuous fun p : ℝ × Y => √(w p.1 p.2 ⬝ᵥ w p.1 p.2) :=
      (hw.continuous.dotProduct hw.continuous).sqrt
    have c2 : Continuous fun p : ℝ × Y => ‖imQ (v p.1 p.2) - imQ (v t y)‖ +
        ‖imQ (direction he u p.2) - imQ (direction he u y)‖ :=
      ((imQCLM.continuous.comp hvs.continuous).sub continuous_const).norm.add
        (((imQCLM.continuous.comp hdir.continuous).comp continuous_snd).sub continuous_const).norm
    exact (c1.continuousAt.eventually (lt_mem_nhds (half_lt_self hm))).and
      ((c2.continuousAt.eventually (gt_mem_nhds (by simp))).and hF.eventually_dotProduct_self)
  obtain ⟨K, Φ, J, hΦ, hΦW, hΦ0, -⟩ := exists_isFieldChart_const he hdir hn (t, y) hW
  have hp : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
  obtain ⟨q, hq, hq1⟩ := exists_unit_section hdir hn hvs hΦ.contMDiffOn
    (fun p hp => (hΦW hp).2.2) hp fun p hp => by rw [hΦ0]; exact (hΦW hp).2.1.le
  have hlp (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) 2) : l (Φ p).1 (Φ p).2 =
      √(w (Φ p).1 (Φ p).2 ⬝ᵥ w (Φ p).1 (Φ p).2) := (hl _ _ (hΦW hp).1.le).1
  have h3 := hτ Φ q (ball 0 2) isOpen_ball hΦ.contMDiffOn hq (fun p hp => by
    refine ⟨fun h4 => ?_, (hq1 p hp).1, ?_⟩
    · have h5 := hlp p hp
      rw [h4, dotProduct_zero, Real.sqrt_zero] at h5
      exact (hlv _ _).1.ne' h5
    · rw [← hlp p hp, ← (hlv _ _).2, ← (hq1 p hp).2, ← smul_mul_assoc]
      exact congrArg (· * q p) (map_smul imQCLM _ _)) 0 hp
  have h4 : boxForm Φ τ 0 = windingForm (fieldCoordinate he u l z Φ q)
      (lineConnection he u (fun t => (z t).1) Φ q) 0 :=
    h3.trans (windingForm_congr (eventually_of_mem (isOpen_ball.mem_nhds hp) fun p hp => by
      simp only [fieldCoordinate, hlp p hp]) .rfl)
  have h5 := norm_ofForm_le_of_boxForm (he := he) ((injective_iff_map_eq_zero _).2 fun x hx =>
    norm_le_zero_iff.1 (by simpa [hx] using hΦ.norm_le 0 hp x)) fun a b ha hb =>
      (congrArg (fun σ => |σ ![a, b]|) h4).trans_le (h l v z (ball 0 2) Φ q hls hvs hz isOpen_ball
        hΦ.contMDiffOn hq (fun p _ => (hlv _ _).1)
          (fun p hp => ⟨(hq1 p hp).1, (hΦW hp).2.2, (hq1 p hp).2⟩) 0 hp a b ha hb)
  simp only [hΦ0, hlm] at h5 h1 h2
  set m := √(w t y ⬝ᵥ w t y)
  set d := derivSize e 1 w t y
  have h6 : derivSize e 1 v t y ≤ 4 * (d / m) := by
    rwa [← mul_div_assoc, le_div_iff₀' hm]
  have h7 : derivSize e 1 l t y / m ≤ 3 * (d / m) := by
    rw [← mul_div_assoc]
    gcongr
  have h8 : 0 ≤ d / m := div_nonneg (derivSize_nonneg _ _ _ _) hm.le
  have h9 := derivSize_nonneg (e := e) 1 v t y
  have h10 : 0 ≤ derivSize e 1 l t y / m := div_nonneg (derivSize_nonneg _ _ _ _) hm.le
  have h11 : (derivSize e 1 v t y + derivSize e 1 l t y / m) ^ 2 ≤ 49 * (1 + d / m) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) (by linarith : _ ≤ 7 * (1 + d / m)) 2).trans_eq (by ring)
  have h12 : derivSize e 1 v t y ^ 2 ≤ 16 * (d / m) ^ 2 :=
    (pow_le_pow_left₀ h9 h6 2).trans_eq (by ring)
  refine h5.trans ?_
  rw [mul_assoc, mul_comm 49, mul_assoc]
  gcongr
  have h13 : (gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 +
      (derivSize e 1 v t y + derivSize e 1 l t y / m) ^ 2 * ‖(z t).2 y‖ ^ 2) / m ≤
      49 * ((gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ^ 2 +
        ‖(z t).2 y‖ ^ 2 * (1 + d / m) ^ 2) / m) := by
    rw [mul_div_assoc']
    gcongr
    linarith [mul_le_mul_of_nonneg_right h11 (sq_nonneg ‖(z t).2 y‖),
      sq_nonneg (gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y)]
  have h14 : 0 ≤ ∑ k, (|deriv (fun s => (z s).1 y k) t| +
      |MonopoleFloer.starCurvature he u (z t).1 y k|) := Finset.sum_nonneg fun k _ => by positivity
  linarith [sq_nonneg (d / m)]

end SeibergWitten.MovingPath
