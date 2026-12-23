/-
The part of type (0, 2) of the curvature of a solution for a moving field in coordinates.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.ChartDerivatives
import Canon.Lemmas.SeibergWitten.MovingPath.FieldCoordinate
import Canon.Lemmas.SeibergWitten.MovingPath.InteriorExcess
import Canon.Lemmas.SeibergWitten.MovingPath.LineTrace
import Canon.Lemmas.SeibergWitten.MovingPath.VacuumCurvature
import Canon.Lemmas.SeibergWitten.MovingPath.WeakTorsion
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxTorsion

/-!
# The torsion of a solution for a moving field in coordinates

The curvature of a solution of the Seiberg-Witten equations for a large moving field is nearly of
type `(1, 1)` for the almost complex structure given by the direction of the field. The other part
is a linear function of the components of the spinor that are orthogonal to this direction. In an
integral against a test function it is bounded in terms of the test function, except near the zeros.
The constant depends only on bounds for the derivatives of the field and of the coordinates.

## Main definitions

* `SeibergWitten.MovingPath.crossField v j`: the standard vectors, made orthogonal to `v`.
* `SeibergWitten.MovingPath.chartTorsion he l v Φ x y j`: the coefficients of the torsion.

## Main result

* `SeibergWitten.MovingPath.exists_abs_integral_curvature_sub_le`
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexPosition FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The standard vectors, made orthogonal to the direction of the field. -/
def crossField (v : ℝ → Y → Fin 3 → ℝ) (j : Fin 3) (t : ℝ) (y : Y) : Fin 3 → ℝ :=
  Pi.single j 1 - v t y j • v t y

omit [IsManifold (𝓡 3) ∞ Y] in
theorem isSmoothFunctionFamily_crossField {v : ℝ → Y → Fin 3 → ℝ} (hv : IsSmoothFunctionFamily v)
    (j : Fin 3) : IsSmoothFunctionFamily (crossField v j) :=
  contMDiff_const.sub ((contMDiff_pi_space.1 hv j).smul hv)

omit [IsManifold (𝓡 3) ∞ Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace Y] in
theorem crossField_dotProduct {v : ℝ → Y → Fin 3 → ℝ} {t : ℝ} {y : Y} (hv : v t y ⬝ᵥ v t y = 1)
    (j : Fin 3) : crossField v j t y ⬝ᵥ v t y = 0 := by
  rw [crossField, sub_dotProduct, smul_dotProduct, hv, single_dotProduct]
  simp

include he in
theorem exists_derivSize_crossField_le [CompactSpace Y] (D : ℝ) : ∃ D', D ≤ D' ∧
    ∀ v : ℝ → Y → Fin 3 → ℝ, IsSmoothFunctionFamily v → ∀ t y, derivSize e 2 v t y ≤ D → ∀ j,
      derivSize e 2 (crossField v j) t y ≤ D' := by
  choose C hC h1 using fun j : Fin 3 => exists_derivSize_const_le he
    (f := fun _ : Y => (Pi.single j 1 : Fin 3 → ℝ)) contMDiff_const 2
  let B (j : Fin 3) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    -(ContinuousLinearMap.lsmul ℝ ℝ).comp (ContinuousLinearMap.proj j)
  have hB j : 0 ≤ (2 ^ (2 + 1) - 1) * ‖B j‖ := mul_nonneg (by norm_num) (norm_nonneg _)
  refine ⟨max D (∑ j, (C j + (2 ^ (2 + 1) - 1) * ‖B j‖ * (|D| * |D|))), le_max_left _ _,
    fun v hv t y hD j => .trans ?_ (le_max_right _ _)⟩
  have hs : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => (Pi.single j 1 : Fin 3 → ℝ) :=
    contMDiff_const
  have h2 : crossField v j = fun t y => Pi.single j 1 + B j (v t y) (v t y) := by
    funext t y
    simp [crossField, B, sub_eq_add_neg]
  have h3 := hD.trans (le_abs_self D)
  rw [h2]
  refine ((derivSize_add_le he 2 hs (isSmoothFunctionFamily_bilin (B j) hv hv) t y).trans
    (add_le_add (h1 j t y) ((derivSize_bilin_le he (B j) 2 hv hv t y).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul h3 h3 (derivSize_nonneg _ _ _ _) (abs_nonneg D))
        (hB j))))).trans ?_
  exact Finset.single_le_sum (f := fun j => C j + (2 ^ (2 + 1) - 1) * ‖B j‖ * (|D| * |D|))
    (fun j _ => add_nonneg (hC j) (mul_nonneg (hB j) (by positivity))) (Finset.mem_univ j)

/-- The coefficients of the torsion in coordinates. -/
def chartTorsion (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ) (Φ : ℂ × ℂ → ℝ × Y) (x y : ℂ × ℂ)
    (j : Fin 3) (p : ℂ × ℂ) : ℝ :=
  torsion (v (Φ p).1 (Φ p).2) (boxQuaternion he Φ p y * star (boxQuaternion he Φ p x))
    (imQ (Pi.single j 1)) / (4 * l (Φ p).1 (Φ p).2)

/-- The derivatives of a pair of functions. -/
private theorem norm_iteratedFDeriv_prodMk_le {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : E → F} {g : E → G} {n : ℕ} {p : E} (hf : ContDiffAt ℝ ∞ f p)
    (hg : ContDiffAt ℝ ∞ g p) {B : ℝ} (h1 : ‖iteratedFDeriv ℝ n f p‖ ≤ B)
    (h2 : ‖iteratedFDeriv ℝ n g p‖ ≤ B) : ‖iteratedFDeriv ℝ n (fun q => (f q, g q)) p‖ ≤ B := by
  rw [iteratedFDeriv_prodMk hf hg (mod_cast le_top), ContinuousMultilinearMap.opNorm_prod]
  exact max_le h1 h2

/-- The coefficients of the torsion in coordinates have bounded derivatives. -/
theorem exists_norm_iteratedFDeriv_chartTorsion_le (D K : ℝ) : ∃ C, 0 ≤ C ∧ ∀ l v V Φ J, IsOpen V →
    IsFieldChart he v K V Φ J → (∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2) →
    ∀ x y : ℂ × ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ j, ContDiffOn ℝ ∞ (chartTorsion he l v Φ x y j) V ∧
      ∀ p ∈ V, ∀ n ≤ 2, ‖iteratedFDeriv ℝ n (chartTorsion he l v Φ x y j) p‖ ≤ C := by
  let G (j : Fin 3) (w : (ℂ × ℂ →L[ℝ] ℍ[ℝ]) × (Fin 3 → ℝ) × ℝ × (ℂ × ℂ) × (ℂ × ℂ)) : ℝ :=
    torsion w.2.1 (w.1 w.2.2.2.2 * star (w.1 w.2.2.2.1)) (imQ (Pi.single j 1)) / (4 * w.2.2.1)
  set O : Set ((ℂ × ℂ →L[ℝ] ℍ[ℝ]) × (Fin 3 → ℝ) × ℝ × (ℂ × ℂ) × (ℂ × ℂ)) := {w | w.2.2.1 ≠ 0}
  have hO : IsOpen O := isOpen_ne_fun (by fun_prop) continuous_const
  have hG j : ContDiffOn ℝ ∞ (G j) O := by
    have h1 : ContDiff ℝ ∞ fun w : (ℂ × ℂ →L[ℝ] ℍ[ℝ]) × (Fin 3 → ℝ) × ℝ × (ℂ × ℂ) × (ℂ × ℂ) =>
        w.1 w.2.2.2.2 * star (w.1 w.2.2.2.1) :=
      (contDiff_fst.clm_apply (by fun_prop)).mul (starQuaternionCLM.contDiff.comp
        (contDiff_fst.clm_apply (by fun_prop)))
    have h2 : ContDiff ℝ ∞ fun w : (ℂ × ℂ →L[ℝ] ℍ[ℝ]) × (Fin 3 → ℝ) × ℝ × (ℂ × ℂ) × (ℂ × ℂ) =>
        imQ w.2.1 := imQCLM.contDiff.comp (by fun_prop)
    exact (contDiff_const.inner ℝ (((h2.mul h1).mul h2).neg.sub h1)).contDiffOn.div
      (by fun_prop) fun w hw => mul_ne_zero four_ne_zero hw
  by_cases hD : 1 ≤ D
  swap
  · exact ⟨0, le_rfl, fun l v V Φ J hV hΦ h x y hx hy j => ⟨fun p hp =>
      absurd (h p hp).length_bounds.1 hD, fun p hp => absurd (h p hp).length_bounds.1 hD⟩⟩
  have : ProperSpace (ℂ × ℂ →L[ℝ] ℍ[ℝ]) := FiniteDimensional.proper ℝ (ℂ × ℂ →L[ℝ] ℍ[ℝ])
  set M : Set ((ℂ × ℂ →L[ℝ] ℍ[ℝ]) × (Fin 3 → ℝ) × ℝ × (ℂ × ℂ) × (ℂ × ℂ)) :=
    closedBall 0 K ×ˢ closedBall 0 D ×ˢ Icc (1 / D) D ×ˢ closedBall 0 1 ×ˢ closedBall 0 1
  have hM : IsCompact M := (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
    (isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))))
  have hMO : M ⊆ O := fun w hw => ((by positivity : 0 < 1 / D).trans_le hw.2.2.1.1).ne'
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_iteratedFDeriv_chart_le he (Fin 3 → ℝ) K 2 (by norm_num)
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_iteratedFDeriv_chart_le he ℝ K 2 (by norm_num)
  choose C hC h3 using fun j => FieldParts.exists_norm_iteratedFDeriv_comp_le (D := ℂ × ℂ) hO (hG j)
    hM hMO 2 (|K| + (C₁ + C₂) * D + 1)
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hC j,
    fun l v V Φ J hV hΦ h x y hx hy j => ?_⟩
  have hF := hΦ.contDiffOn_boxQuaternion hV
  have hl0 p (hp : p ∈ V) := (h p hp).length_bounds.2.1.ne'
  have hf (p₀) (hp₀ : p₀ ∈ V) : ContDiffOn ℝ ∞ (fun p =>
      (boxQuaternion he Φ p, v (Φ p).1 (Φ p).2, l (Φ p).1 (Φ p).2, x, y)) V :=
    hF.prodMk ((contDiffOn_comp_box (h p₀ hp₀).smooth_direction hΦ.contMDiffOn).prodMk
      ((contDiffOn_comp_box (h p₀ hp₀).smooth_length hΦ.contMDiffOn).prodMk contDiffOn_const))
  refine ⟨fun p hp => ((hG j).comp (hf p hp) hl0) p hp, fun p hp n hn => ?_⟩
  have hv := contDiffOn_comp_box (h p hp).smooth_direction hΦ.contMDiffOn
  have hl := contDiffOn_comp_box (h p hp).smooth_length hΦ.contMDiffOn
  have hVp := hV.mem_nhds hp
  have hc {c : ℂ × ℂ} (hc : ‖c‖ ≤ 1) (m : ℕ) :
      ‖iteratedFDeriv ℝ m (fun _ : ℂ × ℂ => c) p‖ ≤ |K| + (C₁ + C₂) * D + 1 := by
    have h4 : 0 ≤ |K| + (C₁ + C₂) * D := by positivity
    rcases eq_or_ne m 0 with rfl | hm
    · rw [norm_iteratedFDeriv_zero]
      linarith
    · rw [iteratedFDeriv_const_of_ne hm]
      simp only [Pi.zero_apply, norm_zero]
      linarith
  refine (h3 j hV (hf p hp) p hp ?_ (fun m hm => ?_) n hn).trans
    (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ j))
  · obtain ⟨-, hl0, hlD⟩ := (h p hp).length_bounds
    refine ⟨mem_closedBall_zero_iff.2 (hΦ.norm_boxQuaternion_le hp), mem_closedBall_zero_iff.2
      ((norm_le_derivSize 3 v _ _).trans (h p hp).derivSize_direction_le), ⟨?_, hlD⟩,
        mem_closedBall_zero_iff.2 hx, mem_closedBall_zero_iff.2 hy⟩
    exact (div_le_iff₀' (by linarith)).2 (h p hp).one_le
  · have h4 : |K| ≤ |K| + (C₁ + C₂) * D + 1 := by
      have : 0 ≤ (C₁ + C₂) * D := by positivity
      linarith
    have h5 : C₁ * D ≤ |K| + (C₁ + C₂) * D + 1 := by
      have : 0 ≤ C₂ * D := by positivity
      linarith [abs_nonneg K]
    have h6 : C₂ * D ≤ |K| + (C₁ + C₂) * D + 1 := by
      have : 0 ≤ C₁ * D := by positivity
      linarith [abs_nonneg K]
    refine norm_iteratedFDeriv_prodMk_le (hF.contDiffAt hVp)
      (((hv.prodMk (hl.prodMk contDiffOn_const))).contDiffAt hVp)
      ((hΦ.norm_iteratedFDeriv_le p hp m hm).trans ((le_abs_self K).trans h4))
      (norm_iteratedFDeriv_prodMk_le (hv.contDiffAt hVp)
        ((hl.prodMk contDiffOn_const).contDiffAt hVp) (.trans (.trans
          (h1 v V Φ J hV hΦ _ (h p hp).smooth_direction p hp m hm) (mul_le_mul_of_nonneg_left
            ((derivSize_mono (by norm_num) _ _ _).trans (h p hp).derivSize_direction_le) hC₁)) h5)
        (norm_iteratedFDeriv_prodMk_le (hl.contDiffAt hVp) contDiffAt_const (.trans (.trans
          (h2 v V Φ J hV hΦ _ (h p hp).smooth_length p hp m hm) (mul_le_mul_of_nonneg_left
            ((derivSize_mono (by norm_num) _ _ _).trans (h p hp).derivSize_length_le) hC₂)) h6)
          (norm_iteratedFDeriv_prodMk_le contDiffAt_const contDiffAt_const (hc hx m) (hc hy m))))

variable {he} [CompactSpace Y] [T2Space Y] {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn

/-- The part of type `(0, 2)` of the curvature in terms of the spinor. -/
theorem exists_abs_curvature_sub_sum_le (D K : ℝ) : ∃ C, 0 ≤ C ∧ ∀ r l v z V Φ J q, IsOpen V →
    IsFieldChart he v K V Φ J → ContDiffOn ℝ ∞ q V →
    (∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) →
    (∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧ IsPathAt he u l v r z (Φ p).1 (Φ p).2) →
    ∀ p ∈ V, ∀ x y, |connectionCurvature (lineConnection he u (fun t => (z t).1) Φ q) p (J p x)
      (J p y) - connectionCurvature (lineConnection he u (fun t => (z t).1) Φ q) p x y -
        ∑ j, chartTorsion he l v Φ x y j p * (r * l (Φ p).1 (Φ p).2 *
          (spinorVector (direction he u (Φ p).2) ((z (Φ p).1).2 (Φ p).2) ⬝ᵥ
            crossField v j (Φ p).1 (Φ p).2))| ≤ C * ‖x‖ * ‖y‖ := by
  obtain ⟨C, hC, h1⟩ := exists_abs_connectionCurvature_sub_le hdir hn
  refine ⟨5 * (C * (1 + D ^ 2) * K ^ 2), by positivity,
    fun r l v z V Φ J q hV hΦ hq hq1 h p hp x y => ?_⟩
  obtain ⟨h2, h3⟩ := h p hp
  obtain ⟨-, hl, -⟩ := h2.length_bounds
  have hv1 := h2.eventually_dotProduct_self.self_of_nhds
  have h4 := h1 (fun t => (z t).1) v V Φ q h3.smooth.1 h2.smooth_direction hV hΦ.contMDiffOn hq
    (fun p hp => ⟨(hq1 p hp).1, (h p hp).1.eventually_dotProduct_self.self_of_nhds,
      (hq1 p hp).2⟩) p hp
  have h5 (x : ℂ × ℂ) : ‖boxQuaternion he Φ p x‖ ≤ K * ‖x‖ :=
    (boxQuaternion he Φ p).le_of_opNorm_le (hΦ.norm_boxQuaternion_le hp) x
  have h6 := abs_form_sub_torsion_le (E := C * (1 + D ^ 2) * K ^ 2) hv1
    (fun x y => (h4 x y).trans ?_) (by positivity) (hΦ.boxQuaternion_apply p hp) (fun x => ?_) x y
  · set s := spinorVector (direction he u (Φ p).2) ((z (Φ p).1).2 (Φ p).2)
    have h7 : r • (imQ s - l (Φ p).1 (Φ p).2 • imQ (v (Φ p).1 (Φ p).2)) =
        imQ (r • (s - l (Φ p).1 (Φ p).2 • v (Φ p).1 (Φ p).2)) := by
      simp only [← imQCLM_apply, map_smul, map_sub]
    rw [h3.selfDual_eq, h7, torsion_imQ hv1, Finset.sum_div] at h6
    refine (le_of_eq ?_).trans (h6.trans_eq (by ring))
    refine congrArg (fun a => |_ - a|) (Finset.sum_congr rfl fun j _ => ?_)
    have h7 := crossField_dotProduct hv1 j
    rw [dotProduct_comm] at h7
    have h8 : (r • (s - l (Φ p).1 (Φ p).2 • v (Φ p).1 (Φ p).2)) ⬝ᵥ
        crossField v j (Φ p).1 (Φ p).2 = r * (s ⬝ᵥ crossField v j (Φ p).1 (Φ p).2) := by
      rw [smul_dotProduct, sub_dotProduct, smul_dotProduct, h7, smul_zero, sub_zero, smul_eq_mul]
    refine .trans ?_ (congrArg (· * torsion (v (Φ p).1 (Φ p).2) (boxQuaternion he Φ p y *
      star (boxQuaternion he Φ p x)) (imQ (Pi.single j 1)) / 4) h8.symm)
    rw [chartTorsion]
    field_simp
  · have h7 := (derivSize_mono (e := e) (show 1 ≤ 3 by norm_num) v (Φ p).1 (Φ p).2).trans
      h2.derivSize_direction_le
    have h8 := derivSize_nonneg (e := e) 1 v (Φ p).1 (Φ p).2
    calc _ ≤ C * (1 + D ^ 2) * (K * ‖x‖) * (K * ‖y‖) := by
          gcongr
          exacts [mul_nonneg (by positivity) ((norm_nonneg _).trans (h5 x)), h5 x, h5 y]
      _ = _ := by ring
  · have h7 := hΦ.isNearlyStandard.norm_sub_smul_le p hp x
    have h8 := norm_le_norm_sub_add (J p x) (I • x)
    rw [norm_smul, norm_I, one_mul] at h8
    linarith [norm_nonneg x]

/-- The part of type `(0, 2)` of the curvature on short vectors in an integral. -/
theorem exists_abs_integral_curvature_sub_le_of_norm_le (D κ K : ℝ) : ∃ C, 0 ≤ C ∧ ∀ r, C ≤ r →
    ∀ l v z V Φ J q, IsOpen V → V.Nonempty → IsFieldChart he v K V Φ J → ContDiffOn ℝ ∞ q V →
    (∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) →
    (∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
      IsBoundedAt he u l v κ r z (Φ p).1 (Φ p).2) →
    let w := fieldCoordinate he u l z Φ q
    let A := lineConnection he u (fun t => (z t).1) Φ q
    ∀ h : ℂ × ℂ → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ V → ∀ x y, ‖x‖ ≤ 1 →
      ‖y‖ ≤ 1 →
      |∫ p, h p * (connectionCurvature A p (J p x) (J p y) - connectionCurvature A p x y)| ≤
        C * ∫ p, (|h p| + (‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) *
          (1 - ‖w p‖ ^ 2 + C / r)) := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨E, hE, h12⟩ := exists_abs_curvature_sub_sum_le hdir hn D K
  obtain ⟨D', hD', hη⟩ := exists_derivSize_crossField_le he D
  obtain ⟨C₁, hC₁, h14⟩ := exists_spinorVector_eq_sum hdir hn D' κ
  obtain ⟨B₁, hB₁, hb⟩ := exists_norm_iteratedFDeriv_boxFrame_le he K
  obtain ⟨B₂, hB₂, hk⟩ := exists_norm_iteratedFDeriv_chartTorsion_le he D K
  obtain ⟨C₂, hC₂, hint⟩ := FieldParts.exists_forall_abs_integral_mul_le (E := ℂ × ℂ) (μ := volume)
    (Option (Fin 3)) (B := B₁ + B₂) (by positivity)
  set c := C₁ * (1 + |D|)
  have hc : 0 < c := by positivity
  refine ⟨c + (3 * (C₂ * c) + E), by positivity, fun r hr l v z V Φ J q hV hV0 hΦ hq hq1 H => ?_⟩
  intro w A h hh hhc hhV x y hx hy
  set K₀ := c + (3 * (C₂ * c) + E)
  have hcK : c ≤ K₀ := le_add_of_nonneg_right (by positivity)
  have hK₀ : 0 < K₀ := hc.trans_le hcK
  have hr0 : 0 < r := hK₀.trans_le hr
  have hC₁c : C₁ ≤ c := le_mul_of_one_le_right hC₁.le (by linarith [abs_nonneg D])
  obtain ⟨p₀, hp₀⟩ := hV0
  have hl := (H p₀ hp₀).1.smooth_length
  have hv := (H p₀ hp₀).1.smooth_direction
  have hz := (H p₀ hp₀).2.smooth
  choose a b ha hb' hab using fun j => h14 r ((hC₁c.trans hcK).trans hr) l v (crossField v j) z hl
    hv (isSmoothFunctionFamily_crossField hv j) hz
  set m : ℂ × ℂ → ℝ := fun p => 1 - ‖w p‖ ^ 2 + K₀ / r
  set σ : Fin 3 → ℂ × ℂ → ℝ := fun j p => r * l (Φ p).1 (Φ p).2 *
    (spinorVector (direction he u (Φ p).2) ((z (Φ p).1).2 (Φ p).2) ⬝ᵥ
      crossField v j (Φ p).1 (Φ p).2)
  have hP j p (hp : p ∈ V) := hab j (Φ p).1 (Φ p).2 ((H p hp).1.mono hD') (H p hp).2
    (hη v hv _ _ ((derivSize_mono (by norm_num) _ _ _).trans (H p hp).1.derivSize_direction_le) j)
    ((H p hp).1.eventually_dotProduct_self.mono fun x hx => crossField_dotProduct hx j)
  have hm p (hp : p ∈ V) : C₁ * (defect l z (Φ p).1 (Φ p).2 + C₁ / r) ≤ c * m p ∧ m p ≤ 2 := by
    obtain ⟨hD1, hL, hLD⟩ := (H p hp).1.length_bounds
    have hDL := (H p hp).1.one_le
    have hv1 := (H p hp).1.eventually_dotProduct_self.self_of_nhds
    have h2 := norm_sq_eq (φ := (z (Φ p).1).2 (Φ p).2) hv1 (hn (Φ p).2)
    have h3 : ‖w p‖ ^ 2 * l (Φ p).1 (Φ p).2 = ‖alphaField he u v z (Φ p).1 (Φ p).2‖ ^ 2 := by
      rw [norm_fieldCoordinate hn hv1 (hq1 p hp).1 (hq1 p hp).2, div_pow, Real.sq_sqrt hL.le,
        div_mul_cancel₀ _ hL.ne']
    have h4 := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hP 0 p hp).1) hC₁
    have h5 : defect l z (Φ p).1 (Φ p).2 + C₁ / r ≤
        l (Φ p).1 (Φ p).2 * (1 - ‖w p‖ ^ 2 + D * C₁ / r) := by
      have h6 := mul_le_mul_of_nonneg_right hDL (div_nonneg hC₁.le hr0.le)
      change _ = ‖alphaField he u v z (Φ p).1 (Φ p).2‖ ^ 2 +
        ‖betaField he u v z (Φ p).1 (Φ p).2‖ ^ 2 at h2
      rw [defect, h2, ← h3, mul_div_assoc]
      linarith [sq_nonneg ‖betaField he u v z (Φ p).1 (Φ p).2‖]
    have h6 := nonneg_of_mul_nonneg_right (h4.trans h5) hL
    have h7 : D * C₁ / r ≤ K₀ / r := by
      gcongr
      refine le_trans ?_ hcK
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((le_abs_self D).trans (by linarith)) hC₁.le
    refine ⟨(mul_le_mul_of_nonneg_left (h5.trans ((mul_le_mul_of_nonneg_right (hLD.trans
      ((le_abs_self D).trans (le_add_of_nonneg_left zero_le_one))) h6).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right h7 _) (by positivity)))) hC₁.le).trans_eq
          (mul_assoc _ _ _).symm, ?_⟩
    have h8 : K₀ / r ≤ 1 := (div_le_one hr0).2 hr
    simp only [m]
    linarith [sq_nonneg ‖w p‖]
  have hwc : ContDiffOn ℝ ∞ w V := contDiffOn_fieldCoordinate hdir hΦ.contMDiffOn hq hl
    (fun p hp => (H p hp).1.length_bounds.2.1) hz
  have hmc : ContinuousOn m V :=
    ((continuousOn_const.sub (hwc.continuousOn.norm.pow 2)).add continuousOn_const)
  have hσ j : ContinuousOn (σ j) V := (contDiffOn_comp_box (f := fun t y => r * l t y *
    (spinorVector (direction he u y) ((z t).2 y) ⬝ᵥ crossField v j t y)) ((hl.const_smul r).smul
      (IsSmoothFunctionFamily.sum fun k => (isSmoothFunctionFamily_spinorVector (he := he)
        (f := fun t => (z t).2) hdir hz.2 k).smul (contMDiff_pi_space.1
          (isSmoothFunctionFamily_crossField hv j) k))) hΦ.contMDiffOn).continuousOn
  have hD : ContinuousOn (fun p =>
      connectionCurvature A p (J p x) (J p y) - connectionCurvature A p x y) V := by
    have hA : ContinuousOn (fderiv ℝ A) V := (contDiffOn_lineConnection (a := fun t => (z t).1) hdir
      hV hΦ.contMDiffOn hq hz.1).continuousOn_fderiv_of_isOpen hV (by simp)
    have h2 w : ContinuousOn (fun p => J p w) V :=
      hΦ.contDiffOn.continuousOn.clm_apply continuousOn_const
    exact (((hA.clm_apply (h2 x)).clm_apply (h2 y)).sub ((hA.clm_apply (h2 y)).clm_apply
      (h2 x))).sub (((hA.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
        ((hA.clm_apply continuousOn_const).clm_apply continuousOn_const))
  set N : ℂ × ℂ → ℝ := fun p => |h p| + (‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) * m p
  have hkj j := hk l v V Φ J hV hΦ (fun p hp => (H p hp).1) x y hx hy j
  have h1 j : |∫ p, h p * (chartTorsion he l v Φ x y j p * σ j p)| ≤ C₂ * c * ∫ p, N p := by
    refine hint hV (fun i => contDiffOn_boxFrame he hΦ.isBox hV i) (hkj j).1 hhc hhV
      (fun p hp n hn => ⟨((hkj j).2 p (hhV hp) n hn).trans (le_add_of_nonneg_left hB₁), fun i =>
        (hb v V Φ J hV hΦ p (hhV hp) n hn i).trans (le_add_of_nonneg_right hB₂)⟩) h
      (fun p => a j (Φ p).1 (Φ p).2) (fun i p => b j i (Φ p).1 (Φ p).2) m (σ j) c hh subset_rfl
      (contDiffOn_comp_box (ha j) hΦ.contMDiffOn) (fun i => contDiffOn_comp_box (hb' j i)
        hΦ.contMDiffOn) (hmc.mono hhV) ((hσ j).mono hhV) hc fun p hp => ?_
    obtain ⟨h2, h3, h4⟩ := hP j p (hhV hp)
    refine ⟨h2.trans (hm p (hhV hp)).1, fun i => (h3 i).trans (hm p (hhV hp)).1, (hm p (hhV hp)).2,
      .trans (le_of_eq ?_) (h4.trans hC₁c)⟩
    have h5 i : pathDeriv e i (pathDeriv e i (a j)) (Φ p).1 (Φ p).2 = fderiv ℝ
        (fun q => fderiv ℝ (fun p => a j (Φ p).1 (Φ p).2) q (boxFrame he Φ i q)) p
          (boxFrame he Φ i p) :=
      pathDeriv_box hΦ.isBox hV ((ha j).pathDeriv he i)
        (fun q hq => pathDeriv_box hΦ.isBox hV (ha j) (fun _ _ => rfl) hq i) (hhV hp) i
    have h6 i : pathDeriv e i (b j i) (Φ p).1 (Φ p).2 = fderiv ℝ
        (fun p => b j i (Φ p).1 (Φ p).2) p (boxFrame he Φ i p) :=
      pathDeriv_box hΦ.isBox hV (hb' j i) (fun _ _ => rfl) (hhV hp) i
    simp only [h5, h6, σ]
  set G : ℂ × ℂ → ℝ := fun p =>
    connectionCurvature A p (J p x) (J p y) - connectionCurvature A p x y
  have e0 p (hp : p ∉ tsupport h) := FieldParts.eq_zero_of_notMem (g := h) subset_rfl hp
  have i1 : Integrable fun p => h p * G p := FieldParts.integrable_of_eq_zero hhc
    (hh.continuous.continuousOn.mul (hD.mono hhV)) fun p hp => by rw [(e0 p hp).1, zero_mul]
  have i2 j : Integrable fun p => h p * (chartTorsion he l v Φ x y j p * σ j p) :=
    FieldParts.integrable_of_eq_zero hhc (hh.continuous.continuousOn.mul
      (((hkj j).1.continuousOn.mul (hσ j)).mono hhV)) fun p hp => by rw [(e0 p hp).1, zero_mul]
  have iN : Integrable N := FieldParts.integrable_add_mul hhc hh subset_rfl (hmc.mono hhV)
  have hN p : |h p| ≤ N p := by
    by_cases hp : p ∈ tsupport h
    · refine le_add_of_nonneg_right (mul_nonneg (by positivity) ?_)
      exact nonneg_of_mul_nonneg_right ((abs_nonneg _).trans ((hP 0 p (hhV hp)).1.trans
        (hm p (hhV hp)).1)) hc
    · have h2 := FieldParts.eq_zero_of_notMem (g := fderiv ℝ h) (tsupport_fderiv_subset ℝ) hp
      simp only [N, (e0 p hp).1, h2.1, h2.2, norm_zero, add_zero, zero_mul, le_refl]
  have h5 : |∫ p, (h p * G p - ∑ j, h p * (chartTorsion he l v Φ x y j p * σ j p))| ≤
      E * ∫ p, N p := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (iN.const_mul _) (.of_forall fun p => ?_)
    rw [← Finset.mul_sum, ← mul_sub, norm_mul, mul_comm]
    by_cases hp : p ∈ tsupport h
    · refine mul_le_mul ?_ (hN p) (norm_nonneg _) hE
      refine (h12 r l v z V Φ J q hV hΦ hq hq1 (fun p hp => ⟨(H p hp).1, (H p hp).2.toIsPathAt⟩) p
        (hhV hp) x y).trans ?_
      exact (mul_le_of_le_one_right (by positivity) hy).trans (mul_le_of_le_one_right hE hx)
    · rw [(e0 p hp).1, norm_zero, mul_zero]
      exact mul_nonneg hE ((abs_nonneg _).trans (hN p))
  rw [integral_sub i1 (integrable_finsetSum _ fun j _ => i2 j),
    integral_finsetSum _ fun j _ => i2 j] at h5
  have h6 : |∑ j, ∫ p, h p * (chartTorsion he l v Φ x y j p * σ j p)| ≤
      3 * (C₂ * c) * ∫ p, N p := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h1 j).trans_eq ?_)
    simp
    ring
  have h7 : 0 ≤ c * ∫ p, N p :=
    mul_nonneg hc.le (integral_nonneg fun p => (abs_nonneg _).trans (hN p))
  rw [abs_le] at h5 h6 ⊢
  simp only [K₀]
  constructor <;> linarith

/-- **The part of type `(0, 2)`** of the curvature is bounded as a distribution, except near the
zeros, where it is a sum of derivatives of functions that are as small as `1 - |w|²`. -/
theorem exists_abs_integral_curvature_sub_le (D κ K : ℝ) : ∃ C, 0 ≤ C ∧ ∀ r, C ≤ r →
    ∀ l v z V Φ J q, IsOpen V → IsFieldChart he v K V Φ J → ContDiffOn ℝ ∞ q V →
    (∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) →
    (∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
      IsBoundedAt he u l v κ r z (Φ p).1 (Φ p).2) →
    let w := fieldCoordinate he u l z Φ q
    let A := lineConnection he u (fun t => (z t).1) Φ q
    ∀ h : ℂ × ℂ → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ V → ∀ x y,
      |∫ p, h p * (connectionCurvature A p (J p x) (J p y) - connectionCurvature A p x y)| ≤
        C * ‖x‖ * ‖y‖ * ∫ p, (|h p| + (‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) *
          (1 - ‖w p‖ ^ 2 + C / r)) := by
  obtain ⟨C, hC, h1⟩ := exists_abs_integral_curvature_sub_le_of_norm_le hdir hn D κ K
  refine ⟨C, hC, fun r hr l v z V Φ J q hV hΦ hq hq1 H => ?_⟩
  intro w A h hh hhc hhV x y
  rcases V.eq_empty_or_nonempty with rfl | hV0
  · obtain rfl : h = 0 := tsupport_eq_empty_iff.1 (subset_empty_iff.1 hhV)
    simp
  have h2 (x : ℂ × ℂ) : ‖‖x‖⁻¹ • x‖ ≤ 1 ∧ x = ‖x‖ • ‖x‖⁻¹ • x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx),
        smul_inv_smul₀ (norm_ne_zero_iff.2 hx)]
      exact ⟨le_rfl, rfl⟩
  have h3 p : h p * (connectionCurvature A p (J p x) (J p y) - connectionCurvature A p x y) =
      ‖x‖ * ‖y‖ * (h p * (connectionCurvature A p (J p (‖x‖⁻¹ • x)) (J p (‖y‖⁻¹ • y)) -
        connectionCurvature A p (‖x‖⁻¹ • x) (‖y‖⁻¹ • y))) := by
    conv_lhs => rw [(h2 x).2, (h2 y).2]
    simp only [connectionCurvature, map_smul, _root_.smul_apply, smul_eq_mul]
    ring
  have h4 := h1 r hr l v z V Φ J q hV hV0 hΦ hq hq1 H h hh hhc hhV _ _ (h2 x).1 (h2 y).1
  simp only [h3]
  rw [integral_const_mul, abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq (by ring)

end SeibergWitten.MovingPath
