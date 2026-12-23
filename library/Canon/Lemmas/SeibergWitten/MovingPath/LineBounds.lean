/-
A solution in coordinates is nearly holomorphic, and its curvature is nearly negative.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.LineDerivative
import Canon.Lemmas.SeibergWitten.MovingPath.VacuumCurvature

/-!
# Solutions in coordinates at a point

For a solution of the expected size the part along the vacuum is a complex function in coordinates.
It is nearly holomorphic, and its curvature is nearly negative on complex lines. The constants do
not depend on the field, the coordinates and the solution.

## Main result

* `SeibergWitten.MovingPath.exists_chart_bounds`
-/

open Complex EmbeddedContact Filter Manifold FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

/-- **Two complex lines** span the tangent space: on them the anti-self-dual part is smaller than
the self-dual part. -/
theorem norm_sum_add_le {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {F : ℂ × ℂ →L[ℝ] ℍ[ℝ]}
    {T : ℂ × ℂ →L[ℝ] ℂ × ℂ} {K : ℝ} (hK : 0 < K) (hF : ∀ x, ‖F x‖ ≤ K * ‖x‖)
    (hF' : ∀ x, ‖x‖ ≤ K * ‖F x‖) (hT : ∀ x, ‖T x - I • x‖ ≤ ‖x‖ / 8)
    (hFT : ∀ x, F (T x) = imQ v * F x) :
    ‖star (F (1, 0)) * F (T (1, 0)) + star (F (0, 1)) * F (T (0, 1))‖ + (2 * K ^ 6)⁻¹ ≤
      ‖F (1, 0)‖ ^ 2 + ‖F (0, 1)‖ ^ 2 := by
  have h1 := sq_add_sq_sub hv (F (1, 0)) (F (0, 1))
  have h2 := (norm_sq_eq_add_commutator hv (F (1, 0) * star (F (0, 1)))).1
  rw [hFT, hFT]
  set a := (F (1, 0) * star (F (0, 1))).re
  set b := ⟪F (1, 0) * star (F (0, 1)), imQ v⟫
  set y : ℂ × ℂ := ‖F (0, 1)‖ ^ 2 • (1, 0) - a • (0, 1) - b • T (0, 1) with hy
  have h3 : F y = (F (1, 0) * star (F (0, 1)) - (a : ℍ[ℝ]) - b • imQ v) * F (0, 1) := by
    simp only [hy, map_sub, map_smul, hFT, sub_mul, mul_assoc, Quaternion.star_mul_self,
      Quaternion.normSq_eq_norm_mul_self, Quaternion.mul_coe_eq_smul, Quaternion.coe_mul_eq_smul,
      smul_mul_assoc, sq]
  set W := F (1, 0) * star (F (0, 1)) - (a : ℍ[ℝ]) - b • imQ v
  have e0 : ‖((1, 0) : ℂ × ℂ)‖ = 1 ∧ ‖((0, 1) : ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
  have h4 : 7 * ‖F (0, 1)‖ ^ 2 ≤ 8 * ‖y‖ := by
    have h5 := hT (0, 1)
    rw [e0.2] at h5
    have h6 : ‖(T (0, 1)).1‖ ≤ 1 / 8 := by simpa using (norm_fst_le _).trans h5
    have h7 : |(T (0, 1)).2.im - 1| ≤ 1 / 8 := by
      simpa using (abs_im_le_norm _).trans ((norm_snd_le _).trans h5)
    have h8 : ‖F (0, 1)‖ ^ 2 ≤ ‖y‖ + |b| * (1 / 8) := by
      calc ‖F (0, 1)‖ ^ 2 = ‖y.1 + b * (T (0, 1)).1‖ := by simp [hy]
        _ ≤ ‖y.1‖ + |b| * ‖(T (0, 1)).1‖ := (norm_add_le _ _).trans_eq (by simp)
        _ ≤ ‖y‖ + |b| * (1 / 8) := by
          gcongr
          exact norm_fst_le y
    have h9 : |b| * (7 / 8) ≤ ‖y‖ := by
      calc |b| * (7 / 8) ≤ |b| * |(T (0, 1)).2.im| := by
            gcongr
            exact le_abs.2 (.inl (by linarith [(abs_le.1 h7).1]))
        _ = |y.2.im| := by simp [hy, abs_mul]
        _ ≤ ‖y‖ := (abs_im_le_norm _).trans (norm_snd_le y)
    linarith
  have h5 : ‖y‖ ≤ K * (‖W‖ * ‖F (0, 1)‖) := by
    rw [← norm_mul, ← h3]
    exact hF' y
  have h6 := hF (1, 0)
  have h7 := hF (0, 1)
  have h8 := hF' (0, 1)
  rw [e0.1] at h6
  rw [e0.2] at h7 h8
  set N := ‖F (1, 0)‖ ^ 2 + ‖F (0, 1)‖ ^ 2
  set M := ‖star (F (1, 0)) * (imQ v * F (1, 0)) + star (F (0, 1)) * (imQ v * F (0, 1))‖
  have h9 : N ^ 2 - M ^ 2 = 4 * ‖W‖ ^ 2 := by linarith
  have h10 : N ≤ 2 * K ^ 2 := by
    have e1 := pow_le_pow_left₀ (norm_nonneg _) h6 2
    have e2 := pow_le_pow_left₀ (norm_nonneg _) h7 2
    linarith
  have h11 : 7 ≤ 8 * (K ^ 2 * ‖W‖) := by
    have e1 : 0 < ‖F (0, 1)‖ := by
      by_contra! e2
      nlinarith
    have e2 : 7 * ‖F (0, 1)‖ ≤ 8 * (K * ‖W‖) := by
      refine le_of_mul_le_mul_right ?_ e1
      linarith
    have e3 := mul_le_mul_of_nonneg_left e2 hK.le
    linarith
  have h12 : M ≤ N := (abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖W‖]) (by positivity)).2
  have h13 : 1 ≤ (N - M) * (2 * K ^ 6) := by
    have e1 : (N - M) * (N + M) ≤ (N - M) * (4 * K ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e2 := pow_le_pow_left₀ (by norm_num) h11 2
    have e3 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ K ^ 4)
    have e4 : K ^ 4 * ((N - M) * (N + M)) = 4 * (K ^ 4 * ‖W‖ ^ 2) := by
      linear_combination K ^ 4 * h9
    linarith
  linarith [(inv_le_iff_one_le_mul₀ (by positivity)).2 h13]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

section Chart

variable {v : ℝ → Y → Fin 3 → ℝ} {V : Set (ℂ × ℂ)} {Φ : ℂ × ℂ → ℝ × Y} {p : ℂ × ℂ}

/-- The differential of bounded coordinates is bounded. -/
theorem IsFieldChart.norm_boxQuaternion_apply_le {K : ℝ} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (h : IsFieldChart he v K V Φ J) (hp : p ∈ V) (x : ℂ × ℂ) :
    ‖boxQuaternion he Φ p x‖ ≤ K * ‖x‖ :=
  (boxQuaternion he Φ p).le_of_opNorm_le
    (by simpa using h.norm_iteratedFDeriv_le p hp 0 (by simp)) x

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A field is a unit field near a point. -/
theorem IsFieldAt.exists_isOpen {D : ℝ} {l : ℝ → Y → ℝ} (h : IsFieldAt e D l v (Φ p).1 (Φ p).2)
    (hV : IsOpen V) (hp : p ∈ V) (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V) :
    ∃ W ⊆ V, IsOpen W ∧ p ∈ W ∧ ∀ p ∈ W, v (Φ p).1 (Φ p).2 ⬝ᵥ v (Φ p).1 (Φ p).2 = 1 ∧
      0 < l (Φ p).1 (Φ p).2 := by
  have h1 := (hΦ.contMDiffAt (hV.mem_nhds hp)).continuousAt
  obtain ⟨W, h2, h3, h4⟩ := eventually_nhds_iff.1 ((hV.eventually_mem hp).and
    ((h1.eventually h.eventually_dotProduct_self).and (h1.eventually
      (h.smooth_length.continuous.continuousAt.eventually (lt_mem_nhds h.length_bounds.2.1)))))
  exact ⟨W, fun p hp => (h2 p hp).1, h3, h4, fun p hp => (h2 p hp).2⟩

end Chart

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- **The covariant derivative** of a solution in coordinates: it is nearly complex linear. -/
theorem exists_norm_covariantDeriv_le [CompactSpace Y] (D κ K : ℝ) : ∃ C, 0 ≤ C ∧ ∀ r, 1 ≤ r →
    ∀ l v z V Φ J q, IsOpen V → IsFieldChart he v K V Φ J → ContDiffOn ℝ ∞ q V →
    (∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) →
    ∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 → IsBoundedAt he u l v κ r z (Φ p).1 (Φ p).2 →
      ‖alphaField he u v z (Φ p).1 (Φ p).2‖ ^ 2 ≤ 2 * l (Φ p).1 (Φ p).2 →
      let w := fieldCoordinate he u l z Φ q
      let A := lineConnection he u (fun t => (z t).1) Φ q
      ∀ x, ‖covariantDeriv A w p x‖ ≤ C * √r * ‖x‖ ∧
        ‖covariantDeriv A w p (J p x) - I * covariantDeriv A w p x‖ ≤ C * ‖x‖ := by
  by_cases hK : 0 ≤ K
  swap
  · exact ⟨0, le_rfl, fun r _ l v z V Φ J q _ hΦ _ _ p hp => absurd
      ((norm_nonneg _).trans (hΦ.norm_iteratedFDeriv_le p hp 0 (by simp))) hK⟩
  obtain ⟨C, hC, h1⟩ := exists_norm_sum_smul_vacuumDeriv_le (he := he) hdir hn D κ
  refine ⟨C * K, by positivity, ?_⟩
  intro r hr l v z V Φ J q hV hΦ hq hq1 p hp hv hz hα w A x
  obtain ⟨W, hWV, hW, hpW, hv1⟩ := hv.exists_isOpen hV hp hΦ.contMDiffOn
  have h2 (x : ℂ × ℂ) : covariantDeriv A w p x = ∑ i, ⟪boxQuaternion he Φ p x, pathUnit i⟫ •
      vacuumDeriv he u l v z (q p) i (Φ p).1 (Φ p).2 := by
    rw [covariantDeriv_fieldCoordinate hn hdir (hΦ.contMDiffOn.mono hWV) (hq.mono hWV)
      hv.smooth_length (fun p hp => (hv1 p hp).2) hz.smooth hW hv.smooth_direction
      (fun p hp => (hv1 p hp).1) (fun p hp => hq1 p (hWV hp)) hpW x, sum_smul_vacuumDeriv]
    simp only [inner_boxQuaternion]
    rfl
  obtain ⟨h3, h4⟩ := h1 l v r z _ _ (q p) hr hv hz hα (hq1 p hp).1 (hq1 p hp).2
    (boxQuaternion he Φ p x)
  rw [← hΦ.boxQuaternion_apply p hp, ← h2, ← h2] at h4
  rw [← h2] at h3
  have h5 := hΦ.norm_boxQuaternion_apply_le hp x
  constructor
  · calc _ ≤ C * √r * (K * ‖x‖) := h3.trans (by gcongr)
      _ = _ := by ring
  · calc _ ≤ C * (K * ‖x‖) := h4.trans (by gcongr)
      _ = _ := by ring

include hdir hn in
/-- **Solutions in coordinates**: a solution is nearly holomorphic, its curvature is nearly negative
on complex lines, and at least a fixed part of `r (1 - |w|²)` on one of two lines. -/
theorem exists_chart_bounds [CompactSpace Y] [T2Space Y] (D κ K : ℝ) : ∃ C, 0 ≤ C ∧ ∀ r, C ≤ r →
    ∀ l v z V Φ J q, IsOpen V → IsFieldChart he v K V Φ J → ContDiffOn ℝ ∞ q V →
    (∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) →
    ∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 → IsBoundedAt he u l v κ r z (Φ p).1 (Φ p).2 →
      let w := fieldCoordinate he u l z Φ q
      let A := lineConnection he u (fun t => (z t).1) Φ q
      ‖w p‖ = ‖alphaField he u v z (Φ p).1 (Φ p).2‖ / √(l (Φ p).1 (Φ p).2) ∧ ‖w p‖ ≤ 2 ∧
      (∀ x, ‖covariantDeriv A w p x‖ ≤ C * √r * ‖x‖ ∧
        ‖covariantDeriv A w p (J p x) - I * covariantDeriv A w p x‖ ≤ C * ‖x‖) ∧
      (∀ x y, |connectionCurvature A p x y| ≤ C * (r * (1 - ‖w p‖ ^ 2 + C / r) +
          max 0 (excess he u l r z (Φ p).1 (Φ p).2)) * ‖x‖ * ‖y‖ ∧
        |connectionCurvature A p (J p x) (J p y) - connectionCurvature A p x y| ≤
          C * √r * ‖x‖ * ‖y‖) ∧
      (∀ x, connectionCurvature A p x (J p x) ≤ C * √r * ‖x‖ ^ 2) ∧
      0 ≤ 1 - ‖w p‖ ^ 2 + C / r ∧ r * (1 - ‖w p‖ ^ 2) ≤ C * (C * √r -
        connectionCurvature A p (1, 0) (J p (1, 0)) -
          connectionCurvature A p (0, 1) (J p (0, 1))) := by
  by_cases hc : 1 ≤ D ∧ 0 ≤ κ ∧ 0 < K
  swap
  · refine ⟨0, le_rfl, fun r _ l v z V Φ J q _ hΦ _ _ p hp hv hz => absurd ⟨hv.length_bounds.1,
      hz.nonneg, ?_⟩ hc⟩
    refine pos_of_mul_pos_left (one_pos.trans_le ?_) (norm_nonneg (boxQuaternion he Φ p (1, 0)))
    simpa using hΦ.norm_le p hp (1, 0)
  obtain ⟨hD, hκ, hK⟩ := hc
  obtain ⟨S, hS1, hS⟩ := exists_point_bounds hn D κ
  obtain ⟨B, hB0, hB⟩ := exists_norm_covariantDeriv_le (he := he) hdir hn D κ K
  obtain ⟨Q, hQ0, hQ⟩ := exists_abs_connectionCurvature_sub_le (he := he) hdir hn
  set E := Q * (1 + D ^ 2) * K ^ 2 with hE
  set δ := (2 * K ^ 6)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hE0 : 0 ≤ E := by positivity
  obtain ⟨C, hC⟩ : ∃ C, C = S + B + 5 * E + (2 * (D * S) + S + D + 1) * K ^ 2 + δ * D * S +
    4 * D / δ := ⟨_, rfl⟩
  have c1 : 0 ≤ (2 * (D * S) + S + D + 1) * K ^ 2 := by positivity
  have c2 : 0 ≤ δ * D * S := by positivity
  have c3 : 0 < 4 * D / δ := by positivity
  refine ⟨C, by linarith, ?_⟩
  intro r hr l v z V Φ J q hV hΦ hq hq1 p hp hv hz w A
  have hr1 : 1 ≤ r := by linarith
  have hs1 : 1 ≤ √r := Real.one_le_sqrt.2 hr1
  obtain ⟨-, hl, hlD⟩ := hv.length_bounds
  obtain ⟨W, hWV, hW, hpW, hv1⟩ := hv.exists_isOpen hV hp hΦ.contMDiffOn
  have hF := hΦ.norm_boxQuaternion_apply_le hp
  have hJ (x : ℂ × ℂ) : ‖J p x‖ ≤ 2 * ‖x‖ := by
    have e1 := hΦ.isNearlyStandard.norm_sub_smul_le p hp x
    have e2 := norm_le_norm_sub_add (J p x) (I • x)
    rw [norm_smul, norm_I, one_mul] at e2
    linarith [norm_nonneg x]
  obtain ⟨P, hP⟩ : ∃ P : ℍ[ℝ], P = imQ fun k => deriv (fun s => (z s).1 (Φ p).2 k) (Φ p).1 +
    MonopoleFloer.starCurvature he u (z (Φ p).1).1 (Φ p).2 k := ⟨_, rfl⟩
  have hform (x y : ℂ × ℂ) : |connectionCurvature A p x y -
      (⟪P, boxQuaternion he Φ p y * star (boxQuaternion he Φ p x)⟫ +
        ⟪imQ (antiSelfDual he u (fun t => (z t).1) (Φ p).1 (Φ p).2),
          star (boxQuaternion he Φ p x) * boxQuaternion he Φ p y⟫) / 4| ≤ E * ‖x‖ * ‖y‖ := by
    rw [hP]
    refine (hQ (fun t => (z t).1) v W Φ q hz.smooth.1 hv.smooth_direction hW
      (hΦ.contMDiffOn.mono hWV) (hq.mono hWV)
      (fun p hp => ⟨(hq1 p (hWV hp)).1, (hv1 p hp).1, (hq1 p (hWV hp)).2⟩) p hpW x y).trans ?_
    have h1 : derivSize e 1 v (Φ p).1 (Φ p).2 ≤ D :=
      (derivSize_mono (by simp) v _ _).trans hv.derivSize_direction_le
    calc _ ≤ Q * (1 + D ^ 2) * (K * ‖x‖) * (K * ‖y‖) := by
          gcongr
          exacts [derivSize_nonneg _ _ _ _, hF x, hF y]
      _ = E * ‖x‖ * ‖y‖ := by ring
  have hw : ‖w p‖ = ‖alphaField he u v z (Φ p).1 (Φ p).2‖ / √(l (Φ p).1 (Φ p).2) :=
    norm_fieldCoordinate hn (hv1 p hpW).1 (hq1 p hp).1 (hq1 p hp).2
  have hw2 : ‖w p‖ ^ 2 = ‖alphaField he u v z (Φ p).1 (Φ p).2‖ ^ 2 / l (Φ p).1 (Φ p).2 := by
    rw [hw, div_pow, Real.sq_sqrt hl.le]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hS r (by linarith) l v z _ _ hv hz P _ hP rfl
  have b1 := hB r hr1 l v z V Φ J q hV hΦ hq hq1 p hp hv hz a1
  rw [← hw2] at a2 a3 a5 a6 a7
  set X := r * (l (Φ p).1 (Φ p).2 * (1 - ‖w p‖ ^ 2)) with hX
  set M := ‖imQ (antiSelfDual he u (fun t => (z t).1) (Φ p).1 (Φ p).2)‖
  have b2 : M ≤ D * (r * (1 - ‖w p‖ ^ 2) + S) + max 0 (excess he u l r z (Φ p).1 (Φ p).2) := by
    have e1 := mul_le_mul_of_nonneg_right hlD (by linarith : 0 ≤ r * (1 - ‖w p‖ ^ 2) + S)
    have e2 : 0 ≤ l (Φ p).1 (Φ p).2 * S := by positivity
    linarith [le_max_right 0 (excess he u l r z (Φ p).1 (Φ p).2)]
  have b3 : r * (1 - ‖w p‖ ^ 2 + C / r) = r * (1 - ‖w p‖ ^ 2) + C := by field_simp
  have b4 : r * (1 - ‖w p‖ ^ 2) + S ≤ D * X + D * (D * S) := by
    have e1 := mul_le_mul_of_nonneg_right hv.one_le (by linarith : 0 ≤ r * (1 - ‖w p‖ ^ 2) + S)
    have e2 : D * (l (Φ p).1 (Φ p).2 * S) ≤ D * (D * S) := by gcongr
    linarith
  have b5 : 0 ≤ X + D * S := by
    refine nonneg_of_mul_nonneg_right ?_ (by linarith : 0 < D)
    linarith
  refine ⟨hw, ?_, fun x => ⟨(b1 x).1.trans ?_, (b1 x).2.trans ?_⟩, fun x y =>
    ⟨(abs_form_le hform hF x y).trans ?_, (abs_form_sub_le (hv1 p hpW).1 hform hF hE0
      (hΦ.boxQuaternion_apply p hp) hJ a4 x y).trans ?_⟩, fun x =>
        (form_le (hv1 p hpW).1 hform hF hE0 (hΦ.boxQuaternion_apply p hp) hJ (k := S * √r)
          (by positivity) (by linarith) x).trans ?_, ?_, ?_⟩
  · refine (abs_le_of_sq_le_sq' ?_ zero_le_two).2
    rw [hw2, div_le_iff₀ hl]
    linarith
  · gcongr
    linarith
  · gcongr
    linarith
  · rw [b3]
    gcongr
    set Z := r * (1 - ‖w p‖ ^ 2) + S with hZ
    set m := max 0 (excess he u l r z (Φ p).1 (Φ p).2)
    have hm : 0 ≤ m := le_max_left _ _
    have e1 : (‖P‖ + M) * K ^ 2 ≤ (S * Z + (D * Z + m)) * K ^ 2 := by gcongr
    have e2 : E * 1 ≤ E * Z := by gcongr
    have e3 : (E + (S + D) * K ^ 2) * Z ≤ C * Z := by
      gcongr
      have : 0 ≤ (2 * (D * S) + 1) * K ^ 2 := by positivity
      linarith
    have e4 : K ^ 2 * m ≤ C * m := by
      gcongr
      have : 0 ≤ (2 * (D * S) + S + D) * K ^ 2 := by positivity
      linarith
    have e5 : C * (Z + m) ≤ C * (r * (1 - ‖w p‖ ^ 2) + C + m) := by
      gcongr
      · linarith
      · linarith
    have e6 : 0 ≤ (S + D) * K ^ 2 * Z + K ^ 2 * m := by positivity
    linarith
  · gcongr
    have e1 : 5 * E * 1 ≤ 5 * E * √r := by gcongr
    have e2 : (S * K ^ 2 + 5 * E) * √r ≤ C * √r := by
      gcongr
      have : 0 ≤ (2 * (D * S) + D + 1) * K ^ 2 := by positivity
      linarith
    have e3 : 0 ≤ S * K ^ 2 * √r := by positivity
    linarith
  · gcongr
    have e1 : 2 * E * 1 ≤ 2 * E * √r := by gcongr
    have e2 : (S * K ^ 2 + 5 * E) * √r ≤ C * √r := by
      gcongr
      have : 0 ≤ (2 * (D * S) + D + 1) * K ^ 2 := by positivity
      linarith
    have e3 : 0 ≤ (S * K ^ 2 + 3 * E) * √r := by positivity
    linarith
  · refine (mul_nonneg_iff_of_pos_left (by linarith : 0 < r)).1 ?_
    rw [b3]
    linarith
  · have h5 := le_neg_form hform hF hE0 (hΦ.boxQuaternion_apply p hp) hJ (norm_sum_add_le
      (hv1 p hpW).1 hK hF (hΦ.norm_le p hp) (hΦ.isNearlyStandard.norm_sub_smul_le p hp)
        (hΦ.boxQuaternion_apply p hp)) hδ0.le (k := S * √r) (S := D * S) (X := X) (by positivity)
        (by positivity) (a5.trans (by linarith [(by positivity : 0 ≤ D * S)])) (by linarith)
        (by linarith)
    set R := connectionCurvature A p (1, 0) (J p (1, 0))
    set R' := connectionCurvature A p (0, 1) (J p (0, 1))
    have e1 : (K ^ 2 * (2 * (D * S) + S) + 4 * E + δ * D * S) * √r ≤ C * √r := by
      gcongr
      have : 0 ≤ (D + 1) * K ^ 2 := by positivity
      linarith
    have e2 : (K ^ 2 * (D * S) + 4 * E + δ * D * S) * 1 ≤
        (K ^ 2 * (D * S) + 4 * E + δ * D * S) * √r := by gcongr
    have e3 : 0 ≤ K ^ 2 * (D * S + S / 2) * √r := by positivity
    have e4 : δ / 4 * (X + D * S) ≤ C * √r - R - R' := by linarith
    have e5 : 0 ≤ C * √r - R - R' := le_trans (by positivity) e4
    calc r * (1 - ‖w p‖ ^ 2) ≤ D * (X + D * S) := by linarith
      _ = 4 * D / δ * (δ / 4 * (X + D * S)) := by field_simp
      _ ≤ 4 * D / δ * (C * √r - R - R') := by gcongr
      _ ≤ C * (C * √r - R - R') := by
        gcongr
        linarith

end SeibergWitten.MovingPath
