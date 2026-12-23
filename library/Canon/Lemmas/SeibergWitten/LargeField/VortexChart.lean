/-
Solutions of the Seiberg-Witten equations in charts are nearly holomorphic sections.
-/
import Canon.Lemmas.SeibergWitten.LargeField.BoxFunction
import Canon.Lemmas.SeibergWitten.LargeField.Decay
import Canon.Lemmas.SeibergWitten.LargeField.GradientBounds
import Canon.Lemmas.SeibergWitten.LargeField.LineCurvatureBounds

/-!
# Solutions in charts

Let `(a, φ)` be a solution with the perturbation `r v - b` for large `r`. The part `α` of its spinor
is a section of a complex line bundle. In coordinates of `ℝ × Y` it is a complex function. If the
solution and its curvature have the expected size, then the function is nearly holomorphic and has
length one away from its zeros. It is enough to know this in the coordinates.

## Main definition

* `SeibergWitten.LargeField.IsBoundedPathAt`: solutions of the expected size near a point.

## Main results

* `SeibergWitten.LargeField.exists_isVortexSection_of_isBoundedPathAt`: solutions in charts.
* `SeibergWitten.LargeField.exists_isVortexSection`: solutions on the whole manifold.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion RealInnerProductSpace
open Set Metric Manifold FurtherProofs.MonopoleKnot EmbeddedContact

noncomputable section

namespace SeibergWitten.LargeField

open VortexSurface (leftMul)

/-- The Hermitian product with a unit spinor is bounded. -/
theorem norm_spinorInner_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (ψ : ℍ[ℝ]) {q : ℍ[ℝ]} (hq : ‖q‖ = 1) :
    ‖spinorInner n ψ q‖ ≤ 2 * ‖ψ‖ := by
  have h1 := abs_real_inner_le_norm ψ q
  have h2 := abs_real_inner_le_norm (ψ * imQ n) q
  rw [norm_mul, norm_imQ hn, hq] at h2
  rw [hq] at h1
  rw [spinorInner_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  linarith

/-- The Hermitian product is complex linear. -/
theorem spinorInner_sub_I_mul {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (ψ χ q : ℍ[ℝ]) :
    spinorInner n ψ q - Complex.I * spinorInner n χ q = spinorInner n (ψ + χ * imQ n) q := by
  have h : χ * imQ n * imQ n = -χ := by
    rw [mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one]
  simp only [spinorInner_eq, add_mul, inner_add_left, h, inner_neg_left]
  apply Complex.ext
  · simp
  · simp
    ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}

variable (he u v b) in
/-- The path `z` is a solution near the time `t` and the point `y`. Its spinor, the derivatives of
its two parts and its anti-self-dual curvature have the expected size there, up to `κ`. -/
structure IsBoundedPathAt (κ r : ℝ) (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) : Prop
    extends IsPathAt he u v b r z t y where
  norm_sq_le : ‖(z t).2 y‖ ^ 2 ≤ 1 + κ / r
  norm_sq_betaPath_le : r * ‖betaPath he u v z t y‖ ^ 2 ≤ κ
  gradientNorm_alphaPath_le :
    gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y ≤ κ * √r
  gradientNorm_betaPath_le : gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y ≤ κ
  norm_antiSelfDual_le : ‖imQ (antiSelfDual he u (fun t => (z t).1) t y)‖ ≤
    r * (1 - ‖alphaPath he u v z t y‖ ^ 2) + κ * √r

/-- A field with length one in a box has length one near its points. -/
theorem eventually_dotProduct_self {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {Φ : ℂ × ℂ → ℝ × Y}
    {V : Set (ℂ × ℂ)} (hΦ : IsBox (leftMul he v) V Φ J) (hV : IsOpen V)
    (hv1 : ∀ p ∈ V, v (Φ p).2 ⬝ᵥ v (Φ p).2 = 1) {p : ℂ × ℂ} (hp : p ∈ V) :
    ∀ᶠ y in 𝓝 (Φ p).2, v y ⬝ᵥ v y = 1 := by
  have h1 : ∀ᶠ x in 𝓝 (Φ p), v x.2 ⬝ᵥ v x.2 = 1 := by
    rw [← hΦ.map_nhds hV hp]
    exact Filter.eventually_map.2 (Filter.eventually_of_mem (hV.mem_nhds hp) hv1)
  exact (Continuous.prodMk_right (Φ p).1).continuousAt.eventually h1

variable [CompactSpace Y] (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)

section Local

variable {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {q : ℂ × ℂ → ℍ[ℝ]}
  {U V : Set (ℂ × ℂ)} (hUc : IsCompact (closure U)) (hUV : closure U ⊆ V) (hV : IsOpen V)
  (hΦ : IsBox (leftMul he v) V Φ J) (hv1 : ∀ p ∈ V, v (Φ p).2 ⬝ᵥ v (Φ p).2 = 1)
  (hq : ContDiffOn ℝ ∞ q V)
  (hq1 : ∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2))
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {κ : ℝ} (hκ : 0 ≤ κ)

include hdir hn hv hUc hUV hV hΦ hv1 hq hq1 hκ in
/-- **The covariant derivative** of a solution in coordinates: it is nearly complex linear. -/
theorem exists_covariantDeriv_le : ∃ K, 0 ≤ K ∧ ∀ r z A w,
    A = lineConnection he u (fun t => (z t).1) Φ q → w = lineCoordinate he u v z Φ q →
    ∀ p ∈ U, IsBoundedPathAt he u v b κ r z (Φ p).1 (Φ p).2 →
      ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ≤ 2 → ∀ x,
      ‖covariantDeriv A w p x‖ ≤ K * √r * ‖x‖ ∧
        ‖covariantDeriv A w p (J p x) - Complex.I * covariantDeriv A w p x‖ ≤ K * ‖x‖ := by
  obtain ⟨C, hC, h2⟩ := exists_norm_sum_inner_smul_covariantPath_le (he := he) (b := b) hdir hn hv
  obtain ⟨c, hc, h3⟩ := exists_norm_boxComponent_le (he := he) hUc hUV hV hΦ.contMDiffOn
  obtain ⟨d, h4⟩ := hUc.exists_bound_of_continuousOn (f := boxQuaternion he Φ)
    ((continuousOn_boxQuaternion hV hΦ.contMDiffOn).mono hUV)
  refine ⟨8 * c * κ + 2 * (C * |d| * (κ + 2)), by positivity,
    fun r z A w hA hw p hp hz hα x => ?_⟩
  have hp' := subset_closure hp
  have hpV := hUV hp'
  have hVp := hV.mem_nhds hpV
  have k4 (x : ℂ × ℂ) : covariantDeriv A w p x = spinorInner (direction he u (Φ p).2)
      (∑ i, boxComponent he Φ p i x •
        covariantPath he u (fun t => (z t).1) i (alphaPath he u v z) (Φ p).1 (Φ p).2) (q p) := by
    rw [hA, hw]
    exact covariantDeriv_spinorInner hdir hn (isSmoothFunctionFamily_alphaPath hdir hv hz.smooth)
      (imQ_mul_alphaPart (hv1 p hpV) (hn _))
      ((hΦ.contMDiffOn.contMDiffAt hVp).mdifferentiableAt (by simp))
      ((hq.contDiffAt hVp).differentiableAt (by simp))
      (Filter.eventually_of_mem hVp fun p hp => (hq1 p hp).1) (hq1 p hpV).2 x
  constructor
  · rw [k4]
    refine (norm_spinorInner_le (hn _) _ (hq1 p hpV).1).trans ?_
    have k5 (i : Option (Fin 3)) : ‖boxComponent he Φ p i x •
        covariantPath he u (fun t => (z t).1) i (alphaPath he u v z) (Φ p).1 (Φ p).2‖ ≤
          c * ‖x‖ * (κ * √r) := by
      rw [norm_smul]
      exact mul_le_mul ((boxComponent he Φ p i).le_of_opNorm_le (h3 p hp' i) x)
        ((norm_covariantPath_le i _ _).trans hz.gradientNorm_alphaPath_le) (norm_nonneg _)
        (by positivity)
    have k6 := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => k5 i)
    have k7 : 0 ≤ 2 * (C * |d| * (κ + 2)) * √r * ‖x‖ := by positivity
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at k6
    push_cast at k6
    linarith
  · rw [k4, k4, spinorInner_sub_I_mul (hn _)]
    refine (norm_spinorInner_le (hn _) _ (hq1 p hpV).1).trans ?_
    have k5 := h2 r z (Φ p).1 (Φ p).2 hz.toIsPathAt (eventually_dotProduct_self hΦ hV hv1 hpV)
      (boxQuaternion he Φ p x)
    rw [← boxQuaternion_apply hΦ hpV] at k5
    simp only [inner_boxQuaternion] at k5
    have k6 : ‖boxQuaternion he Φ p x‖ ≤ |d| * ‖x‖ :=
      (boxQuaternion he Φ p).le_of_opNorm_le ((h4 p hp').trans (le_abs_self d)) x
    have k7 := k5.trans (mul_le_mul (mul_le_mul_of_nonneg_left k6 hC)
      (add_le_add hz.gradientNorm_betaPath_le hα)
      (add_nonneg (gradientNorm_nonneg _ _) (norm_nonneg _)) (by positivity))
    have k8 : 0 ≤ 8 * c * κ * ‖x‖ := by positivity
    linarith

include hdir hn hv hb hUc hUV hV hΦ hv1 hκ in
/-- **Far from its zeros** a solution is near the vacuum. -/
theorem exists_norm_sq_alphaPath_lt [T2Space Y] :
    ∃ K, ∀ r, K ≤ r → ∀ z p, closedBall p (K / √r) ⊆ U →
    (∀ p ∈ U, IsBoundedPathAt he u v b κ r z (Φ p).1 (Φ p).2) →
    ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 < 3 / 4 →
      ∃ q ∈ closedBall p (K / √r), ‖alphaPath he u v z (Φ q).1 (Φ q).2‖ ^ 2 < 1 / 2 := by
  obtain ⟨c, hc, h1⟩ := exists_barrier he hΦ hV hUc hUV
  obtain ⟨l, hl, h2⟩ :=
    exists_one_sub_norm_sq_alphaPath_le_of_isCompact (he := he) hdir hn hv hb hκ
  have hM0 : 0 < 80 * l / c := by positivity
  set M := 1 + 80 * l / c with hM
  have hM1 : 1 ≤ M := by linarith
  refine ⟨M ^ 2 + 16 * l, fun r hr z p hp hz hα => ?_⟩
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hr1 : 1 ≤ r := by linarith
  have hs0 : 0 < √r := Real.sqrt_pos.2 (by linarith)
  have hMr : M ≤ √r := Real.le_sqrt_of_sq_le (by linarith)
  by_contra! hq
  have hsK : closedBall p (M / √r) ⊆ closedBall p ((M ^ 2 + 16 * l) / √r) :=
    closedBall_subset_closedBall (by gcongr; linarith)
  have hU : closedBall p (M / √r) ⊆ U := hsK.trans hp
  obtain ⟨h, k1, k2, k3, k4, k5⟩ := h1 p (M / √r) (by positivity) ((div_le_one hs0).2 hMr) hU
  have hUV' := hU.trans (subset_closure.trans hUV)
  have k6 := h2 r (by linarith) z (hz p (hU (mem_closedBall_self (by positivity)))).smooth h k1 k2
    (fun t y => le_trans (neg_le_neg ?_) (k3 t y)) (Φ '' closedBall p (M / √r))
    ((isCompact_closedBall _ _).image_of_continuousOn (hΦ.contMDiffOn.continuousOn.mono hUV'))
    k5 ?_ (Φ p).1 (Φ p).2 (by rw [k4]; positivity)
  · rw [k4] at k6
    have k7 : √r * (c * (M / √r)) / 5 = c / 5 + 16 * l := by
      rw [hM]
      field_simp
      ring
    have k8 : l * Real.exp (-(c / 5 + 16 * l)) ≤ 1 / 16 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (c / 5 + 16 * l)]
    have k9 : l / r ≤ 1 / 16 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    rw [k7] at k6
    linarith
  · rw [one_div_div]
    exact div_le_self hs0.le hM1
  · rintro t y ⟨x, hx, hxe⟩
    obtain rfl : (Φ x).1 = t := congrArg Prod.fst hxe
    obtain rfl : (Φ x).2 = y := congrArg Prod.snd hxe
    have hzx := hz x (hU hx)
    exact ⟨hzx.toIsPathAt, eventually_dotProduct_self hΦ hV hv1 (hUV' hx), hzx.norm_sq_le,
      hq x (hsK hx)⟩

include hdir hn hv hb hUc hUV hV hΦ hv1 hq hq1 hκ in
/-- **Solutions in charts**: the first part of a solution is a vortex section. The constant does not
depend on the solution. -/
theorem exists_isVortexSection_of_isBoundedPathAt [T2Space Y] {C : ℝ}
    (hJ : IsNearlyStandard J C U) : ∃ K, κ ≤ K ∧ ∀ r, K ≤ r → ∀ z, MonopoleFloer.IsSmoothFamily z →
      (∀ p ∈ U, IsBoundedPathAt he u v b κ r z (Φ p).1 (Φ p).2) →
      IsVortexSection J K r U (lineCoordinate he u v z Φ q)
        (lineConnection he u (fun t => (z t).1) Φ q) := by
  obtain ⟨K₂, hK₂, h2⟩ :=
    exists_covariantDeriv_le (b := b) hdir hn hv hUc hUV hV hΦ hv1 hq hq1 hκ
  obtain ⟨K₃, h3⟩ := exists_norm_sq_alphaPath_lt hdir hn hv hUc hUV hV hΦ hv1 hb hκ
  obtain ⟨K₄, h4⟩ := exists_connectionCurvature_le hdir hn hb hUc hUV hV hΦ hv1 hJ hq
    (fun p hp => (hq1 p hp).1) hκ
  have a3 := abs_nonneg K₃
  have a4 := abs_nonneg K₄
  refine ⟨2 + κ + K₂ + |K₃| + |K₄|, by linarith, fun r hr z hzs hz => ?_⟩
  have b3 := le_abs_self K₃
  have b4 := le_abs_self K₄
  set K := 2 + κ + K₂ + |K₃| + |K₄|
  have hVp (p : ℂ × ℂ) (hp : p ∈ U) := hUV (subset_closure hp)
  have hw (p : ℂ × ℂ) (hp : p ∈ V) :
      ‖lineCoordinate he u v z Φ q p‖ = ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ := by
    rw [lineCoordinate, spinorInner_eq_spinorQuotient]
    exact norm_spinorQuotient (hn _) (hq1 p hp).2 (imQ_mul_alphaPart (hv1 p hp) (hn _))
      (hq1 p hp).1
  have hα (p : ℂ × ℂ) (hp : p ∈ U) : ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ≤ 2 := by
    have e1 := (hz p hp).norm_sq_le
    have e2 : κ / r ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    rw [norm_sq_eq (hv1 p (hVp p hp)) (hn _)] at e1
    change ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 + _ ≤ _ at e1
    nlinarith [sq_nonneg ‖betaPart (v (Φ p).2) (direction he u (Φ p).2) ((z (Φ p).1).2 (Φ p).2)‖,
      norm_nonneg (alphaPath he u v z (Φ p).1 (Φ p).2)]
  have h5 (p : ℂ × ℂ) (hp : p ∈ U) := h4 r (by linarith) z _ rfl p hp (hz p hp).toIsPathAt
    (hz p hp).norm_sq_le (hz p hp).norm_sq_betaPath_le (hz p hp).norm_antiSelfDual_le
  have h6 (p : ℂ × ℂ) (hp : p ∈ U) := h2 r z _ _ rfl rfl p hp (hz p hp) (hα p hp)
  exact {
    contDiffOn := (contDiffOn_lineCoordinate hdir hΦ.contMDiffOn hq hv hzs).mono hVp
    contDiffOn_form := (contDiffOn_lineConnection (a := fun t => (z t).1) hdir hV hΦ.contMDiffOn hq
      hzs.1).mono hVp
    norm_le := fun p hp => (hw p (hVp p hp)).trans_le (hα p hp)
    norm_covariantDeriv_le := fun p hp x => (h6 p hp x).1.trans (by gcongr; linarith)
    norm_sub_le := fun p hp x => (h6 p hp x).2.trans (by gcongr; linarith)
    abs_curvature_le := fun p hp x y => ((h5 p hp).1 x y).trans (by gcongr <;> linarith)
    curvature_le := fun p hp x => ((h5 p hp).2.1 x).trans (by gcongr; linarith)
    abs_curvature_sub_le := fun p hp x y => ((h5 p hp).2.2.1 x y).trans (by gcongr; linarith)
    le_neg_curvature := fun p hp => by
      obtain ⟨-, -, -, h7, h8⟩ := h5 p hp
      have h9 : K₄ * √r ≤ K * √r := by gcongr; linarith
      rw [hw p (hVp p hp)]
      exact h8.trans (mul_le_mul (by linarith) (by linarith) h7 (by linarith))
    exists_norm_sq_lt := fun p hp hwp => by
      have h7 : closedBall p (K₃ / √r) ⊆ closedBall p (K / √r) :=
        closedBall_subset_closedBall (by gcongr; linarith)
      have hpU : p ∈ U := hp (mem_closedBall_self (by positivity))
      rw [hw p (hVp p hpU)] at hwp
      obtain ⟨x, hx, hx1⟩ := h3 r (by linarith) z p (h7.trans hp) hz hwp
      refine ⟨x, h7 hx, ?_⟩
      rwa [hw x (hVp x (hp (h7 hx)))] }

end Local

variable (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb in
/-- **The bounds of the derivatives** of a solution. -/
theorem exists_gradientNorm_le [T2Space Y] (κ : ℝ) : ∃ K, 0 ≤ K ∧ ∀ r, K ≤ r → ∀ z B,
    IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
    (∀ t y, gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ≤ B) →
    (∀ t y k, |MonopoleFloer.starCurvature he u (z t).1 y k| ≤ κ * r) → ∀ t y,
      ‖alphaPath he u v z t y‖ ≤ 2 ∧
      gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) t y ≤ K * √r ∧
      gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y ≤ K := by
  have hE : IsFrameFamily fun _ : ℝ => e := isFrameFamily_const he
  have hv' : IsSmoothFunctionFamily fun _ : ℝ => v := isSmoothFunctionFamily_const hv
  have hb' : IsSmoothFunctionFamily fun _ : ℝ => b := isSmoothFunctionFamily_const hb
  obtain ⟨k, hk, h1⟩ := exists_norm_sq_spinor_le hdir hn hv hv1 hb
  obtain ⟨l, hl, h2⟩ := exists_gradientNorm_sq_spinor_le (he := fun _ => he) (u := fun _ => u) hE
    (fun _ => hdir) (fun _ => hn) isCompact_singleton hv' (fun _ => hv1) hb' (abs_nonneg κ)
  obtain ⟨m, hm, h3⟩ := exists_gradientNorm_parts_le (he := fun _ => he) (u := fun _ => u) hE
    (fun _ => hdir) (fun _ => hn) isCompact_singleton hv' (fun _ => hv1)
  obtain ⟨n, hn', h4⟩ := exists_gradientNorm_betaPath_le (he := fun _ => he) (u := fun _ => u) hE
    (fun _ => hdir) (fun _ => hn) isCompact_singleton hv' (fun _ => hv1) hb' (abs_nonneg κ)
  refine ⟨1 + k + 2 * l + 2 * m + n, by positivity, fun r hr z B hz hB hB' hF t y => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hs1 : 1 ≤ √r := Real.one_le_sqrt.2 hr1
  have hF' (t : ℝ) (y : Y) (k : Fin 3) :
      |MonopoleFloer.starCurvature he u (z t).1 y k| ≤ |κ| * r := (hF t y k).trans (by
    gcongr
    exact le_abs_self κ)
  have k1 := h1 r (by linarith) z B hz hB t y
  have k2 := h2 0 rfl r (by linarith) z B hz hB hB' hF' t y
  have k3 := (h3 0 rfl z hz.smooth t y).1
  have k4 := h4 0 rfl r (by linarith) z B hz hB hB' hF' t y
  have k5 := norm_sq_spinor_eq (he := he) (u := u) (z := z) hn hv1 t y
  have k6 : k / r ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have k7 : l / r ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  set g := gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y
  have hφ : ‖(z t).2 y‖ ≤ 2 := by nlinarith [norm_nonneg ((z t).2 y)]
  have hg : g ≤ (1 + 2 * l) * √r := by
    have k8 : g ^ 2 ≤ 2 * l * r := by
      rw [div_le_iff₀ (by linarith)] at k2
      refine k2.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
      rw [mul_comm 2]
      gcongr
      linarith [sq_nonneg ‖alphaPath he u v z t y‖]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    refine k8.trans ?_
    gcongr
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [norm_nonneg (alphaPath he u v z t y), sq_nonneg ‖betaPath he u v z t y‖]
  · have k8 : m * ‖(z t).2 y‖ ≤ m * 2 * √r := by
      calc m * ‖(z t).2 y‖ ≤ m * 2 := by gcongr
        _ ≤ m * 2 * √r := le_mul_of_one_le_right (by positivity) hs1
    have k9 : 0 ≤ (k + n) * √r := by positivity
    linarith
  · nlinarith [sq_nonneg (gradientNorm he u (fun t => (z t).1) (betaPath he u v z) t y - 1)]

include hdir hn hv hv1 hb in
/-- **Solutions in charts**: the first part of a solution on the whole manifold is a vortex section
if its curvature has the expected size. -/
theorem exists_isVortexSection [T2Space Y] {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {q : ℂ × ℂ → ℍ[ℝ]} {U V : Set (ℂ × ℂ)} (hUc : IsCompact (closure U)) (hUV : closure U ⊆ V)
    (hV : IsOpen V) (hΦ : IsBox (leftMul he v) V Φ J) (hq : ContDiffOn ℝ ∞ q V)
    (hq1 : ∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) {C : ℝ}
    (hJ : IsNearlyStandard J C U) (κ : ℝ) :
    ∃ K, ∀ r, K ≤ r → ∀ z B, IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
      (∀ t y, gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ≤ B) →
      (∀ t y k, |MonopoleFloer.starCurvature he u (z t).1 y k| ≤ κ * r) →
      (∀ p ∈ U, ‖imQ (antiSelfDual he u (fun t => (z t).1) (Φ p).1 (Φ p).2)‖ ≤
        r * (1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2) + κ * √r) →
      IsVortexSection J K r U (lineCoordinate he u v z Φ q)
        (lineConnection he u (fun t => (z t).1) Φ q) := by
  obtain ⟨G, hG, h1⟩ := exists_gradientNorm_le hdir hn hv hv1 hb κ
  obtain ⟨k, hk, h2⟩ := exists_norm_sq_spinor_le hdir hn hv hv1 hb
  obtain ⟨l, hl, h3⟩ := exists_norm_sq_betaPath_le hdir hn hv hv1 hb
  obtain ⟨K, hK⟩ := exists_isVortexSection_of_isBoundedPathAt hdir hn hv hUc hUV hV hΦ
    (fun p _ => hv1 _) hq hq1 hb (κ := 1 + |κ| + G + k + 2 * l) (by positivity) hJ
  have hκ := le_abs_self κ
  have hκ0 := abs_nonneg κ
  refine ⟨K, fun r hr z B hz hB hB' hF hD => hK.2 r hr z hz.smooth fun p hp => ?_⟩
  have hr0 : 1 + |κ| + G + k + 2 * l ≤ r := hK.1.trans hr
  obtain ⟨-, a1, a2⟩ := h1 r (by linarith) z B hz hB hB' hF (Φ p).1 (Φ p).2
  exact {
    toIsPathAt := hz.isPathAt _ _
    norm_sq_le := (h2 r (by linarith) z B hz hB _ _).trans (by gcongr <;> linarith)
    norm_sq_betaPath_le := by
      refine (h3 r (by linarith) z B hz hB _ _).trans ?_
      have e1 : l / r ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      have e2 := sq_nonneg ‖alphaPath he u v z (Φ p).1 (Φ p).2‖
      nlinarith
    gradientNorm_alphaPath_le := a1.trans (by gcongr; linarith)
    gradientNorm_betaPath_le := a2.trans (by linarith)
    norm_antiSelfDual_le := (hD p hp).trans (by gcongr; linarith) }

end SeibergWitten.LargeField
