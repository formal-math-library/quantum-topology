/-
The trace of the curvature of a solution in coordinates.
-/
import Canon.Lemmas.SeibergWitten.LargeField.VortexChart
import Canon.Lemmas.SeibergWitten.LargeField.WindingCount
import Canon.Lemmas.SeibergWitten.VortexPosition.Basic

/-!
# The trace of the curvature of a solution

The self-dual part of the curvature of a solution of the Seiberg-Witten equations is given by the
spinor. In coordinates its component along the almost complex structure is the trace of the
curvature over two orthogonal complex lines, so the trace obeys the vortex equation.

## Main result

* `SeibergWitten.VortexPosition.exists_hasVortexTrace`
-/

open Complex EmbeddedContact Filter Manifold Metric Set
open SeibergWitten.LargeField FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Quaternion Topology RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexPosition

open VortexSurface (leftMul)

section Algebra

variable {v : Fin 3 → ℝ} {ξ η : ℍ[ℝ]}

/-- On two orthogonal complex lines the anti-self-dual part has no trace. -/
theorem star_mul_add_star_mul_eq_zero (hv : v ⬝ᵥ v = 1) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1)
    (h1 : ⟪ξ, η⟫ = 0) (h2 : ⟪imQ v * ξ, η⟫ = 0) :
    star ξ * (imQ v * ξ) + star η * (imQ v * η) = 0 := by
  have h3 := sq_add_sq_sub hv ξ η
  have h4 := (norm_sq_eq_add_commutator hv (ξ * star η)).2
  have h5 : (ξ * star η).re = 0 := h1
  have h6 : ⟪ξ * star η, imQ v⟫ = 0 := by
    rw [← neg_eq_zero, ← h2]
    simp [Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  rw [norm_mul, norm_star, hξ, hη, h5, h6] at h4
  rw [hξ, hη] at h3
  have h7 : ‖star ξ * (imQ v * ξ) + star η * (imQ v * η)‖ ^ 2 = 0 := by linarith
  simpa using h7

theorem norm_mul_sub_mul_le (a b α β : ℍ[ℝ]) :
    ‖a * b - α * β‖ ≤ ‖a - α‖ * ‖b‖ + ‖α‖ * ‖b - β‖ := by
  rw [← norm_mul, ← norm_mul]
  refine (congrArg norm ?_).trans_le (norm_add_le _ _)
  noncomm_ring

/-- A two-form on two vectors that nearly span a complex line. -/
theorem abs_line_sub_le {P D : ℍ[ℝ]} {F : ℂ × ℂ →L[ℝ] ℍ[ℝ]} {w : ℂ × ℂ → ℂ × ℂ → ℝ} {E c δ : ℝ}
    (hw : ∀ x y, |w x y - (⟪P, F y * star (F x)⟫ + ⟪D, star (F x) * F y⟫) / 4| ≤ E * ‖x‖ * ‖y‖)
    (hE : 0 ≤ E) (hv : v ⬝ᵥ v = 1) (hξ : ‖ξ‖ = 1) {x y : ℂ × ℂ} (hx : ‖x‖ ≤ c ∧ ‖F x‖ ≤ c)
    (hy : ‖y‖ ≤ c ∧ ‖F y‖ ≤ c) (hδ : ‖F x - ξ‖ ≤ δ ∧ ‖F y - imQ v * ξ‖ ≤ δ) :
    |w x y - (⟪P, imQ v⟫ + ⟪D, star ξ * (imQ v * ξ)⟫) / 4| ≤
      E * c ^ 2 + (‖P‖ + ‖D‖) * ((c + 1) * δ) / 4 := by
  have hc : 0 ≤ c := (norm_nonneg _).trans hx.1
  have h1 := abs_le.1 (hw x y)
  have h2 : E * ‖x‖ * ‖y‖ ≤ E * c ^ 2 := by
    rw [mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hx.1 hy.1 (norm_nonneg _) hc) hE
  have h3 : ‖star (F x) - star ξ‖ ≤ δ := by
    rw [← star_sub, norm_star]
    exact hδ.1
  have h4 := (abs_real_inner_le_norm P (F y * star (F x) - imQ v * ξ * star ξ)).trans
    (mul_le_mul_of_nonneg_left ((norm_mul_sub_mul_le _ _ _ _).trans (add_le_add (mul_le_mul hδ.2
      ((norm_star _).trans_le hx.2) (norm_nonneg _) ((norm_nonneg _).trans h3))
        (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)))) (norm_nonneg P))
  have h5 := (abs_real_inner_le_norm D (star (F x) * F y - star ξ * (imQ v * ξ))).trans
    (mul_le_mul_of_nonneg_left ((norm_mul_sub_mul_le _ _ _ _).trans (add_le_add (mul_le_mul h3
      hy.2 (norm_nonneg _) ((norm_nonneg _).trans h3))
        (mul_le_mul_of_nonneg_left hδ.2 (norm_nonneg _)))) (norm_nonneg D))
  rw [inner_sub_right, inner_mul_mul_star, norm_mul, norm_imQ hv, hξ, abs_le] at h4
  rw [inner_sub_right, norm_star, hξ, abs_le] at h5
  rw [abs_le]
  constructor <;> linarith

/-- The trace of a two-form over two vectors that are nearly orthogonal complex lines. -/
theorem abs_trace_sub_le {P D : ℍ[ℝ]} {F : ℂ × ℂ →L[ℝ] ℍ[ℝ]} {w : ℂ × ℂ → ℂ × ℂ → ℝ} {E c δ : ℝ}
    (hw : ∀ x y, |w x y - (⟪P, F y * star (F x)⟫ + ⟪D, star (F x) * F y⟫) / 4| ≤ E * ‖x‖ * ‖y‖)
    (hE : 0 ≤ E) (hv : v ⬝ᵥ v = 1) {T : ℂ × ℂ →L[ℝ] ℂ × ℂ} {G : ℂ × ℂ →L[ℝ] ℍ[ℝ]}
    (hG : ∀ x, ‖G (T x)‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2)
    (hGT : ∀ x, G (T (I • x)) = imQ v * G (T x)) (hT : ∀ x, ‖x‖ ≤ 1 → ‖T x‖ ≤ c ∧ ‖F (T x)‖ ≤ c)
    (hδ : ∀ x, ‖x‖ ≤ 1 → ‖F (T x) - G (T x)‖ ≤ δ) :
    |w (T (1, 0)) (T (I, 0)) + w (T (0, 1)) (T (0, I)) - ⟪P, imQ v⟫ / 2| ≤
      2 * E * c ^ 2 + (‖P‖ + ‖D‖) * ((c + 1) * δ) / 2 := by
  have e1 : ‖((1, 0) : ℂ × ℂ)‖ ≤ 1 ∧ ‖((I, 0) : ℂ × ℂ)‖ ≤ 1 ∧ ‖((0, 1) : ℂ × ℂ)‖ ≤ 1 ∧
      ‖((0, I) : ℂ × ℂ)‖ ≤ 1 := by simp [Prod.norm_def]
  have e2 : G (T (I, 0)) = imQ v * G (T (1, 0)) ∧ G (T (0, I)) = imQ v * G (T (0, 1)) := by
    rw [← hGT, ← hGT]
    simp
  have h0 {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
      ‖G (T (a, 0))‖ = 1 ∧ ‖G (T (0, b))‖ = 1 ∧ ⟪G (T (a, 0)), G (T (0, b))⟫ = 0 := by
    have h1 := hG ((a, 0) + (0, b))
    have h2 := hG (a, 0)
    have h3 := hG (0, b)
    rw [map_add, map_add, norm_add_sq_real, h2, h3] at h1
    simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add, norm_zero, ha, hb] at h1 h2 h3
    refine ⟨(pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (h2.trans (by norm_num)),
      (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (h3.trans (by norm_num)), ?_⟩
    linarith
  obtain ⟨hξ, hη, h1⟩ := h0 norm_one norm_one
  have h2 := (h0 norm_I norm_one).2.2
  rw [e2.1] at h2
  have h3 := congrArg (inner ℝ D) (star_mul_add_star_mul_eq_zero hv hξ hη h1 h2)
  have h4 := abs_line_sub_le hw hE hv hξ (hT _ e1.1) (hT _ e1.2.1)
    ⟨hδ _ e1.1, e2.1 ▸ hδ _ e1.2.1⟩
  have h5 := abs_line_sub_le hw hE hv hη (hT _ e1.2.2.1) (hT _ e1.2.2.2)
    ⟨hδ _ e1.2.2.1, e2.2 ▸ hδ _ e1.2.2.2⟩
  rw [inner_add_right, inner_zero_right] at h3
  rw [abs_le] at h4 h5 ⊢
  constructor <;> linarith

end Algebra

/-- A smooth function on an open set is Lipschitz on compact subsets. -/
theorem exists_norm_sub_le_of_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M V : Set (ℂ × ℂ)} (hM : IsCompact M) (hMV : M ⊆ V) (hV : IsOpen V) {f : ℂ × ℂ → E}
    (hf : ContDiffOn ℝ ∞ f V) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ M, ∀ q ∈ M, ‖f q - f p‖ ≤ C * ‖q - p‖ := by
  obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := f) hM fun p hp => by
    obtain ⟨C, t, ht, hC⟩ := ((hf.contDiffAt (hV.mem_nhds (hMV hp))).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
  exact ⟨C, C.2, fun p hp q hq => hC.norm_sub_le hq hp⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}

section SelfDual

variable {r : ℝ} {z : ℝ → MonopoleFloer.Field Y} (hz : IsPath he u v b r z) (t : ℝ) (y : Y)

include hz

/-- The self-dual part of the curvature of a solution. -/
theorem selfDual_eq : (fun k => deriv (fun s => (z s).1 y k) t +
    MonopoleFloer.starCurvature he u (z t).1 y k) =
      r • (spinorVector (direction he u y) ((z t).2 y) - v y) + b y := by
  funext k
  rw [hz.deriv_form]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- The component of the self-dual part along `v`. -/
theorem inner_selfDual (hv : v y ⬝ᵥ v y = 1) : ⟪imQ fun k => deriv (fun s => (z s).1 y k) t +
    MonopoleFloer.starCurvature he u (z t).1 y k, imQ (v y)⟫ =
      r * (‖alphaPath he u v z t y‖ ^ 2 - ‖betaPath he u v z t y‖ ^ 2 - 1) + b y ⬝ᵥ v y := by
  rw [selfDual_eq hz, inner_imQ, alphaPath, betaPath, ← sum_spinorVector_mul]
  change _ ⬝ᵥ v y = r * (_ ⬝ᵥ v y - 1) + _
  rw [add_dotProduct, smul_dotProduct, sub_dotProduct, hv, smul_eq_mul]

/-- The length of the self-dual part. -/
theorem norm_selfDual_le (hr : 0 ≤ r) (hn : direction he u y ⬝ᵥ direction he u y = 1)
    (hv : v y ⬝ᵥ v y = 1) : ‖imQ fun k => deriv (fun s => (z s).1 y k) t +
      MonopoleFloer.starCurvature he u (z t).1 y k‖ ≤
        r * (‖(z t).2 y‖ ^ 2 + 1) + ‖imQ (b y)‖ := by
  rw [selfDual_eq hz]
  simp only [← imQCLM_apply]
  rw [map_add, map_smul, map_sub]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  rw [norm_smul, Real.norm_of_nonneg hr]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq ?_) hr
  rw [imQCLM_apply, imQCLM_apply, norm_imQ hv, imQ_spinorVector, norm_mul, norm_mul, norm_star,
    norm_imQ hn]
  ring

end SelfDual

variable {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {q : ℂ × ℂ → ℍ[ℝ]}
  {U V : Set (ℂ × ℂ)} (hUc : IsCompact (closure U)) (hUV : closure U ⊆ V) (hV : IsOpen V)
  (hΦ : IsBox (leftMul he v) V Φ J)

theorem contDiffOn_boxQuaternion (hV : IsOpen V) (hΦ : IsBox (leftMul he v) V Φ J) :
    ContDiffOn ℝ ∞ (boxQuaternion he Φ) V :=
  ContDiffOn.sum fun i _ => (contDiffOn_boxComponent he hV hΦ.contMDiffOn i).smulRight
    contDiffOn_const

include hUc hUV hV hΦ in
/-- The differential of the coordinates is bounded from below on compact sets. -/
private theorem exists_norm_le_boxQuaternion :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ closure U, ∀ x, ‖x‖ ≤ C * ‖boxQuaternion he Φ p x‖ := by
  obtain ⟨C, hC⟩ := hUc.exists_bound_of_continuousOn
    (f := fun p => (boxQuaternion he Φ p).inverse) fun p hp =>
      ((isInvertible_boxQuaternion he (hΦ.injective_boxDeriv p (hUV hp))).contDiffAt_map_inverse
        (n := 0)).continuousAt.comp_continuousWithinAt
          (((contDiffOn_boxQuaternion hV hΦ).continuousOn.mono hUV) p hp)
  refine ⟨|C|, abs_nonneg C, fun p hp x => ?_⟩
  conv_lhs => rw [← (isInvertible_boxQuaternion he
    (hΦ.injective_boxDeriv p (hUV hp))).inverse_apply_self x]
  exact ((boxQuaternion he Φ p).inverse).le_of_opNorm_le ((hC p hp).trans (le_abs_self C)) _

variable [CompactSpace Y] [T2Space Y] (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hq : ContDiffOn ℝ ∞ q V)
  (hq1 : ∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2))

include hUc hUV hV hΦ hdir hn hv hv1 hb hq hq1 in
/-- **The trace of the curvature of a solution** obeys the vortex equation. -/
theorem exists_hasVortexTrace {κ : ℝ} (hκ : 0 ≤ κ) : ∃ K, 0 ≤ K ∧ ∀ r, 1 ≤ r → ∀ z,
    IsPath he u v b r z → (∀ p ∈ U, ‖(z (Φ p).1).2 (Φ p).2‖ ^ 2 ≤ 2 ∧
      r * ‖betaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 ≤ κ ∧
      ‖imQ (antiSelfDual he u (fun t => (z t).1) (Φ p).1 (Φ p).2)‖ ≤ κ * r) →
    ∀ L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ, (∀ p ∈ U, ∀ x, L p (I • x) = J p (L p x) ∧
      ‖boxQuaternion he Φ p (L p x)‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) →
      HasVortexTrace L K r U (lineCoordinate he u v z Φ q)
        (lineConnection he u (fun t => (z t).1) Φ q) := by
  obtain ⟨E, hE, h1⟩ := exists_abs_connectionCurvature_sub_le hdir hn hUc hUV hV hΦ.contMDiffOn hq
    fun p hp => (hq1 p hp).1
  obtain ⟨C, hC, h2⟩ := exists_norm_le_boxQuaternion hUc hUV hV hΦ
  obtain ⟨c, hc⟩ := hUc.exists_bound_of_continuousOn
    ((contDiffOn_boxQuaternion hV hΦ).continuousOn.mono hUV)
  obtain ⟨l, hl, h3⟩ :=
    exists_norm_sub_le_of_isCompact hUc hUV hV (contDiffOn_boxQuaternion hV hΦ)
  obtain ⟨m, hm, h4⟩ := exists_norm_sub_le_of_isCompact hUc hUV hV (contDiffOn_comp_box
    (f := fun _ y => imQ (v y)) (LargeField.isSmoothFunctionFamily_const
      (imQCLM.contMDiff.comp hv)) hΦ.contMDiffOn)
  obtain ⟨β, hβ⟩ := isCompact_univ.exists_bound_of_continuousOn
    (imQCLM.continuous.comp hb.continuous).continuousOn
  set S := 2 * C * (1 + |c|)
  set B := 3 + |β|
  have hS : 0 ≤ S := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨2 * E * S ^ 2 + κ + |β| + (B + κ) * (S + 1) * l * C + B * m + |c| + 2 * C, by positivity,
    fun r hr z hz hzU L hL p hp => ?_⟩
  set K := 2 * E * S ^ 2 + κ + |β| + (B + κ) * (S + 1) * l * C + B * m + |c| + 2 * C
  have hr0 : 0 ≤ r := by linarith
  have hp' := subset_closure hp
  have e1 (x : ℂ × ℂ) : ‖x‖ ≤ ‖boxQuaternion he Φ p (L p x)‖ ∧
      ‖boxQuaternion he Φ p (L p x)‖ ≤ 2 * ‖x‖ := by
    have h5 := (hL p hp x).2
    have h6 := norm_fst_le x
    have h7 := norm_snd_le x
    constructor
    · refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [h5]
      rcases max_choice ‖x.1‖ ‖x.2‖ with h | h
      · rw [Prod.norm_def, h]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [Prod.norm_def, h]
        exact le_add_of_nonneg_left (sq_nonneg _)
    · refine le_of_sq_le_sq ?_ (by positivity)
      rw [h5, mul_pow]
      nlinarith [norm_nonneg x.1, norm_nonneg x.2, norm_nonneg x]
  have e2 (x : ℂ × ℂ) : ‖L p x‖ ≤ 2 * C * ‖x‖ := (h2 p hp' _).trans
    ((mul_le_mul_of_nonneg_left (e1 x).2 hC).trans_eq (by ring))
  have a1 : 0 ≤ 2 * E * S ^ 2 := by positivity
  have a2 : 0 ≤ (B + κ) * (S + 1) * l * C := by positivity
  have a3 : 0 ≤ B * m := by positivity
  have a4 := abs_nonneg c
  have a5 := abs_nonneg β
  refine ⟨fun x => ⟨(e1 x).1.trans (((boxQuaternion he Φ p).le_of_opNorm_le ((hc p hp').trans
    (le_abs_self c)) _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))),
    (e2 x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩, fun x hx => ?_⟩
  · simp only [K]
    linarith
  · simp only [K]
    linarith
  have hx' := subset_closure hx
  obtain ⟨b1, b2, b3⟩ := hzU x hx
  have e3 (y : ℂ × ℂ) (hy : ‖y‖ ≤ 1) : ‖L p y‖ ≤ 2 * C :=
    (e2 y).trans (mul_le_of_le_one_right (by positivity) hy)
  have e4 (y : ℂ × ℂ) (hy : ‖y‖ ≤ 1) : ‖L p y‖ ≤ S ∧ ‖boxQuaternion he Φ x (L p y)‖ ≤ S := by
    have h7 := ((boxQuaternion he Φ x).le_of_opNorm_le ((hc x hx').trans (le_abs_self c))
      (L p y)).trans (mul_le_mul_of_nonneg_left (e3 y hy) a4)
    have h8 : 0 ≤ 2 * C * |c| := by positivity
    simp only [S]
    constructor <;> linarith [e3 y hy]
  have h5 := abs_trace_sub_le (h1 (fun t => (z t).1) hz.smooth.1 x hx') hE (hv1 (Φ p).2)
    (fun y => (hL p hp y).2) (fun y => by
      rw [(hL p hp y).1, boxQuaternion_apply hΦ (hUV hp')]) e4 fun y hy =>
        ((boxQuaternion he Φ x - boxQuaternion he Φ p).le_of_opNorm_le (h3 p hp' x hx') _).trans
          (mul_le_mul_of_nonneg_left (e3 y hy) (by positivity))
  have h6 := norm_selfDual_le hz (Φ x).1 (Φ x).2 hr0 (hn _) (hv1 _)
  have h7 := inner_selfDual hz (Φ x).1 (Φ x).2 (hv1 _)
  set P := imQ fun k => deriv (fun s => (z s).1 (Φ x).2 k) (Φ x).1 +
    MonopoleFloer.starCurvature he u (z (Φ x).1).1 (Φ x).2 k
  set D := imQ (antiSelfDual he u (fun t => (z t).1) (Φ x).1 (Φ x).2)
  have h8 : ‖imQ (b (Φ x).2)‖ ≤ |β| := (hβ _ (mem_univ _)).trans (le_abs_self β)
  have h9 : ‖P‖ ≤ B * r := by
    have h10 := mul_le_mul_of_nonneg_left b1 hr0
    have h11 : |β| ≤ |β| * r := le_mul_of_one_le_right a5 ‹1 ≤ r›
    simp only [B]
    linarith
  have h10 : |b (Φ x).2 ⬝ᵥ v (Φ x).2| ≤ |β| := by
    have h11 := abs_real_inner_le_norm (imQ (b (Φ x).2)) (imQ (v (Φ x).2))
    rw [inner_imQ, norm_imQ (hv1 _), mul_one] at h11
    exact h11.trans h8
  have h11 : |⟪P, imQ (v (Φ p).2)⟫ - ⟪P, imQ (v (Φ x).2)⟫| ≤ B * r * (m * ‖x - p‖) := by
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul h9 ?_ (norm_nonneg _) (by positivity))
    rw [norm_sub_rev]
    exact h4 p hp' x hx'
  have h12 : (‖P‖ + ‖D‖) * ((S + 1) * (l * ‖x - p‖ * (2 * C))) / 2 ≤
      (B + κ) * (S + 1) * l * C * (r * ‖x - p‖) := by
    have h13 := mul_le_mul_of_nonneg_right (add_le_add h9 b3)
      (by positivity : 0 ≤ (S + 1) * (l * ‖x - p‖ * (2 * C)))
    linarith
  rw [norm_lineCoordinate hn hv1 (hq1 x (hUV hx'))]
  have h14 : 1 ≤ √r := Real.one_le_sqrt.2 ‹1 ≤ r›
  have h15 : 0 ≤ r * ‖x - p‖ := by positivity
  have h16 : (2 * E * S ^ 2 + κ + |β|) * 1 + ((B + κ) * (S + 1) * l * C + B * m) * (r * ‖x - p‖) ≤
      K * √r + K * (r * ‖x - p‖) := by
    have h17 : 2 * E * S ^ 2 + κ + |β| ≤ K := by
      simp only [K]
      linarith
    have h18 : (B + κ) * (S + 1) * l * C + B * m ≤ K := by
      simp only [K]
      linarith
    gcongr
  have h17 : 0 ≤ r * ‖betaPath he u v z (Φ x).1 (Φ x).2‖ ^ 2 := by positivity
  have h18 : 0 ≤ B * m * (r * ‖x - p‖) := by positivity
  rw [abs_le] at h5 h10 h11 ⊢
  constructor <;> linarith

end SeibergWitten.VortexPosition
