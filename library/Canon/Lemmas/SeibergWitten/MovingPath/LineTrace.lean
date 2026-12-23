/-
The trace of the curvature of a solution for a moving field in coordinates.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.FieldCoordinate
import Canon.Lemmas.SeibergWitten.MovingPath.PointBounds
import Canon.Lemmas.SeibergWitten.MovingPath.VacuumCurvature
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxChange
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxTrace

/-!
# The trace of the curvature for a moving field

The self-dual part of the curvature of a solution is given by the spinor and the field. In
coordinates its component along the field is the trace of the curvature over two orthogonal complex
lines, so the trace obeys the vortex equation. The constants do not depend on the coordinates.

## Main result

* `SeibergWitten.MovingPath.exists_hasVortexTrace`
-/

open Complex EmbeddedContact Manifold Metric FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

namespace IsFieldChart

variable {v : ℝ → Y → Fin 3 → ℝ} {K : ℝ} {V : Set (ℂ × ℂ)} {Φ : ℂ × ℂ → ℝ × Y}
  {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (h : IsFieldChart he v K V Φ J) {p q : ℂ × ℂ}

include h

theorem norm_boxQuaternion_le (hp : p ∈ V) : ‖boxQuaternion he Φ p‖ ≤ K := by
  simpa using h.norm_iteratedFDeriv_le p hp 0 (by simp)

theorem nonneg (hp : p ∈ V) : 0 ≤ K :=
  (ContinuousLinearMap.opNorm_nonneg _).trans (h.norm_boxQuaternion_le hp)

variable (hV : IsOpen V) (hc : Convex ℝ V) (hp : p ∈ V) (hq : q ∈ V)

include hV hc hp hq

theorem norm_boxQuaternion_sub_le :
    ‖boxQuaternion he Φ q - boxQuaternion he Φ p‖ ≤ K * ‖q - p‖ := by
  refine hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := boxQuaternion he Φ)
    (fun x hx => ?_) (fun x hx => ?_) hp hq
  · exact ((ContDiffOn.sum fun i _ => (contDiffOn_boxComponent he hV h.contMDiffOn i).smulRight
      contDiffOn_const : ContDiffOn ℝ ∞ (boxQuaternion he Φ) V).contDiffAt
        (hV.mem_nhds hx)).differentiableAt (by simp)
  · rw [← norm_iteratedFDeriv_one]
    exact h.norm_iteratedFDeriv_le x hx 1 (by simp)

/-- Functions with bounded derivatives in coordinates. -/
theorem norm_comp_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Y → E}
    (hf : IsSmoothFunctionFamily f) {D : ℝ}
    (hD : ∀ x ∈ V, derivSize e 1 f (Φ x).1 (Φ x).2 ≤ D) :
    ‖f (Φ q).1 (Φ q).2 - f (Φ p).1 (Φ p).2‖ ≤ K * D * ‖q - p‖ := by
  have hK := h.nonneg hp
  refine hc.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun x => f (Φ x).1 (Φ x).2)
    (fun x hx => (hasFDerivAt_comp_box he hf ((h.contMDiffOn.contMDiffAt
      (hV.mem_nhds hx)).mdifferentiableAt (by simp))).hasFDerivWithinAt) (fun x hx => ?_) hp hq
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
    ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left
      ((sum_derivSize_pathDeriv_le 0 f _ _).trans (hD x hx)) hK)))
  rw [ContinuousLinearMap.norm_smulRight_apply]
  refine mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_le_bound _ hK fun a => ?_)
    (norm_nonneg _)
  exact (abs_boxComponent_le i a).trans
    ((boxQuaternion he Φ x).le_of_opNorm_le (h.norm_boxQuaternion_le hx) a)

end IsFieldChart

/-- The component of the self-dual part along a nearby field, in terms of its length `y` there. -/
private theorem abs_inner_add_le {P a b : ℍ[ℝ]} {D S r s x y δ ε : ℝ} (hy : 0 < y) (hD : 1 ≤ D * y)
    (hs : |s| ≤ 1) (hr : 0 ≤ r) (hP : ‖P‖ ≤ 2 * S * r) (h1 : ⟪P, a⟫ ≤ -(r * (x * s)))
    (h2 : -(r * (x * s)) - S ≤ ⟪P, a⟫) (hab : ‖a - b‖ ≤ δ) (hxy : |x - y| ≤ ε) :
    |⟪y⁻¹ • P, b⟫ + r * s| ≤ D * (S + r * ε + 2 * S * r * δ) := by
  have h3 := (abs_real_inner_le_norm P (a - b)).trans (mul_le_mul hP hab (norm_nonneg _)
    ((norm_nonneg _).trans hP))
  have h4 : |r * s * (x - y)| ≤ r * ε := by
    rw [abs_mul, abs_mul, abs_of_nonneg hr]
    exact mul_le_mul (mul_le_of_le_one_right hr hs) hxy (abs_nonneg _) hr
  have h5 : ⟪y⁻¹ • P, b⟫ + r * s = y⁻¹ * (⟪P, b⟫ + r * (y * s)) := by
    rw [real_inner_smul_left]
    field_simp
  have h6 : y⁻¹ ≤ D := (inv_le_iff_one_le_mul₀ hy).2 hD
  rw [h5, abs_mul, abs_of_nonneg (inv_nonneg.2 hy.le)]
  refine mul_le_mul h6 ?_ (abs_nonneg _) ((inv_nonneg.2 hy.le).trans h6)
  rw [inner_sub_right] at h3
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith

/-- Vectors in the coordinates and in an orthogonal basis of the quaternions of length `1 / m`. -/
private theorem basis_bounds {D K m : ℝ} {Q : ℂ × ℂ →L[ℝ] ℍ[ℝ]} {L : ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hm : 0 ≤ m) (hmD : m ≤ D) (hD : 1 ≤ D * m) (hK : 0 ≤ K) (hQ : ‖Q‖ ≤ K)
    (hQ' : ∀ x, ‖x‖ ≤ K * ‖Q x‖) (hL : ∀ x, m ^ 2 * ‖Q (L x)‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2)
    (x : ℂ × ℂ) : ‖x‖ ≤ D * K * ‖L x‖ ∧ ‖L x‖ ≤ 2 * D * K * ‖x‖ := by
  have h5 := hL x
  rw [← mul_pow] at h5
  have h6 := norm_fst_le x
  have h7 := norm_snd_le x
  have hD0 := hm.trans hmD
  constructor
  · have h1 : ‖x‖ ≤ m * ‖Q (L x)‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [h5]
      rcases max_choice ‖x.1‖ ‖x.2‖ with h | h
      · rw [Prod.norm_def, h]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [Prod.norm_def, h]
        exact le_add_of_nonneg_left (sq_nonneg _)
    rw [mul_assoc]
    exact h1.trans (mul_le_mul hmD (Q.le_of_opNorm_le hQ _) (norm_nonneg _) hD0)
  · have h1 : m * ‖Q (L x)‖ ≤ 2 * ‖x‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [h5, mul_pow]
      nlinarith [norm_nonneg x.1, norm_nonneg x.2, norm_nonneg x]
    have h2 := mul_le_mul_of_nonneg_right hD (norm_nonneg (Q (L x)))
    have h3 := mul_le_mul_of_nonneg_left h1 hD0
    refine (hQ' (L x)).trans ((mul_le_mul_of_nonneg_left (?_ : _ ≤ 2 * D * ‖x‖) hK).trans_eq
      (by ring))
    linarith

variable [CompactSpace Y] [T2Space Y]

/-- **The trace of the curvature of a solution** obeys the vortex equation. -/
theorem exists_hasVortexTrace (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (D κ K : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ r, C ≤ r → ∀ l v z V Φ J q, IsOpen V → Convex ℝ V →
      IsFieldChart he v K V Φ J → ContDiffOn ℝ ∞ q V →
      (∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) →
      (∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
        IsBoundedAt he u l v κ r z (Φ p).1 (Φ p).2) → ∀ L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ,
      (∀ p ∈ V, ∀ x, L p (I • x) = J p (L p x) ∧
        l (Φ p).1 (Φ p).2 * ‖boxQuaternion he Φ p (L p x)‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) →
        HasVortexTrace L C r V (fieldCoordinate he u l z Φ q)
          (lineConnection he u (fun t => (z t).1) Φ q) := by
  obtain ⟨E₀, hE₀, h1⟩ := exists_abs_connectionCurvature_sub_le (he := he) hdir hn
  obtain ⟨S, hS, h2⟩ := exists_point_bounds (he := he) hn D κ
  by_cases hDK : 1 ≤ D ∧ 0 ≤ K
  swap
  · exact ⟨0, le_rfl, fun r _ l v z V Φ J q _ _ h _ _ hz L _ p hp =>
      absurd ⟨(hz p hp).1.length_bounds.1, h.nonneg hp⟩ hDK⟩
  obtain ⟨hD, hK⟩ := hDK
  set M := ‖imQCLM‖
  have hM : 0 ≤ M := ContinuousLinearMap.opNorm_nonneg _
  set E := E₀ * (1 + D ^ 2) * K ^ 2
  set c := 2 * D * K * (1 + D * K) with hc
  set B := 2 * D * S + D * (D + S) with hB
  set A := K * D + 2 * S * (M * (K * D)) with hA
  have hE : 0 ≤ E := by positivity
  have hc0 : 0 ≤ c := by positivity
  have a1 : 0 ≤ 2 * D * K := by positivity
  have a2 : 0 ≤ 2 * E * c ^ 2 := by positivity
  have a3 : 0 ≤ B * (c + 1) * D ^ 2 * K ^ 2 := by positivity
  have a4 : 0 ≤ D * S := by positivity
  have a5 : 0 ≤ D * A := by positivity
  obtain ⟨C, hC⟩ : ∃ C, C = S + 2 * D * K + 2 * E * c ^ 2 + B * (c + 1) * D ^ 2 * K ^ 2 + D * S +
    D * A := ⟨_, rfl⟩
  refine ⟨C, by linarith, fun r hr l v z V Φ J q hV hVc h hq hq1 hz L hL p hp => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨-, hl, hlD⟩ := (hz p hp).1.length_bounds
  have hDl := (hz p hp).1.one_le
  have hL2 (x : ℂ × ℂ) := (hL p hp x).2
  set y := l (Φ p).1 (Φ p).2
  obtain ⟨m, hm, hm2⟩ : ∃ m, 0 ≤ m ∧ m ^ 2 = y := ⟨√y, Real.sqrt_nonneg _, Real.sq_sqrt hl.le⟩
  have hmD : m ≤ D := (abs_le_of_sq_le_sq' (by nlinarith) (by linarith)).2
  have hDm : 1 ≤ D * m := (abs_le_of_sq_le_sq' (by nlinarith) (by positivity)).2
  have e1 := basis_bounds hm hmD hDm hK (h.norm_boxQuaternion_le hp) (h.norm_le p hp)
    (hm2 ▸ hL2)
  refine ⟨fun x => ⟨(e1 x).1.trans ?_, (e1 x).2.trans ?_⟩, fun x hx => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  obtain ⟨-, hlx, hlxD⟩ := (hz x hx).1.length_bounds
  have hvx := (hz x hx).1.eventually_dotProduct_self.self_of_nhds
  obtain ⟨b1, -, b3, -, b4, b5, b6, b7⟩ := h2 r (by linarith) l v z (Φ x).1 (Φ x).2 (hz x hx).1
    (hz x hx).2 _ _ rfl rfl
  have h3 := h1 (fun t => (z t).1) v V Φ q (hz x hx).2.smooth.1 (hz x hx).1.smooth_direction hV
    h.contMDiffOn hq (fun p hp => ⟨(hq1 p hp).1,
      (hz p hp).1.eventually_dotProduct_self.self_of_nhds, (hq1 p hp).2⟩) x hx
  set P := imQ fun k => deriv (fun s => (z s).1 (Φ x).2 k) (Φ x).1 +
    MonopoleFloer.starCurvature he u (z (Φ x).1).1 (Φ x).2 k
  set N := imQ (antiSelfDual he u (fun t => (z t).1) (Φ x).1 (Φ x).2)
  rw [norm_fieldCoordinate hn hvx (hq1 x hx).1 (hq1 x hx).2, div_pow, Real.sq_sqrt hlx.le]
  set s := 1 - ‖alphaField he u v z (Φ x).1 (Φ x).2‖ ^ 2 / l (Φ x).1 (Φ x).2 with hs
  have hs1 : |s| ≤ 1 := by
    have h4 := (div_le_iff₀ hlx).2 b1
    have h5 : 0 ≤ ‖alphaField he u v z (Φ x).1 (Φ x).2‖ ^ 2 / l (Φ x).1 (Φ x).2 := by positivity
    rw [abs_le]
    constructor <;> linarith
  have e3 (a b : ℍ[ℝ]) : ⟪y⁻¹ • a, y • b⟫ = ⟪a, b⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ hl.ne']
  have hQ := (boxQuaternion he Φ x).le_of_opNorm_le (h.norm_boxQuaternion_le hx)
  have hLy (y : ℂ × ℂ) (hy : ‖y‖ ≤ 1) : ‖L p y‖ ≤ 2 * D * K :=
    (e1 y).2.trans (mul_le_of_le_one_right a1 hy)
  have h4 := abs_trace_sub_le (P := y⁻¹ • P) (D := y⁻¹ • N) (F := m • boxQuaternion he Φ x)
    (w := connectionCurvature (lineConnection he u (fun t => (z t).1) Φ q) x) (E := E) (c := c)
    (δ := 2 * D ^ 2 * K ^ 2 * ‖x - p‖) (v := v (Φ p).1 (Φ p).2) (T := L p)
    (G := m • boxQuaternion he Φ p) (fun a b => ?_) hE
    (hz p hp).1.eventually_dotProduct_self.self_of_nhds (fun a => ?_) (fun a => ?_)
    (fun a ha => ⟨?_, ?_⟩) fun a ha => ?_
  · set d := ‖x - p‖
    have hd : 0 ≤ d := norm_nonneg _
    have hrd : 0 ≤ r * d := by positivity
    have f0 : √r ≤ r := Real.sqrt_le_iff.2 ⟨hr0, le_self_pow₀ hr1 two_ne_zero⟩
    have f1 : ‖P‖ ≤ 2 * S * r := by
      have f2 := mul_le_of_le_one_right hr0 (abs_le.1 hs1).2
      exact b3.trans ((mul_le_mul_of_nonneg_left (by linarith : _ ≤ r + r) (by linarith)).trans_eq
        (by ring))
    have f2 : ‖N‖ ≤ (D + S) * r := by
      have f3 := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right hlx.le (abs_le.1 hs1).2).trans hlxD) hr0
      have f4 := mul_le_mul_of_nonneg_left f0 (by linarith : 0 ≤ S)
      linarith
    have f3 := abs_inner_add_le hl hDl hs1 hr0 f1 b4 b5
      (b := imQ (v (Φ p).1 (Φ p).2)) (δ := M * (K * D * d)) (ε := K * D * d) (by
        rw [← imQCLM_apply, ← imQCLM_apply, ← map_sub]
        refine (imQCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ hM)
        exact h.norm_comp_sub_le hV hVc hp hx (hz x hx).1.smooth_direction fun x hx =>
          (derivSize_mono (by simp) v _ _).trans (hz x hx).1.derivSize_direction_le)
      (h.norm_comp_sub_le hV hVc hp hx (hz x hx).1.smooth_length fun x hx =>
        (derivSize_mono (by simp) l _ _).trans (hz x hx).1.derivSize_length_le)
    have f4 : (‖y⁻¹ • P‖ + ‖y⁻¹ • N‖) * ((c + 1) * (2 * D ^ 2 * K ^ 2 * d)) / 2 ≤
        B * (c + 1) * D ^ 2 * K ^ 2 * (r * d) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl.le), ← mul_add]
      have f5 := mul_le_mul ((inv_le_iff_one_le_mul₀ hl).2 hDl) (add_le_add f1 f2)
        (by positivity) (by linarith)
      have f6 := mul_le_mul_of_nonneg_right f5
        (by positivity : 0 ≤ (c + 1) * (2 * D ^ 2 * K ^ 2 * d))
      rw [hB]
      linarith
    have f5 : 1 ≤ √r := Real.one_le_sqrt.2 hr1
    have f6 : (2 * E * c ^ 2 + D * S) * 1 + (B * (c + 1) * D ^ 2 * K ^ 2 + D * A) * (r * d) ≤
        C * √r + C * (r * d) := by
      exact add_le_add (mul_le_mul (by linarith) f5 zero_le_one (by linarith))
        (mul_le_mul_of_nonneg_right (by linarith) hrd)
    have f7 := mul_nonneg a5 hrd
    rw [hA] at f6 f7
    rw [abs_le] at h4 f3 ⊢
    constructor <;> linarith
  · change |_ - (⟪y⁻¹ • P, m • boxQuaternion he Φ x b * star (m • boxQuaternion he Φ x a)⟫ +
      ⟪y⁻¹ • N, star (m • boxQuaternion he Φ x a) * m • boxQuaternion he Φ x b⟫) / 4| ≤ _
    rw [Quaternion.star_smul, smul_mul_smul_comm, smul_mul_smul_comm, ← sq, hm2, e3, e3]
    have h5 := (derivSize_mono (by simp : 1 ≤ 3) v _ _).trans (hz x hx).1.derivSize_direction_le
    have h6 := derivSize_nonneg (e := e) 1 v (Φ x).1 (Φ x).2
    calc _ ≤ _ := h3 a b
      _ ≤ E₀ * (1 + D ^ 2) * (K * ‖a‖) * (K * ‖b‖) := by
        gcongr
        exacts [hQ a, hQ b]
      _ = _ := by ring
  · change ‖m • boxQuaternion he Φ p (L p a)‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg hm, mul_pow, hm2, hL2]
  · change m • boxQuaternion he Φ p (L p (I • a)) = _ * m • boxQuaternion he Φ p (L p a)
    rw [(hL p hp a).1, h.boxQuaternion_apply p hp, mul_smul_comm]
  · have h6 : 0 ≤ 2 * D * K * (D * K) := by positivity
    linarith [hLy a ha]
  · change ‖m • boxQuaternion he Φ x (L p a)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hm]
    calc _ ≤ D * (K * (2 * D * K)) := by
          gcongr
          exact (hQ _).trans (mul_le_mul_of_nonneg_left (hLy a ha) hK)
      _ ≤ _ := by linarith
  · change ‖m • boxQuaternion he Φ x (L p a) - m • boxQuaternion he Φ p (L p a)‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hm]
    calc _ ≤ D * (K * ‖x - p‖ * (2 * D * K)) := by
          gcongr
          exact ((boxQuaternion he Φ x - boxQuaternion he Φ p).le_of_opNorm_le
            (h.norm_boxQuaternion_sub_le hV hVc hp hx) _).trans
              (mul_le_mul_of_nonneg_left (hLy a ha) (by positivity))
      _ = _ := by ring

end SeibergWitten.MovingPath

end
