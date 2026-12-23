/-
Exact static solutions near the explicit field.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.LocalStart
import Canon.Lemmas.SeibergWitten.ZeroLine.StartSlices
import Canon.Lemmas.SeibergWitten.ZeroLine.StartTurn
import Canon.Lemmas.SeibergWitten.ZeroLine.StaticRegion

/-!
# Exact static solutions near the explicit field

Near a line on which the perturbation has zeros, the explicit field of the normal section nearly
solves the Seiberg-Witten equations on the set where the perturbation has no zeros. The half turn
about the line preserves it. So there is an exact static solution on the whole region which is near
the explicit field on a compact part of this set.

## Main results

* `SeibergWitten.ZeroLine.exists_forall_of_isCompact`: bounds on compact sets.
* `SeibergWitten.ZeroLine.IsFlatLine.section_eq_zero_iff`: the zeros of the section on the line.
* `SeibergWitten.ZeroLine.exists_static_near_field`: the exact solution.
-/

open Complex Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.ZeroLine

/-- Bounds near each point of a compact set are bounds on the set. -/
theorem exists_forall_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {Q : ℝ → X → Prop} (hQ : ∀ {C C' x}, 0 < C → C ≤ C' → Q C x → Q C' x)
    (h : ∀ x ∈ K, ∃ C > 0, ∀ᶠ y in 𝓝 x, Q C y) : ∃ C > 0, ∀ x ∈ K, Q C x := by
  refine hK.induction_on (p := fun s => ∃ C > 0, ∀ x ∈ s, Q C x) ⟨1, one_pos, by simp⟩
    (fun s t hst ⟨C, hC, H⟩ => ⟨C, hC, fun x hx => H x (hst hx)⟩) ?_ fun x hx => ?_
  · rintro s t ⟨C, hC, H⟩ ⟨C', hC', H'⟩
    refine ⟨max C C', lt_max_of_lt_left hC, fun x hx => ?_⟩
    rcases hx with hx | hx
    · exact hQ hC (le_max_left _ _) (H x hx)
    · exact hQ hC' (le_max_right _ _) (H' x hx)
  · obtain ⟨C, hC, H⟩ := h x hx
    exact ⟨_, mem_nhdsWithin_of_mem_nhds H, C, hC, fun _ => id⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

section Turn

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)}
  {f : ℝ × ℂ → Y} {μ : ℂ} {c : ℝ → ℝ} {F : Y → Fin 3 → ℝ}

/-- The length of the field and of the section. -/
private theorem norm_field_and_section (hF : IsFlatLine he u v m n w D f μ c F) {p : ℝ × ℂ}
    (hp : p ∈ D) {l : ℝ} {V : Fin 3 → ℝ} (hl : 0 < l) (hFV : F (f p) = l • V) (hV : V ⬝ᵥ V = 1) :
    l ^ 2 = c p.1 ^ 2 + 4 * ‖acrossField c μ p‖ ^ 2 ∧
      ‖‖μ‖⁻¹ • alphaPart V n (-(imQ m * w * lineValue n (μ / ‖μ‖)))‖ ^ 2 * (2 * ‖μ‖ ^ 2 * l) =
        l - c p.1 := by
  have hμ := norm_pos_iff.2 hF.rate_ne_zero
  obtain ⟨h1, h2, -⟩ := hF.parts_eq hp hl hFV hV rfl
  have h3 : l ^ 2 = c p.1 ^ 2 + 4 * ‖acrossField c μ p‖ ^ 2 := by
    rw [h1, Real.sq_sqrt (by positivity)]
  refine ⟨h3, ?_⟩
  rw [h2, ← h1, norm_section_sq hF.isFlatFrame hF.rate_ne_zero hl h3,
    div_mul_cancel₀ _ (by positivity)]

/-- **On the line** the section is zero where the component of the field along the line is
positive. -/
theorem IsFlatLine.section_eq_zero_iff (hF : IsFlatLine he u v m n w D f μ c F) {t : ℝ}
    (ht : (t, (0 : ℂ)) ∈ D) {l : ℝ} {V : Fin 3 → ℝ} (hl : 0 < l) (hFV : F (f (t, 0)) = l • V)
    (hV : V ⬝ᵥ V = 1) : l = |c t| ∧
      (‖μ‖⁻¹ • alphaPart V n (-(imQ m * w * lineValue n (μ / ‖μ‖))) = 0 ↔ 0 < c t) := by
  have hμ := norm_pos_iff.2 hF.rate_ne_zero
  obtain ⟨h1, h2⟩ := norm_field_and_section hF ht hl hFV hV
  have h3 : acrossField c μ (t, 0) = 0 := by simp [acrossField]
  rw [h3, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h1
  have h4 : l = |c t| := (abs_of_pos hl).symm.trans ((sq_eq_sq_iff_abs_eq_abs _ _).1 h1)
  refine ⟨h4, fun h5 => ?_, fun h5 => ?_⟩
  · rw [h5, norm_zero, zero_pow two_ne_zero, zero_mul] at h2
    exact hl.trans_eq (sub_eq_zero.1 h2.symm)
  · rw [h4, abs_of_pos h5, sub_self] at h2
    exact norm_eq_zero.1 (eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h2).resolve_right (by positivity)))

/-- The section is zero only on the line, where the component along the line is positive. -/
private theorem norm_le_mul_norm_section (hF : IsFlatLine he u v m n w D f μ c F) {p : ℝ × ℂ}
    (hp : p ∈ D) (hc : |deriv c p.1| ≤ ‖μ‖) {l : ℝ} {V : Fin 3 → ℝ} (hl : 0 < l)
    (hFV : F (f p) = l • V) (hV : V ⬝ᵥ V = 1) {s : ℍ[ℝ]}
    (hs : s = ‖μ‖⁻¹ • alphaPart V n (-(imQ m * w * lineValue n (μ / ‖μ‖)))) :
    ‖p.2‖ ≤ 2 * l * ‖s‖ ∧ (s = 0 → 0 < c p.1) ∧ l ≤ |c p.1| + 3 * (‖μ‖ * ‖p.2‖) := by
  have hμ := norm_pos_iff.2 hF.rate_ne_zero
  obtain ⟨h3, h10⟩ := norm_field_and_section hF hp hl hFV hV
  rw [← hs] at h10
  have h5 : ‖I / 2 * (deriv c p.1 * p.2.re : ℝ)‖ ≤ ‖μ‖ * ‖p.2‖ / 2 := by
    rw [norm_mul, norm_div, norm_I, Complex.norm_ofNat, norm_real, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have h6 := mul_le_mul hc (abs_re_le_norm p.2) (abs_nonneg _) hμ.le
    linarith
  have h6 : ‖μ * conj p.2‖ = ‖μ‖ * ‖p.2‖ := by rw [norm_mul, norm_conj]
  have h7 : ‖acrossField c μ p‖ ≤ 3 / 2 * (‖μ‖ * ‖p.2‖) :=
    (norm_add_le_of_le h6.le h5).trans_eq (by ring)
  have h8 : ‖μ‖ * ‖p.2‖ / 2 ≤ ‖acrossField c μ p‖ := by
    have h9 := norm_sub_le_norm_add (μ * conj p.2) (I / 2 * (deriv c p.1 * p.2.re : ℝ))
    rw [h6] at h9
    exact (by linarith : ‖μ‖ * ‖p.2‖ / 2 ≤ _).trans h9
  have h9 : c p.1 ≤ l := by nlinarith [norm_nonneg (acrossField c μ p)]
  refine ⟨?_, fun h0 => ?_, ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    have h11 := pow_le_pow_left₀ (by positivity) h8 2
    have h12 := mul_le_mul_of_nonneg_left (by linarith : l + c p.1 ≤ 2 * l) (sub_nonneg.2 h9)
    refine le_of_mul_le_mul_left (a := ‖μ‖ ^ 2) ?_ (by positivity)
    have h13 : ‖μ‖ ^ 2 * (2 * l * ‖s‖) ^ 2 = 2 * l * (l - c p.1) := by rw [← h10]; ring
    rw [h13]
    nlinarith
  · rw [h0, norm_zero] at h10
    linarith
  · refine (sq_le_sq₀ hl.le (by positivity)).1 ?_
    rw [h3]
    have h11 := pow_le_pow_left₀ (norm_nonneg _) h7 2
    have h12 : 0 ≤ |c p.1| * (‖μ‖ * ‖p.2‖) := by positivity
    nlinarith [sq_abs (c p.1)]

variable [CompactSpace Y] (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {g₀ : ℂ → ℝ} (hg₀ : IsProfile (1 / 2) g₀)
  (hF : IsFlatLine he u v m n w D f μ c F) {V : Y → Fin 3 → ℝ} {N : Y → ℝ} {s b : Y → ℍ[ℝ]}

include hn hn1 hg₀

/-- The curvature of the vacuum is the limit of the curvature of the explicit field. -/
private theorem tendsto_curvature {y : Y} (h : IsLocalStart he u V N s b y) (h0 : s y ≠ 0) :
    Tendsto (fun ρ => pathCurvature he u (fun _ => staticForm he u g₀ ρ V N s) 0 y -
      staticSpinor (1 / 2) g₀ ρ V 0 N s b y * imQ (direction he u y) *
        star (staticSpinor (1 / 2) g₀ ρ V 0 N s b y) + ρ ^ 2 • imQ (N y • V y)) atTop
      (𝓝 (imQ (fieldCurvature he u V N y))) := by
  obtain ⟨C, δ, ρ₀, hδ, h1⟩ := h.exists_error_le hn hn1 hg₀ (by norm_num)
  replace h1 := h1.self_of_nhds.2
  have ha : 0 < δ * ‖s y‖ := by positivity
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (g := fun ρ => 2 * (C * (Real.exp (-(δ * ‖s y‖ * ρ)) + ρ⁻¹))) ?_ ?_)
  · filter_upwards [eventually_ge_atTop ρ₀] with ρ hρ
    have h2 := (WithLp.norm_fst_le _ _).trans (h1 ρ hρ).2.2.2
    have h3 (r : ℝ) (x z : Fin 3 → ℝ) : imQ ((2 * (1 / 2) * ρ ^ 2 * r) • x - z) =
        ρ ^ 2 • imQ (r • x) - imQ z := by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
    rw [pathError, h3] at h2
    change ‖(1 / 2 : ℝ) • _‖ ≤ _ at h2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), add_sub_assoc', mul_right_comm δ] at h2
    linarith
  · have h2 : Tendsto (fun ρ => Real.exp (-(δ * ‖s y‖ * ρ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
    simpa using ((h2.add tendsto_inv_atTop_zero).const_mul C).const_mul 2

variable {S : Set (ℝ × ℂ)} (hS : IsOpen S) (hSD : S ⊆ D) (hSt : ∀ t z, (t, z) ∈ S → (t, -z) ∈ S)
  (hst : ∀ p ∈ S, 0 < N (f p) ∧ F (f p) = N (f p) • V (f p) ∧ V (f p) ⬝ᵥ V (f p) = 1 ∧
    s (f p) = ‖μ‖⁻¹ • alphaPart (V (f p)) n (-(imQ m * w * lineValue n (μ / ‖μ‖))) ∧
    b (f p) = (2 * ‖μ‖) • betaPart (V (f p)) n (-(imQ m * w * lineValue n (μ / ‖μ‖))))

include hF hS hSD hSt hst

omit [CompactSpace Y] hn hn1 in
/-- The half turn of the explicit field. -/
private theorem turn_static {d : Y → Fin 3 → ℝ} (hd : ∀ t z, (t, z) ∈ S →
      imQ (d (f (t, -z))) = -(imQ v * imQ (d (f (t, z))) * imQ v)) {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ}
    {z : ℂ} (hz : (t, z) ∈ S) : staticForm he u g₀ ρ V N s (f (t, -z)) =
        -(imQ v * staticForm he u g₀ ρ V N s (f (t, z)) * imQ v) ∧
      staticSpinor (1 / 2) g₀ ρ V d N s b (f (t, -z)) =
        imQ v * staticSpinor (1 / 2) g₀ ρ V d N s b (f (t, z)) * imQ n ∧
      pathCurvature he u (fun _ => staticForm he u g₀ ρ V N s) 0 (f (t, -z)) =
        -(imQ v * pathCurvature he u (fun _ => staticForm he u g₀ ρ V N s) 0 (f (t, z)) *
          imQ v) := by
  have h1 : (fun t y => vortexForm he u (fun _ => V) g₀ ρ 0 (fun _ => s) t y +
      strengthForm e (fun _ => V) (fun _ => N) t y) = fun _ => staticForm he u g₀ ρ V N s := by
    funext t y
    exact vortexForm_add_strengthForm_eq (v := fun _ => V) (μ := fun _ => N) (σ := fun _ => s)
      (P := 0) (.of_forall fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) g₀ ρ t
  have h2 := halfTurn_start (he := he) (u := u) hg₀ hF hS hSD hSt (v' := fun _ => V)
    (l := fun _ => N) (σ := fun _ => s) (P := 0) (B := fun _ => b) (d := fun _ => d)
    (fun _ p hp => ⟨(hst p hp).1, (hst p hp).2.1, (hst p hp).2.2.1, rfl, (hst p hp).2.2.2⟩)
    (fun _ => hd) hρ 0 t z hz
  simp only [h1] at h2
  exact h2

variable (hloc : ∀ p ∈ S, IsLocalStart he u V N s b (f p))

include hloc

/-- **The half turn of the curvature of the vacuum**, off the zeros of the section. -/
private theorem turn_fieldCurvature_of_ne_zero {t : ℝ} {z : ℂ} (hz : (t, z) ∈ S)
    (h0 : s (f (t, z)) ≠ 0) (h0' : s (f (t, -z)) ≠ 0) :
    imQ (fieldCurvature he u V N (f (t, -z))) =
      -(imQ v * imQ (fieldCurvature he u V N (f (t, z))) * imQ v) := by
  have h1 := tendsto_curvature (he := he) (u := u) hn hn1 hg₀ (hloc _ hz) h0
  have h2 := tendsto_curvature (he := he) (u := u) hn hn1 hg₀ (hloc _ (hSt t z hz)) h0'
  refine tendsto_nhds_unique (h2.congr' ?_) ((h1.const_mul (imQ v)).mul_const (imQ v)).neg
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  have hI : imQ 0 = 0 := map_zero imQCLM
  obtain ⟨-, h3, h4⟩ := turn_static (he := he) (u := u) hg₀ hF hS hSD hSt hst (d := 0)
    (fun _ _ _ => by simp [hI]) hρ hz
  have hvv : imQ v * imQ v = -1 :=
    imQ_mul_self_of_dotProduct_self hF.isFlatRegion.dotProduct_line
  have hnn : imQ n * imQ n = -1 := imQ_mul_self_of_dotProduct_self hF.isFlatFrame.spinorDirection
  have h5 : imQ (F (f (t, -z))) = -(imQ v * imQ (F (f (t, z))) * imQ v) := by
    rw [hF.field_apply _ (hSD hz), hF.field_apply _ (hSD (hSt t z hz))]
    exact hF.isFlatRegion.imQ_field_neg c μ (t, z)
  rw [h3, h4, ← (hst _ hz).2.1, ← (hst _ (hSt t z hz)).2.1, h5, hF.direction_eq _ (hSD hz),
    hF.direction_eq _ (hSD (hSt t z hz))]
  have e2 (x : ℍ[ℝ]) : imQ n * (imQ n * x) = -x := by rw [← mul_assoc, hnn, neg_one_mul]
  simp only [star_mul, star_imQ, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    mul_assoc, e2, mul_neg, neg_mul, neg_neg, smul_neg]
  abel

/-- **The half turn of the curvature of the vacuum.** -/
private theorem turn_fieldCurvature (hs0 : ∀ p ∈ S, s (f p) = 0 → p.2 = 0) {t : ℝ} {z : ℂ}
    (hz : (t, z) ∈ S) : imQ (fieldCurvature he u V N (f (t, -z))) =
      -(imQ v * imQ (fieldCurvature he u V N (f (t, z))) * imQ v) := by
  have h1 {z : ℂ} (hz : (t, z) ∈ S) (h0 : z ≠ 0) : imQ (fieldCurvature he u V N (f (t, -z))) =
      -(imQ v * imQ (fieldCurvature he u V N (f (t, z))) * imQ v) :=
    turn_fieldCurvature_of_ne_zero hn hn1 hg₀ hF hS hSD hSt hst hloc hz
      (fun h => h0 (hs0 _ hz h)) fun h => h0 (neg_eq_zero.1 (hs0 _ (hSt t z hz) h))
  rcases eq_or_ne z 0 with rfl | h0
  · rw [neg_zero]
    obtain ⟨_, _, _, -, h2⟩ := (hloc _ hz).exists_error_le hn hn1 hg₀ (by norm_num)
    have h3 : ContinuousAt (fun q => imQ (fieldCurvature he u V N (f q))) (t, (0 : ℂ)) :=
      imQCLM.continuous.continuousAt.comp (ContinuousAt.comp (g := fieldCurvature he u V N)
        h2.self_of_nhds.1.continuousAt (hF.isFlatRegion.contMDiffAt (hSD hz)).continuousAt)
    have h4 : Tendsto (fun z : ℂ => (t, z)) (𝓝[≠] 0) (𝓝 (t, 0)) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h5 : Tendsto (fun z : ℂ => (t, -z)) (𝓝[≠] 0) (𝓝 (t, 0)) := by
      have h6 : Continuous fun z : ℂ => (t, -z) := by fun_prop
      simpa using h6.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℂ)) (s := {0}ᶜ))
    refine tendsto_nhds_unique ((h3.tendsto.comp h5).congr' ?_)
      (((h3.tendsto.comp h4).const_mul (imQ v)).mul_const (imQ v)).neg
    filter_upwards [h4.eventually (hS.mem_nhds hz), self_mem_nhdsWithin] with z hz' h6
    exact h1 hz' h6
  · exact h1 hz h0

omit hS hSD hSt hloc hst in
/-- **The error of the explicit field** on a compact set. -/
private theorem exists_error_le_of_isCompact {K : Set (ℝ × ℂ)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hst : ∀ p ∈ K, 0 < N (f p) ∧ F (f p) = N (f p) • V (f p) ∧ V (f p) ⬝ᵥ V (f p) = 1 ∧
      s (f p) = ‖μ‖⁻¹ • alphaPart (V (f p)) n (-(imQ m * w * lineValue n (μ / ‖μ‖))))
    (hc : ∀ t, |deriv c t| ≤ ‖μ‖) (hloc : ∀ p ∈ K, IsLocalStart he u V N s b (f p)) :
    ∃ C > 0, ∀ p ∈ K, ‖(N (f p))⁻¹ • fieldCurvature he u V N (f p)‖ ≤ C ∧ ∀ ρ, C ≤ ρ →
      let A := staticForm he u g₀ ρ V N s
      let φ := staticSpinor (1 / 2) g₀ ρ V (fun y => (N y)⁻¹ • fieldCurvature he u V N y) N s b
      (ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A (f p) ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ (f p)) ∧
      ‖pathError he u (fun _ y => ρ ^ 2 • F y) (fun _ => A) (fun _ => φ) 0 (f p)‖ ≤
        C * (((1 + ρ * ‖p.2‖) ^ 3)⁻¹ + ρ⁻¹) ∧
      ‖φ (f p) - √(N (f p)) • vortexSpinor (1 / 2) g₀ ρ (fun _ => s) (fun _ => b) 0 (f p)‖ ≤
        C / ρ := by
  -- bounds near each point
  let Q (C : ℝ) (p : ℝ × ℂ) : Prop := ‖(N (f p))⁻¹ • fieldCurvature he u V N (f p)‖ ≤ C ∧
    ∀ ρ, C ≤ ρ →
      let A := staticForm he u g₀ ρ V N s
      let φ := staticSpinor (1 / 2) g₀ ρ V (fun y => (N y)⁻¹ • fieldCurvature he u V N y) N s b
      (ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A (f p) ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ (f p)) ∧
      ‖pathError he u (fun _ y => (2 * (1 / 2) * ρ ^ 2 * N y) • V y) (fun _ => A) (fun _ => φ) 0
        (f p)‖ ≤ C * (Real.exp (-(C⁻¹ * (ρ * ‖s (f p)‖))) + ρ⁻¹) ∧
      ‖φ (f p) - √(N (f p)) • vortexSpinor (1 / 2) g₀ ρ (fun _ => s) (fun _ => b) 0 (f p)‖ ≤
        C / ρ
  obtain ⟨C, hC, H⟩ : ∃ C > 0, ∀ p ∈ K, Q C p := by
    refine exists_forall_of_isCompact hK (fun {C C' p} hC hCC h => ⟨h.1.trans hCC, fun ρ hρ => ?_⟩)
      fun p hp => ?_
    · have hρ0 : 0 < ρ := hC.trans_le (hCC.trans hρ)
      obtain ⟨h1, h2, h3⟩ := h.2 ρ (hCC.trans hρ)
      refine ⟨h1, h2.trans (mul_le_mul hCC ?_ (by positivity) (hC.le.trans hCC)),
        h3.trans (div_le_div_of_nonneg_right hCC hρ0.le)⟩
      gcongr
    · obtain ⟨C₁, δ, ρ₀, hδ, h1⟩ := (hloc p hp).exists_error_le hn hn1 hg₀ (by norm_num)
      obtain ⟨C₂, h2⟩ := (hloc p hp).exists_norm_staticSpinor_sub_le hn hn1 hg₀ (by norm_num)
      obtain ⟨C, hC⟩ : ∃ C, C = max 1 (max C₁ (max δ⁻¹ (max ρ₀ C₂))) := ⟨_, rfl⟩
      have h3 : 1 ≤ C ∧ C₁ ≤ C ∧ δ⁻¹ ≤ C ∧ ρ₀ ≤ C ∧ C₂ ≤ C := by
        rw [hC]
        simp
      have hC0 : 0 < C := one_pos.trans_le h3.1
      refine ⟨C, hC0, ?_⟩
      have hfp := (hF.isFlatRegion.contMDiffAt (hKD hp)).continuousAt
      filter_upwards [hfp.eventually h1, hfp.eventually h2] with q hq hq'
      refine ⟨hq'.1.trans h3.2.2.2.2, fun ρ hρ => ?_⟩
      have hρ0 : 0 < ρ := hC0.trans_le hρ
      obtain ⟨h4, h5, h6, -⟩ := hq.2 ρ (h3.2.2.2.1.trans hρ)
      refine ⟨⟨h4, h5⟩, h6.trans (mul_le_mul h3.2.1 (add_le_add_left (Real.exp_le_exp.2
        (neg_le_neg ?_)) _) (by positivity) hC0.le), (hq'.2 ρ (h3.1.trans hρ)).trans
          (div_le_div_of_nonneg_right h3.2.2.2.2 hρ0.le)⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hδ h3.2.2.1) (by positivity)
  -- the section grows across the line
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun p => |c p.1| + 3 * (‖μ‖ * ‖p.2‖))
    ((hF.contDiff.continuous.comp continuous_fst).abs.add
      (continuous_const.mul (continuous_const.mul continuous_snd.norm))).continuousOn
  have ha : 0 < (C * (2 * max M 1))⁻¹ := by positivity
  obtain ⟨R, hR, hR3⟩ := exists_pow_mul_exp_le ha 3
  refine ⟨C * (R + 1), by positivity, fun p hp => ?_⟩
  have hCR : C ≤ C * (R + 1) := le_mul_of_one_le_right hC.le (by linarith)
  refine ⟨(H p hp).1.trans hCR, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := hC.trans_le (hCR.trans hρ)
  obtain ⟨h1, h2, h3⟩ := (H p hp).2 ρ (hCR.trans hρ)
  obtain ⟨h4, h5, h6, h7⟩ := hst p hp
  refine ⟨h1, ?_, h3.trans (div_le_div_of_nonneg_right hCR hρ0.le)⟩
  have h8 : Real.exp (-(C⁻¹ * (ρ * ‖s (f p)‖))) ≤ R * ((1 + ρ * ‖p.2‖) ^ 3)⁻¹ := by
    obtain ⟨h9, -, h10⟩ := norm_le_mul_norm_section hF (hKD hp) (hc _) h4 h5 h6 h7
    have h11 : ‖p.2‖ ≤ 2 * max M 1 * ‖s (f p)‖ := h9.trans (by
      have := (h10.trans (le_abs_self _)).trans ((hM p hp).trans (le_max_left M 1))
      gcongr)
    have h12 := hR3 (ρ * ‖p.2‖) (by positivity)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    refine le_trans ?_ (h12.trans (mul_le_of_le_one_right hR (Real.exp_le_one_iff.2 (by
      have := ha.le
      have : 0 ≤ (C * (2 * max M 1))⁻¹ / 2 * (ρ * ‖p.2‖) := by positivity
      linarith))))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    rw [mul_inv, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_mul_le_iff₀ (by positivity)]
    calc ρ * ‖p.2‖ ≤ ρ * (2 * max M 1 * ‖s (f p)‖) := mul_le_mul_of_nonneg_left h11 hρ0.le
      _ = _ := by ring
  have h9 : ρ ^ 2 • F (f p) = (2 * (1 / 2) * ρ ^ 2 * N (f p)) • V (f p) := by
    rw [h5]
    module
  refine le_of_eq_of_le ?_ (h2.trans ((mul_le_mul_of_nonneg_left (add_le_add_left h8 _) hC.le).trans
    ?_))
  · simp only [pathError, h9]
  · have h10 : 0 ≤ ((1 + ρ * ‖p.2‖) ^ 3)⁻¹ := by positivity
    have h11 : 0 ≤ R * ρ⁻¹ := by positivity
    rw [mul_assoc C]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    linarith

end Turn

/-- **The exact static solution near the explicit field** of a perturbation without zeros. -/
theorem exists_static_near_field [T2Space Y] [CompactSpace Y] {g₀ : ℂ → ℝ}
    (hg₀ : IsProfile (1 / 2) g₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) →
      ∀ {v m n : Fin 3 → ℝ} {w : ℍ[ℝ]} {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} {μ : ℂ} {c : ℝ → ℝ}
        {F : Y → Fin 3 → ℝ}, IsFlatLine he u v m n w D f μ c F → (∀ t, |deriv c t| ≤ δ * ‖μ‖) →
      ∀ {V : Y → Fin 3 → ℝ} {N : Y → ℝ} {s b : Y → ℍ[ℝ]},
        (∀ y, F y ≠ 0 → 0 < N y ∧ F y = N y • V y ∧ V y ⬝ᵥ V y = 1) →
        (∀ y, s y = ‖μ‖⁻¹ •
          alphaPart (V y) (direction he u y) (-(imQ m * w * lineValue n (μ / ‖μ‖)))) →
        (∀ y, b y = (2 * ‖μ‖) •
          betaPart (V y) (direction he u y) (-(imQ m * w * lineValue n (μ / ‖μ‖)))) →
      ∀ {L : Set (ℝ × ℂ)}, IsCompact L → (∀ p ∈ L, p ∈ D ∧ (p.1, -p.2) ∈ D ∧ F (f p) ≠ 0 ∧
        c p.1 * |deriv c p.1| ≤ δ * (‖μ‖ ^ 2 * ‖p.2‖)) → (∀ p ∈ L, p.2 = 0 → c p.1 < 0 ∨
          (∀ᶠ t in 𝓝 p.1, c t = 1) ∧ IsLocalStart he u V N s b (f p)) →
      ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∃ (g : ℝ → ℂ → ℝ) (A φ : Y → ℍ[ℝ]),
        (∀ p ∈ D, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A (f p) ∧
          ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ (f p) ∧
          pathError he u (fun _ y => ρ ^ 2 • F y) (fun _ => A) (fun _ => φ) 0 (f p) = 0) ∧
        IsNearSlices he u v m n w D f (1 / 2) ε (ρ ^ 2 * μ) (fun t => ρ ^ 2 * c t) g
          (fun _ => A) (fun _ => φ) ∧
        ∀ p ∈ L, ‖A (f p) - staticForm he u g₀ ρ V N s (f p)‖ ≤ C / ρ ∧
          ‖φ (f p) - √(N (f p)) • vortexSpinor (1 / 2) g₀ ρ (fun _ => s) (fun _ => b) 0 (f p)‖ ≤
            C / ρ := by
  obtain ⟨ε₀, C₀, hε₀, hC₀, H₀⟩ := exists_static_solution (Y := Y)
  have hε1 : 0 < min ε₀ (ε / C₀) := lt_min hε₀ (by positivity)
  obtain ⟨δ₁, hδ₁, H₁⟩ := exists_isNearSlices_start (Y := Y) hg₀ hε1
  refine ⟨min (min ε₀ (ε / C₀)) (min (δ₁ / 2) 1), lt_min hε1 (by positivity),
    fun {e he u} hu0 hu {v m n w D f μ c F} hF hc {V N s b} hV hs hb {L} hL hL1 hL2 => ?_⟩
  have hδ2 := min_le_left (min ε₀ (ε / C₀)) (min (δ₁ / 2) 1)
  have hδ3 := (min_le_right (min ε₀ (ε / C₀)) (min (δ₁ / 2) 1)).trans (min_le_left _ _)
  have hδ4 := (min_le_right (min ε₀ (ε / C₀)) (min (δ₁ / 2) 1)).trans (min_le_right _ _)
  have hδ0 : 0 < min (min ε₀ (ε / C₀)) (min (δ₁ / 2) 1) := lt_min hε1 (by positivity)
  generalize min (min ε₀ (ε / C₀)) (min (δ₁ / 2) 1) = δ at *
  have hμ := norm_pos_iff.2 hF.rate_ne_zero
  have hf := hF.isFlatRegion
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) := contMDiff_direction he u hu hu0
  have hn1 (y : Y) : direction he u y ⬝ᵥ direction he u y = 1 :=
    dotProduct_direction_self he u (hu0 y)
  have hcμ (t : ℝ) {δ' : ℝ} (h : δ ≤ δ') : |deriv c t| ≤ δ' * ‖μ‖ :=
    (hc t).trans (mul_le_mul_of_nonneg_right h hμ.le)
  -- the perturbation in the coordinates
  let T (p : ℝ × ℂ) : ℝ × ℂ := (p.1, -p.2)
  have hT : Continuous T := by fun_prop
  have hc' : Continuous (deriv c) := (contDiff_infty_iff_deriv.1 hF.contDiff).2.continuous
  let K (q : ℝ × ℂ) : Fin 3 → ℝ := c q.1 • v + (2 * I * acrossField c μ q).re • m +
    (2 * I * acrossField c μ q).im • (v ⨯₃ m)
  have hFK {p : ℝ × ℂ} (hp : p ∈ D) : F (f p) = K p := hF.field_apply p hp
  have hK : ContDiff ℝ ∞ K := contDiff_field hF.contDiff v m μ
  have hKK (q : ℝ × ℂ) : K (T q) ⬝ᵥ K (T q) = K q ⬝ᵥ K q := by
    have h1 : imQ (K (T q)) = -(imQ v * imQ (K q) * imQ v) := hf.imQ_field_neg c μ q
    rw [← norm_imQ_sq, ← norm_imQ_sq, h1, norm_neg, norm_mul, norm_mul,
      norm_imQ hf.dotProduct_line, one_mul, mul_one]
  have hKT (q : ℝ × ℂ) (h : K q ≠ 0) : K (T q) ≠ 0 := fun h3 =>
    h (dotProduct_self_eq_zero.1 ((hKK q).symm.trans (by rw [h3, zero_dotProduct])))
  let G : Set (ℝ × ℂ) := D ∩ ({p | K p ≠ 0} ∩
    ({p | c p.1 * |deriv c p.1| < 2 * δ * (‖μ‖ ^ 2 * ‖p.2‖)} ∪ ({p | c p.1 < 0} ∪
      ({p | ∀ᶠ t in 𝓝 p.1, c t = 1} ∩ {p | ∀ᶠ q in 𝓝 p, IsLocalStart he u V N s b (f q)}))))
  have hG : IsOpen G := by
    have h1 := hF.contDiff.continuous
    exact hf.isOpen.inter ((isOpen_ne_fun hK.continuous continuous_const).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).union
        ((isOpen_lt (by fun_prop) continuous_const).union
          ((isOpen_setOfPred_eventually_nhds.preimage continuous_fst).inter
            isOpen_setOfPred_eventually_nhds))))
  have hLG : L ∪ T '' L ⊆ G ∩ T ⁻¹' G := by
    have h1 {p : ℝ × ℂ} (hp : p ∈ L) : p ∈ G ∧ T p ∈ G := by
      obtain ⟨h2, h3, h4, h5⟩ := hL1 p hp
      have h6 : K p ≠ 0 := by rwa [← hFK h2]
      rcases eq_or_ne p.2 0 with h0 | h0
      · have h7 : T p = p := Prod.ext rfl (by simp [T, h0])
        have h8 : p ∈ G := ⟨h2, h6, .inr ((hL2 p hp h0).imp_right fun h9 =>
          ⟨h9.1, (hf.contMDiffAt h2).continuousAt.eventually h9.2.eventually⟩)⟩
        exact ⟨h8, h7.symm ▸ h8⟩
      · have h7 : c p.1 * |deriv c p.1| < 2 * δ * (‖μ‖ ^ 2 * ‖p.2‖) := by
          have := norm_pos_iff.2 h0
          have : 0 < δ * (‖μ‖ ^ 2 * ‖p.2‖) := by positivity
          linarith
        exact ⟨⟨h2, h6, .inl h7⟩, h3, hKT p h6, .inl (by simpa [T] using h7)⟩
    have h2 (p : ℝ × ℂ) : T (T p) = p := by simp [T]
    rintro _ (hp | ⟨p, hp, rfl⟩)
    · exact h1 hp
    · exact ⟨(h1 hp).2, by rw [mem_preimage, h2]; exact (h1 hp).1⟩
  -- the data on this set
  have hst {p : ℝ × ℂ} (hp : p ∈ G) : 0 < N (f p) ∧ F (f p) = N (f p) • V (f p) ∧
      V (f p) ⬝ᵥ V (f p) = 1 ∧
      s (f p) = ‖μ‖⁻¹ • alphaPart (V (f p)) n (-(imQ m * w * lineValue n (μ / ‖μ‖))) ∧
      b (f p) = (2 * ‖μ‖) • betaPart (V (f p)) n (-(imQ m * w * lineValue n (μ / ‖μ‖))) := by
    obtain ⟨h1, h2, h3⟩ := hV (f p) (by rw [hFK hp.1]; exact hp.2.1)
    exact ⟨h1, h2, h3, by rw [hs, hF.direction_eq p hp.1], by rw [hb, hF.direction_eq p hp.1]⟩
  have hs0 {p : ℝ × ℂ} (hp : p ∈ G) (h0 : s (f p) = 0) : p.2 = 0 ∧ 0 < c p.1 := by
    obtain ⟨h1, h2, h3, h4, -⟩ := hst hp
    obtain ⟨h5, h6, -⟩ := norm_le_mul_norm_section hF hp.1
      ((hcμ p.1 hδ4).trans_eq (one_mul _)) h1 h2 h3 h4
    rw [h0, norm_zero, mul_zero] at h5
    exact ⟨norm_le_zero_iff.1 h5, h6 h0⟩
  have hFs {p : ℝ × ℂ} (hp : p ∈ D) : ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F (f p) :=
    (hf.contMDiffAt_of_steady (he := he) hp (g := fun _ => F) (G := K)
      (eventually_of_mem (hf.isOpen.mem_nhds hp) fun q hq _ => hFK hq) hK.contDiffAt 0).comp (f p)
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hloc {p : ℝ × ℂ} (hp : p ∈ G) : IsLocalStart he u V N s b (f p) := by
    by_cases h0 : s (f p) = 0
    · obtain ⟨h1, h2⟩ := hs0 hp h0
      rcases hp.2.2 with h3 | h3 | h3
      · have h4 : c p.1 * |deriv c p.1| < 2 * δ * (‖μ‖ ^ 2 * ‖p.2‖) := h3
        rw [h1, norm_zero, mul_zero, mul_zero] at h4
        exact absurd h4 (mul_nonneg h2.le (abs_nonneg _)).not_gt
      · exact absurd h2 (not_lt.2 (le_of_lt h3))
      · exact h3.2.self_of_nhds
    · rw [funext hs] at h0
      rw [funext hs, funext hb]
      refine isLocalStart_of_ne_zero hn hn1 (F := F) ?_ ?_ _ _ h0
      · rw [← (hf.isLocalDiffeomorphAt (he := he) hp.1).map_nhds_eq', eventually_map]
        exact eventually_of_mem (hf.isOpen.mem_nhds hp.1) fun q hq => hFs hq
      · refine ((hFs hp.1).continuousAt.eventually_ne (y := 0) ?_).mono hV
        rw [hFK hp.1]
        exact hp.2.1
  -- a compact neighbourhood
  obtain ⟨E, hE, hLE, hEG⟩ := exists_compact_between (hL.union (hL.image hT))
    (hG.inter (hG.preimage hT)) hLG
  let S : Set (ℝ × ℂ) := interior E ∩ T ⁻¹' interior E
  have hS : IsOpen S := isOpen_interior.inter (isOpen_interior.preimage hT)
  have hSE : S ⊆ E := fun p hp => interior_subset hp.1
  have hSt (t : ℝ) (z : ℂ) (h : (t, z) ∈ S) : (t, -z) ∈ S := ⟨h.2, by simpa [T] using h.1⟩
  have hLS : L ⊆ S := fun p hp => ⟨hLE (.inl hp), hLE (.inr ⟨p, hp, rfl⟩)⟩
  have hED : E ⊆ D := fun p hp => (hEG hp).1.1
  have hSD := hSE.trans hED
  have hE1 (p) (hp : p ∈ E) : c p.1 * |deriv c p.1| ≤ δ₁ * (‖μ‖ ^ 2 * ‖p.2‖) := by
    have h1 : 0 ≤ δ₁ * (‖μ‖ ^ 2 * ‖p.2‖) := by positivity
    rcases (hEG hp).1.2.2 with h3 | h3 | h3
    · exact (le_of_lt h3).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_lt h3) (abs_nonneg _)).trans h1
    · have h4 : deriv c p.1 = 0 := by
        rw [EventuallyEq.deriv_eq (f := fun _ => 1) h3.1, deriv_const]
      rwa [h4, abs_zero, mul_zero]
  have hE2 (p) (hp : p ∈ E) (h0 : p.2 = 0) : c p.1 < 0 ∨ ∀ᶠ t in 𝓝 p.1, c t = 1 := by
    rcases (hEG hp).1.2.2 with h3 | h3 | h3
    · refine .inl (not_le.1 fun h4 => ?_)
      have h5 : c p.1 * |deriv c p.1| < 2 * δ * (‖μ‖ ^ 2 * ‖p.2‖) := h3
      rw [h0, norm_zero, mul_zero, mul_zero] at h5
      exact absurd h5 (mul_nonneg h4 (abs_nonneg _)).not_gt
    · exact .inl h3
    · exact .inr h3.1
  obtain ⟨C, hC, HC⟩ := exists_error_le_of_isCompact hn hn1 hg₀ hF hE hED
    (fun p hp => ⟨(hst (hEG hp).1).1, (hst (hEG hp).1).2.1, (hst (hEG hp).1).2.2.1,
      (hst (hEG hp).1).2.2.2.1⟩) (fun t => (hcμ t hδ4).trans_eq (one_mul _))
        fun p hp => hloc (hEG hp).1
  obtain ⟨ρ₁, h₁⟩ := H₁ hF (fun t => hcμ t (by linarith)) hS hSE hE hED hE1 hE2 (v' := fun _ => V)
    (d := fun _ y => (N y)⁻¹ • fieldCurvature he u V N y) (l := fun _ => N) (σ := fun _ => s)
    (P := 0) (B := fun _ => b) (fun t => by
      refine eventually_of_mem (hG.mem_nhdsSet.2 fun p hp => (hEG hp).1) fun p hp => ?_
      obtain ⟨k1, k2, k3, k4, k5⟩ := hst hp
      exact ⟨k1, k2, k3, rfl, k4, k5⟩) ⟨C, fun t p hp => (HC p hp).1⟩
  obtain ⟨C₂, ρ₂, h₀⟩ := H₀ hu hu0 hF hε1 (min_le_left _ _) (fun t => hcμ t hδ2) hS hSD hSt hL hLS
    (fun p hp h0 => (hE2 p (hSE hp) h0).elim (fun h => h.ne) fun h => by
      rw [h.self_of_nhds]
      exact one_ne_zero) C
  -- the half turn
  have hN (t : ℝ) (z : ℂ) (hz : (t, z) ∈ S) : N (f (t, -z)) = N (f (t, z)) := by
    have h1 {p : ℝ × ℂ} (hp : p ∈ S) : 0 < N (f p) ∧ N (f p) ^ 2 = K p ⬝ᵥ K p := by
      obtain ⟨k1, k2, k3, -⟩ := hst (hEG (hSE hp)).1
      refine ⟨k1, ?_⟩
      rw [← hFK (hSD hp), k2, smul_dotProduct, dotProduct_smul, k3]
      simp [sq]
    refine (sq_eq_sq₀ (h1 (hSt t z hz)).1.le (h1 hz).1.le).1 ?_
    rw [(h1 (hSt t z hz)).2, (h1 hz).2]
    exact hKK (t, z)
  have hd (t : ℝ) (z : ℂ) (hz : (t, z) ∈ S) :
      imQ ((N (f (t, -z)))⁻¹ • fieldCurvature he u V N (f (t, -z))) =
        -(imQ v * imQ ((N (f (t, z)))⁻¹ • fieldCurvature he u V N (f (t, z))) * imQ v) := by
    have h1 (r : ℝ) (x : Fin 3 → ℝ) : imQ (r • x) = r • imQ x := map_smul imQCLM r x
    rw [h1, h1, hN t z hz, turn_fieldCurvature hn hn1 hg₀ hF hS hSD hSt
      (fun p hp => hst (hEG (hSE hp)).1) (fun p hp => hloc (hEG (hSE hp)).1)
      (fun p hp h => (hs0 (hEG (hSE hp)).1 h).1) hz, mul_smul_comm, smul_mul_assoc, smul_neg]
  refine ⟨2 * |C₂| + C, max (max 1 C) (max ρ₁ ρ₂), fun ρ hρ => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρC⟩, hρ2, hρ3⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  choose g hg using fun t => exists_isPotential (κ := 1 / 2) (m := ρ ^ 2 * μ) (by norm_num)
    (mul_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.2 hρ0.ne')) hF.rate_ne_zero) (ρ ^ 2 * c t)
  have h2 := h₁ ρ hρ2 hg
  obtain ⟨A, φ, h3, h4, h5⟩ := h₀ ρ hρ3 (g := g) (A := staticForm he u g₀ ρ V N s)
    (φ := staticSpinor (1 / 2) g₀ ρ V (fun y => (N y)⁻¹ • fieldCurvature he u V N y) N s b)
    (fun p hp => ((HC p (hSE hp)).2 ρ hρC).1)
    { h2 with exists_pair := fun _ p hp => h2.exists_pair 0 p hp }
    (fun t z hz => (turn_static hg₀ hF hS hSD hSt (fun p hp => hst (hEG (hSE hp)).1) hd hρ0 hz).imp
      id And.left) fun p hp => ((HC p (hSE hp)).2 ρ hρC).2.1
  have h6 : C₀ * min ε₀ (ε / C₀) ≤ ε :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le).trans_eq (mul_div_cancel₀ _ hC₀.ne')
  refine ⟨g, A, φ, fun p hp => ⟨(h3 p hp).1, (h3 p hp).2.1, (h3 p hp).2.2.2⟩,
    { h4 with
      abs_deriv_le := fun t => (h4.abs_deriv_le t).trans (by gcongr)
      exists_pair := fun t p hp => (h4.exists_pair t p hp).imp fun x => .imp fun y h =>
        ⟨h.1, h.2.1.trans (by gcongr), h.2.2.trans (by gcongr)⟩ }, fun p hp => ?_⟩
  have h7 : C₂ * ρ⁻¹ * (((1 + ρ * ‖p.2‖) ^ 3)⁻¹ + ρ⁻¹) ≤ 2 * |C₂| / ρ := by
    have h8 : ((1 + ρ * ‖p.2‖) ^ 3)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
    have h9 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ1
    calc C₂ * ρ⁻¹ * (((1 + ρ * ‖p.2‖) ^ 3)⁻¹ + ρ⁻¹)
        ≤ |C₂| * ρ⁻¹ * (1 + 1) := by gcongr; exact le_abs_self _
      _ = _ := by ring
  have h8 := (h5 p hp).trans h7
  refine ⟨?_, ?_⟩
  · refine ((le_add_of_nonneg_right (norm_nonneg _)).trans h8).trans ?_
    gcongr
    linarith
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (staticSpinor (1 / 2) g₀ ρ V
      (fun y => (N y)⁻¹ • fieldCurvature he u V N y) N s b (f p)) _).trans ?_
    rw [add_div]
    exact add_le_add ((le_add_of_nonneg_left (norm_nonneg _)).trans h8)
      ((HC p (hSE (hLS hp))).2 ρ hρC).2.2

end SeibergWitten.ZeroLine
