/-
The part of type (0, 2) of the curvature of a solution in coordinates.
-/
import Canon.Lemmas.Analysis.FieldParts
import Canon.Lemmas.SeibergWitten.LargeField.WeakTorsion
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxTrace

/-!
# The torsion of a solution in coordinates

The curvature of a solution of the Seiberg-Witten equations with the perturbation `r v` is nearly of
type `(1, 1)` for the almost complex structure given by `v`. The other part is a linear function of
the components of the spinor that are orthogonal to `v`. In an integral against a test function it
is bounded in terms of the test function, except near the zeros.

## Main result

* `SeibergWitten.VortexPosition.exists_abs_integral_curvature_sub_le`
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set
open SeibergWitten.LargeField FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Quaternion Topology RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexPosition

open VortexSurface (leftMul)

section Algebra

variable {v : Fin 3 → ℝ}

/-- The difference of the values of the self-dual part `P` on two pairs of vectors. -/
def torsion (v : Fin 3 → ℝ) (ζ P : ℍ[ℝ]) : ℝ :=
  ⟪P, -(imQ v * ζ * imQ v) - ζ⟫

/-- The component along `v` does not count. -/
theorem torsion_imQ (hv : v ⬝ᵥ v = 1) (ζ : ℍ[ℝ]) (s : Fin 3 → ℝ) : torsion v ζ (imQ s) =
    ∑ j, (s ⬝ᵥ (Pi.single j 1 - v j • v)) * torsion v ζ (imQ (Pi.single j 1)) := by
  have h1 (s : Fin 3 → ℝ) : torsion v ζ (imQ s) = ∑ j, s j * torsion v ζ (imQ (Pi.single j 1)) := by
    have h2 : imQ s = ∑ j, s j • imQ (Pi.single j 1) := by
      ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    simp only [torsion]
    rw [h2, sum_inner]
    exact Finset.sum_congr rfl fun j _ => real_inner_smul_left _ _ _
  have h2 : torsion v ζ (imQ v) = 0 := by
    have h3 := inner_imQ_mul v (imQ v) (ζ * imQ v)
    have h4 := inner_mul_imQ v 1 ζ
    rw [imQ_mul_self_of_dotProduct_self hv, inner_neg_left] at h3
    rw [one_mul] at h4
    rw [torsion, inner_sub_right, inner_neg_right, mul_assoc]
    linarith
  rw [h1] at h2
  simp only [dotProduct_sub, dotProduct_smul, dotProduct_single, mul_one, sub_mul, smul_eq_mul,
    Finset.sum_sub_distrib, mul_right_comm _ (s ⬝ᵥ v), ← Finset.sum_mul, h2, zero_mul, sub_zero]
  exact h1 s

/-- The torsion of a two-form that is given by its self-dual and anti-self-dual part. -/
theorem abs_form_sub_torsion_le (hv : v ⬝ᵥ v = 1) {P D : ℍ[ℝ]} {F : ℂ × ℂ →L[ℝ] ℍ[ℝ]}
    {T : ℂ × ℂ →L[ℝ] ℂ × ℂ} {w : ℂ × ℂ → ℂ × ℂ → ℝ} {E : ℝ}
    (hw : ∀ x y, |w x y - (⟪P, F y * star (F x)⟫ + ⟪D, star (F x) * F y⟫) / 4| ≤ E * ‖x‖ * ‖y‖)
    (hE : 0 ≤ E) (hFT : ∀ x, F (T x) = imQ v * F x) (hT : ∀ x, ‖T x‖ ≤ 2 * ‖x‖) (x y : ℂ × ℂ) :
    |w (T x) (T y) - w x y - torsion v (F y * star (F x)) P / 4| ≤ 5 * E * ‖x‖ * ‖y‖ := by
  have h1 := abs_le.1 (hw x y)
  have h2 := abs_le.1 (hw (T x) (T y))
  have h3 : imQ v * F y * star (imQ v * F x) = -(imQ v * (F y * star (F x)) * imQ v) := by
    rw [star_mul, star_imQ]
    noncomm_ring
  rw [hFT, hFT, star_imQ_mul_mul hv, h3] at h2
  have h5 : E * ‖T x‖ * ‖T y‖ ≤ E * (2 * ‖x‖) * (2 * ‖y‖) := by
    gcongr
    exacts [hT x, hT y]
  rw [torsion, inner_sub_right, abs_le]
  constructor <;> linarith

end Algebra

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {Φ : ℂ × ℂ → ℝ × Y}
  {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {M V : Set (ℂ × ℂ)} (hM : IsCompact M) (hMV : M ⊆ V)
  (hV : IsOpen V) (hΦ : IsBox (leftMul he v) V Φ J)

omit [CompactSpace Y] [T2Space Y] in
include hdir hΦ in
/-- The components of the vector of a spinor are smooth. -/
theorem contDiffOn_spinorVector {q : Y → Fin 3 → ℝ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ q)
    {z : ℝ → MonopoleFloer.Field Y} (hz : MonopoleFloer.IsSmoothFamily z) (r : ℝ) :
    ContDiffOn ℝ ∞ (fun p => r * (spinorVector (direction he u (Φ p).2) ((z (Φ p).1).2 (Φ p).2) ⬝ᵥ
      q (Φ p).2)) V := by
  have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  have hq' (k : Fin 3) : IsSmoothFunctionFamily fun (_ : ℝ) y => q y k :=
    LargeField.isSmoothFunctionFamily_const (contMDiff_pi_space.1 hq k)
  exact contDiffOn_comp_box (f := fun t y => r * (spinorVector (direction he u y) ((z t).2 y) ⬝ᵥ
    q y)) ((IsSmoothFunctionFamily.sum fun k => (isSmoothFunctionFamily_spinorVector (he := he) hdir
      hφ k).smul (hq' k)).const_smul r) hΦ.contMDiffOn

omit [CompactSpace Y] [T2Space Y] in
include hMV hV hΦ in
/-- The part of type `(0, 2)` of a curvature is continuous. -/
theorem continuousOn_curvature_sub {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hA : ContDiffOn ℝ ∞ A V)
    (x y : ℂ × ℂ) : ContinuousOn
      (fun p => connectionCurvature A p (J p x) (J p y) - connectionCurvature A p x y) M := by
  have h1 w : ContinuousOn (fun p => J p w) M :=
    (hΦ.contDiffOn.continuousOn.mono hMV).clm_apply continuousOn_const
  have h2 : ContinuousOn (fderiv ℝ A) M :=
    (hA.continuousOn_fderiv_of_isOpen hV (by simp)).mono hMV
  exact (((h2.clm_apply (h1 x)).clm_apply (h1 y)).sub ((h2.clm_apply (h1 y)).clm_apply
    (h1 x))).sub (((h2.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
      ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const))

include hdir hn hv hv1 hb hM hMV hV hΦ

/-- A component of the spinor that is orthogonal to `v` in an integral against a test function. -/
theorem exists_abs_integral_mul_spinorVector_le {q : Y → Fin 3 → ℝ}
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ q) (hqv : ∀ y, q y ⬝ᵥ v y = 0) (L : ℝ) {k : ℂ × ℂ → ℝ}
    (hk : ContDiffOn ℝ ∞ k V) : ∃ K, 0 < K ∧ ∀ K' r, K ≤ K' → K' ≤ r → ∀ z B,
      IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
      (∀ t y, gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ≤ B) →
      (∀ t y k, |MonopoleFloer.starCurvature he u (z t).1 y k| ≤ L * r) →
      ∀ h : ℂ × ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ M →
        |∫ p, h p * (k p * (r * (spinorVector (direction he u (Φ p).2) ((z (Φ p).1).2 (Φ p).2) ⬝ᵥ
          q (Φ p).2)))| ≤ K * ∫ p, (|h p| + (‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) *
            (1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 + K' / r)) := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨K₀, hK₀, h0⟩ := exists_spinorVector_eq_sum hdir hn hv hv1 hb hq hqv L
  obtain ⟨C, hC, h1⟩ := FieldParts.exists_abs_integral_mul_le (μ := volume) hV
    (fun i => contDiffOn_boxFrame he hΦ hV i) hk hM hMV
  refine ⟨(1 + C) * K₀, by positivity, fun K r hK' hr z B hz hB hB' hF h hh hhM => ?_⟩
  have hK : K₀ ≤ K := (le_mul_of_one_le_left hK₀.le (by linarith)).trans hK'
  have hr0 : 0 < r := hK₀.trans_le (hK.trans hr)
  obtain ⟨a, c, ha, hc, hac⟩ := h0 r (hK.trans hr) z B hz hB hB' hF
  have hα := isSmoothFunctionFamily_norm_sq (isSmoothFunctionFamily_alphaPath hdir hv hz.smooth)
  have hm p : 1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 + K₀ / r ≤
      1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 + K / r := by gcongr
  refine (h1 h _ (fun i p => c i (Φ p).1 (Φ p).2)
    (fun p => 1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 + K / r) _ K₀ hh hhM
    (contDiffOn_comp_box ha hΦ.contMDiffOn) (fun i => contDiffOn_comp_box (hc i) hΦ.contMDiffOn)
    (((contDiffOn_const.sub (contDiffOn_comp_box hα hΦ.contMDiffOn)).add
      contDiffOn_const).continuousOn.mono hMV) ((contDiffOn_spinorVector
        hdir hΦ hq hz.smooth r).continuousOn.mono hMV) hK₀ fun p hp => ?_).trans ?_
  · obtain ⟨h2, h3, h4⟩ := hac (Φ p).1 (Φ p).2
    refine ⟨h2.trans (mul_le_mul_of_nonneg_left (hm p) hK₀.le),
      fun i => (h3 i).trans (mul_le_mul_of_nonneg_left (hm p) hK₀.le), ?_, ?_⟩
    · have h5 : K / r ≤ 1 := (div_le_one hr0).2 hr
      linarith [sq_nonneg ‖alphaPath he u v z (Φ p).1 (Φ p).2‖]
    · have h5 i : pathDeriv e i (pathDeriv e i a) (Φ p).1 (Φ p).2 = fderiv ℝ
          (fun q => fderiv ℝ (fun p => a (Φ p).1 (Φ p).2) q (boxFrame he Φ i q)) p
            (boxFrame he Φ i p) :=
        pathDeriv_box hΦ hV (ha.pathDeriv he i)
          (fun q hq => pathDeriv_box hΦ hV ha (fun _ _ => rfl) hq i) (hMV hp) i
      have h6 i : pathDeriv e i (c i) (Φ p).1 (Φ p).2 = fderiv ℝ
          (fun p => c i (Φ p).1 (Φ p).2) p (boxFrame he Φ i p) :=
        pathDeriv_box hΦ hV (hc i) (fun _ _ => rfl) (hMV hp) i
      simpa only [h5, h6] using h4
  · gcongr
    · exact integral_nonneg fun p => add_nonneg (abs_nonneg _) (mul_nonneg (by positivity)
        ((nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hac (Φ p).1 (Φ p).2).1) hK₀).trans
          (hm p)))
    · linarith

/-- The part of type `(0, 2)` of the curvature on two vectors. -/
theorem exists_abs_integral_curvature_sub_le_of_vectors {q : ℂ × ℂ → ℍ[ℝ]}
    (hq' : ContDiffOn ℝ ∞ q V) (hq1 : ∀ p ∈ V, ‖q p‖ = 1) {U : Set (ℂ × ℂ)} (hU : U ⊆ M)
    (hJ : ∀ p ∈ U, ∀ x, ‖J p x‖ ≤ 2 * ‖x‖) (L : ℝ) (x y : ℂ × ℂ) :
    ∃ K, 0 < K ∧ ∀ K' r, K ≤ K' → K' ≤ r → ∀ z B A, A = lineConnection he u (fun t => (z t).1) Φ q →
      IsPath he u v b r z → (∀ t y, ‖(z t).2 y‖ ≤ B) →
      (∀ t y, gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ≤ B) →
      (∀ t y k, |MonopoleFloer.starCurvature he u (z t).1 y k| ≤ L * r) →
      ∀ h : ℂ × ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ U →
        |∫ p, h p * (connectionCurvature A p (J p x) (J p y) - connectionCurvature A p x y)| ≤
          K * ∫ p, (|h p| + (‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) *
            (1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 + K' / r)) := by
  obtain ⟨E, hE, h1⟩ :=
    exists_abs_connectionCurvature_sub_le hdir hn hM hMV hV hΦ.contMDiffOn hq' hq1
  obtain ⟨κ, hκ, h2⟩ := exists_norm_sq_spinor_le hdir hn hv hv1 hb
  have hvj j := contMDiff_pi_space.1 hv j
  have hq j : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => Pi.single j 1 - v y j • v y :=
    contMDiff_const.sub ((hvj j).smul hv)
  have hqv j y : (Pi.single j 1 - v y j • v y) ⬝ᵥ v y = 0 := by
    rw [sub_dotProduct, smul_dotProduct, hv1, single_dotProduct]
    simp
  set F := boxQuaternion he Φ
  set k : Fin 3 → ℂ × ℂ → ℝ := fun j p =>
    torsion (v (Φ p).2) (F p y * star (F p x)) (imQ (Pi.single j 1)) / 4
  have hF : ContDiffOn ℝ ∞ F V := contDiffOn_boxQuaternion hV hΦ
  have hvΦ : ContDiffOn ℝ ∞ (fun p => imQ (v (Φ p).2)) V := contDiffOn_comp_box
    (f := fun _ y => imQ (v y)) (LargeField.isSmoothFunctionFamily_const
      (imQCLM.contMDiff.comp hv)) hΦ.contMDiffOn
  have hk j : ContDiffOn ℝ ∞ (k j) V := by
    have h3 : ContDiffOn ℝ ∞ (fun p => F p y * star (F p x)) V :=
      (hF.clm_apply contDiffOn_const).mul (starQuaternionCLM.contDiff.comp_contDiffOn
        (hF.clm_apply contDiffOn_const))
    exact (contDiffOn_const.inner ℝ (((hvΦ.mul h3).mul hvΦ).neg.sub h3)).div_const 4
  choose K hK h3 using fun j =>
    exists_abs_integral_mul_spinorVector_le hdir hn hv hv1 hb hM hMV hV hΦ (hq j) (hqv j) L (hk j)
  have hbq j : ContDiffOn ℝ ∞ (fun p => b (Φ p).2 ⬝ᵥ (Pi.single j 1 - v (Φ p).2 j • v (Φ p).2)) V :=
    contDiffOn_comp_box (f := fun _ y => b y ⬝ᵥ (Pi.single j 1 - v y j • v y))
      (IsSmoothFunctionFamily.sum fun i => (LargeField.isSmoothFunctionFamily_const
        ((contMDiff_pi_space.1 hb i).mul (contMDiff_pi_space.1 (hq j) i)))) hΦ.contMDiffOn
  obtain ⟨β, hβ⟩ := hM.exists_bound_of_continuousOn
    (f := fun p => ∑ j, (b (Φ p).2 ⬝ᵥ (Pi.single j 1 - v (Φ p).2 j • v (Φ p).2)) * k j p)
    ((ContDiffOn.sum fun j _ => (hbq j).mul (hk j)).continuousOn.mono hMV)
  have hR : 0 ≤ 5 * E * ‖x‖ * ‖y‖ + |β| := by positivity
  have hK0 : 0 ≤ ∑ j, K j := Finset.sum_nonneg fun j _ => (hK j).le
  have hKj j : K j ≤ ∑ j, K j := Finset.single_le_sum (fun j _ => (hK j).le) (Finset.mem_univ j)
  refine ⟨κ + ∑ j, K j + (5 * E * ‖x‖ * ‖y‖ + |β|), by positivity,
    fun K' r hK' hr z B A hA hz hB hB' hL h hh hhU => ?_⟩
  have hr0 : 0 < r := by linarith
  set D : ℂ × ℂ → ℝ := fun p =>
    connectionCurvature A p (J p x) (J p y) - connectionCurvature A p x y
  set σ : Fin 3 → ℂ × ℂ → ℝ := fun j p =>
    r * (spinorVector (direction he u (Φ p).2) ((z (Φ p).1).2 (Φ p).2) ⬝ᵥ
      (Pi.single j 1 - v (Φ p).2 j • v (Φ p).2))
  have h4 p (hp : p ∈ U) : |D p - ∑ j, k j p * σ j p| ≤ 5 * E * ‖x‖ * ‖y‖ + |β| := by
    have h5 := abs_form_sub_torsion_le (hv1 (Φ p).2) (h1 (fun t => (z t).1) hz.smooth.1 p (hU hp))
      hE (boxQuaternion_apply hΦ (hMV (hU hp))) (hJ p hp) x y
    rw [selfDual_eq hz, torsion_imQ (hv1 _), ← hA, Finset.sum_div] at h5
    have h7 : ∑ j, ((r • (spinorVector (direction he u (Φ p).2) ((z (Φ p).1).2 (Φ p).2) -
        v (Φ p).2) + b (Φ p).2) ⬝ᵥ (Pi.single j 1 - v (Φ p).2 j • v (Φ p).2)) *
          torsion (v (Φ p).2) (F p y * star (F p x)) (imQ (Pi.single j 1)) / 4 =
        ∑ j, k j p * σ j p +
          ∑ j, (b (Φ p).2 ⬝ᵥ (Pi.single j 1 - v (Φ p).2 j • v (Φ p).2)) * k j p := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h8 := hqv j (Φ p).2
      rw [dotProduct_comm] at h8
      rw [add_dotProduct, smul_dotProduct, sub_dotProduct, h8, sub_zero, smul_eq_mul]
      simp only [k, σ]
      ring
    rw [h7] at h5
    have h8 := abs_le.1 ((hβ p (hU hp)).trans (le_abs_self β))
    have h9 := abs_le.1 h5
    rw [abs_le]
    constructor <;> linarith
  have hhM := hhU.trans hU
  have e0 p (hp : p ∉ M) : h p = 0 := (FieldParts.eq_zero_of_notMem hhM hp).1
  have hD : ContinuousOn D M := continuousOn_curvature_sub hMV hV hΦ (hA ▸
    contDiffOn_lineConnection (a := fun t => (z t).1) hdir hV hΦ.contMDiffOn hq' hz.smooth.1) x y
  have i1 : Integrable fun p => h p * D p := FieldParts.integrable_of_eq_zero hM
    (hh.continuous.continuousOn.mul hD) fun p hp => by rw [e0 p hp, zero_mul]
  have i2 j : Integrable fun p => h p * (k j p * σ j p) := FieldParts.integrable_of_eq_zero hM
    (hh.continuous.continuousOn.mul (((hk j).continuousOn.mono hMV).mul
      ((contDiffOn_spinorVector hdir hΦ (hq j) hz.smooth r).continuousOn.mono hMV)))
      fun p hp => by rw [e0 p hp, zero_mul]
  set m : ℂ × ℂ → ℝ := fun p => 1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 + K' / r
  have hm : ContinuousOn m M := (((contDiffOn_const.sub (contDiffOn_comp_box
    (isSmoothFunctionFamily_norm_sq (isSmoothFunctionFamily_alphaPath hdir hv hz.smooth))
      hΦ.contMDiffOn)).add contDiffOn_const).continuousOn.mono hMV)
  have hm0 p : 0 ≤ m p := by
    have h5 := h2 r hr0 z B hz hB (Φ p).1 (Φ p).2
    rw [norm_sq_spinor_eq hn hv1] at h5
    have h6 : κ / r ≤ K' / r := by gcongr; linarith
    simp only [m]
    linarith [sq_nonneg ‖betaPath he u v z (Φ p).1 (Φ p).2‖]
  set N : ℂ × ℂ → ℝ := fun p => |h p| + (‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) * m p
  have iN : Integrable N := FieldParts.integrable_add_mul hM hh hhM hm
  have h5 : |∫ p, (h p * D p - ∑ j, h p * (k j p * σ j p))| ≤
      (5 * E * ‖x‖ * ‖y‖ + |β|) * ∫ p, N p := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (iN.const_mul _) (.of_forall fun p => ?_)
    have h6 : |h p| ≤ N p := le_add_of_nonneg_right (mul_nonneg (by positivity) (hm0 p))
    rw [← Finset.mul_sum, ← mul_sub, norm_mul, mul_comm]
    by_cases hp : p ∈ U
    · exact mul_le_mul (h4 p hp) h6 (norm_nonneg _) hR
    · rw [(FieldParts.eq_zero_of_notMem hhU hp).1, norm_zero, mul_zero]
      exact mul_nonneg hR ((abs_nonneg _).trans h6)
  rw [integral_sub i1 (integrable_finsetSum _ fun j _ => i2 j),
    integral_finsetSum _ fun j _ => i2 j] at h5
  have h6 : |∑ j, ∫ p, h p * (k j p * σ j p)| ≤ (∑ j, K j) * ∫ p, N p := by
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
      h3 j K' r (by linarith [hKj j]) hr z B hz hB hB' hL h hh hhM)
  have h7 : 0 ≤ κ * ∫ p, N p := mul_nonneg hκ.le (integral_nonneg fun p =>
    add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (hm0 p)))
  rw [abs_le] at h5 h6 ⊢
  constructor <;> linarith

/-- **The part of type `(0, 2)`** of the curvature is bounded as a distribution, except near the
zeros, where it is a sum of derivatives of functions that are as small as `1 - |α|²`. -/
theorem exists_abs_integral_curvature_sub_le {q : ℂ × ℂ → ℍ[ℝ]} (hq : ContDiffOn ℝ ∞ q V)
    (hq1 : ∀ p ∈ V, ‖q p‖ = 1) {U : Set (ℂ × ℂ)} (hU : U ⊆ M)
    (hJ : ∀ p ∈ U, ∀ x, ‖J p x‖ ≤ 2 * ‖x‖) (L : ℝ) :
    ∃ K C, 0 ≤ K ∧ 0 ≤ C ∧ ∀ K' r, K ≤ K' → K' ≤ r → ∀ z B A,
      A = lineConnection he u (fun t => (z t).1) Φ q → IsPath he u v b r z →
      (∀ t y, ‖(z t).2 y‖ ≤ B) →
      (∀ t y, gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y ≤ B) →
      (∀ t y k, |MonopoleFloer.starCurvature he u (z t).1 y k| ≤ L * r) →
      ∀ h : ℂ × ℂ → ℝ, ContDiff ℝ ∞ h → tsupport h ⊆ U → ∀ x y,
        |∫ p, h p * (connectionCurvature A p (J p x) (J p y) - connectionCurvature A p x y)| ≤
          C * ‖x‖ * ‖y‖ * ∫ p, (|h p| + (‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) *
            (1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 + K' / r)) := by
  set b' := Module.finBasis ℝ (ℂ × ℂ)
  choose K hK h1 using fun l : Fin (Module.finrank ℝ (ℂ × ℂ)) × Fin (Module.finrank ℝ (ℂ × ℂ)) =>
    exists_abs_integral_curvature_sub_le_of_vectors hdir hn hv hv1 hb hM hMV hV hΦ hq hq1 hU hJ L
      (b' l.1) (b' l.2)
  set φ := fun i => (b'.coord i).toContinuousLinearMap
  have hKl l : K l ≤ ∑ l, K l := Finset.single_le_sum (fun l _ => (hK l).le) (Finset.mem_univ l)
  refine ⟨∑ l, K l, ∑ l, ‖φ l.1‖ * ‖φ l.2‖ * K l, Finset.sum_nonneg fun l _ => (hK l).le,
    Finset.sum_nonneg fun l _ => mul_nonneg (by positivity) (hK l).le,
    fun K' r hK' hr z B A hA hz hB hB' hL h hh hhU x y => ?_⟩
  have i1 x y : Integrable fun p => h p *
      (connectionCurvature A p (J p x) (J p y) - connectionCurvature A p x y) :=
    FieldParts.integrable_of_eq_zero hM (hh.continuous.continuousOn.mul
      (continuousOn_curvature_sub hMV hV hΦ (hA ▸ contDiffOn_lineConnection (a := fun t => (z t).1)
        hdir hV hΦ.contMDiffOn hq hz.smooth.1) x y))
      fun p hp => by rw [(FieldParts.eq_zero_of_notMem (hhU.trans hU) hp).1, zero_mul]
  let Ψ : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => ∫ p, h p *
      (connectionCurvature A p (J p x) (J p y) - connectionCurvature A p x y))
    (fun x x' y => by
      rw [← integral_add (i1 x y) (i1 x' y)]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [connectionCurvature, map_add, _root_.add_apply]
      ring)
    (fun c x y => by
      rw [smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [connectionCurvature, map_smul, _root_.smul_apply, smul_eq_mul]
      ring)
    (fun x y y' => by
      rw [← integral_add (i1 x y) (i1 x y')]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [connectionCurvature, map_add, _root_.add_apply]
      ring)
    (fun c x y => by
      rw [smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [connectionCurvature, map_smul, _root_.smul_apply, smul_eq_mul]
      ring)
  have h2 : Ψ x y = ∑ l : Fin (Module.finrank ℝ (ℂ × ℂ)) × Fin (Module.finrank ℝ (ℂ × ℂ)),
      φ l.1 x * φ l.2 y * Ψ (b' l.1) (b' l.2) := by
    have h3 x : Ψ x y = ∑ j, φ j y * Ψ x (b' j) := by
      conv_lhs => rw [← b'.sum_repr y, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    conv_lhs => rw [← b'.sum_repr x, map_sum, LinearMap.sum_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, h3, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  change |Ψ x y| ≤ _
  rw [h2, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul, abs_mul]
  refine (mul_le_mul (mul_le_mul ((φ l.1).le_opNorm x) ((φ l.2).le_opNorm y) (abs_nonneg _)
    (by positivity)) (h1 l K' r ((hKl l).trans hK') hr z B A hA hz hB hB' hL h hh hhU)
    (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

end SeibergWitten.VortexPosition
