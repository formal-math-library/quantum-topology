/-
The part of a solution along the vacuum in coordinates.
-/
import Canon.Lemmas.SeibergWitten.LargeField.LineCovariant
import Canon.Lemmas.SeibergWitten.LargeField.SpinorSeries
import Canon.Lemmas.SeibergWitten.MovingPath.Parts

/-!
# The part along the vacuum in coordinates

In coordinates the part of a solution along the vacuum is a complex function, once a unit section of
the line bundle of the vacuum is chosen.

## Main results

* `SeibergWitten.MovingPath.norm_fieldCoordinate`: its length.
* `SeibergWitten.MovingPath.covariantDeriv_fieldCoordinate`: its covariant derivative.
-/

open Complex EmbeddedContact Filter Manifold FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

/-- The product of a spinor with a spinor of the vacuum. -/
theorem spinorInner_alphaPart {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) {q : ℍ[ℝ]}
    (hq : imQ v * q = q * imQ n) (φ : ℍ[ℝ]) :
    spinorInner n (alphaPart v n φ) q = spinorInner n φ q := by
  have h1 {b : ℍ[ℝ]} (hb : imQ v * b = -(b * imQ n)) : ⟪b * imQ n, q⟫ = 0 := by
    have h2 := inner_mul_imQ n b q
    have h3 := inner_imQ_mul v b q
    rw [hb, hq, inner_neg_left] at h3
    linarith
  have h4 := imQ_mul_betaPart (φ := φ) hv hn
  have h5 := h1 h4
  have h6 := h1 (b := betaPart v n φ * imQ n) (by rw [← mul_assoc, h4, neg_mul])
  rw [mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one, inner_neg_left,
    neg_eq_zero] at h6
  conv_rhs => rw [← alphaPart_add_betaPart v n φ]
  rw [spinorInner_eq, spinorInner_eq, add_mul, inner_add_left, inner_add_left, h5, h6, add_zero,
    add_zero]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ}
  {z : ℝ → MonopoleFloer.Field Y} {V : Set (ℂ × ℂ)} {Φ : ℂ × ℂ → ℝ × Y} {q : ℂ × ℂ → ℍ[ℝ]}
  {p : ℂ × ℂ} (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hn in
theorem fieldCoordinate_eq (hv : v (Φ p).1 (Φ p).2 ⬝ᵥ v (Φ p).1 (Φ p).2 = 1)
    (hq : imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) :
    fieldCoordinate he u l z Φ q p = spinorInner (direction he u (Φ p).2)
      (alphaField he u v z (Φ p).1 (Φ p).2) (q p) / √(l (Φ p).1 (Φ p).2) := by
  rw [fieldCoordinate, alphaField, spinorInner_alphaPart hv (hn _) hq]

include hn in
/-- **The length of the coordinate.** -/
theorem norm_fieldCoordinate (hv : v (Φ p).1 (Φ p).2 ⬝ᵥ v (Φ p).1 (Φ p).2 = 1) (hq1 : ‖q p‖ = 1)
    (hq : imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) :
    ‖fieldCoordinate he u l z Φ q p‖ =
      ‖alphaField he u v z (Φ p).1 (Φ p).2‖ / √(l (Φ p).1 (Φ p).2) := by
  rw [fieldCoordinate_eq hn hv hq, norm_div, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    spinorInner_eq_spinorQuotient]
  exact congrArg (· / _) (norm_spinorQuotient (hn _) hq (imQ_mul_alphaPart hv (hn _)) hq1)

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V) (hq : ContDiffOn ℝ ∞ q V)
  (hl : IsSmoothFunctionFamily l) (hl0 : ∀ p ∈ V, 0 < l (Φ p).1 (Φ p).2)
  (hz : MonopoleFloer.IsSmoothFamily z)

include hdir hΦ hq hl hl0 hz in
/-- The coordinate is smooth. -/
theorem contDiffOn_fieldCoordinate : ContDiffOn ℝ ∞ (fieldCoordinate he u l z Φ q) V := by
  have h1 : ContDiffOn ℝ ∞ (fun p => (((√(l (Φ p).1 (Φ p).2))⁻¹ : ℝ) : ℂ)) V :=
    ofRealCLM.contDiff.comp_contDiffOn (((contDiffOn_family hl hΦ).sqrt fun p hp =>
      (hl0 p hp).ne').inv fun p hp => (Real.sqrt_pos.2 (hl0 p hp)).ne')
  refine ((contDiffOn_spinorQuotient (he := he) (u := u) hdir hΦ hq
    (contDiffOn_family (f := fun t => (z t).2) hz.2 hΦ)).mul h1).congr fun p _ => ?_
  rw [fieldCoordinate, spinorInner_eq_spinorQuotient, ofReal_inv, div_eq_mul_inv]

include hn hdir hΦ hq hl hl0 hz in
/-- **The covariant derivative of the coordinate.** -/
theorem covariantDeriv_fieldCoordinate (hV : IsOpen V) (hv : IsSmoothFunctionFamily v)
    (hv1 : ∀ p ∈ V, v (Φ p).1 (Φ p).2 ⬝ᵥ v (Φ p).1 (Φ p).2 = 1)
    (hq1 : ∀ p ∈ V, ‖q p‖ = 1 ∧
      imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) (hp : p ∈ V) (x : ℂ × ℂ) :
    covariantDeriv (lineConnection he u (fun t => (z t).1) Φ q) (fieldCoordinate he u l z Φ q) p x =
      spinorInner (direction he u (Φ p).2) (∑ i, boxComponent he Φ p i x •
        covariantPath he u (fun t => (z t).1) i (alphaField he u v z) (Φ p).1 (Φ p).2) (q p) /
          √(l (Φ p).1 (Φ p).2) - ((∑ i, boxComponent he Φ p i x * pathDeriv e i l (Φ p).1 (Φ p).2) /
            (2 * l (Φ p).1 (Φ p).2) : ℝ) * fieldCoordinate he u l z Φ q p := by
  have hVp := hV.mem_nhds hp
  have hα := isSmoothFunctionFamily_alphaField (he := he) (u := u) hdir hv hz
  have hΦp : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p :=
    (hΦ.contMDiffAt hVp).mdifferentiableAt (by simp)
  have h1 := covariantDeriv_spinorInner (v := fun _ => v (Φ p).1 (Φ p).2) (a := fun t => (z t).1)
    hdir hn hα (imQ_mul_alphaPart (hv1 p hp) (hn _)) hΦp ((hq.contDiffAt hVp).differentiableAt
      (by simp)) (eventually_of_mem hVp fun p hp => (hq1 p hp).1) (hq1 p hp).2 x
  have h2 : HasFDerivAt (fun q => (((√(l (Φ q).1 (Φ q).2)) : ℝ) : ℂ)) _ p :=
    ofRealCLM.hasFDerivAt.comp p ((hasFDerivAt_comp_box he hl hΦp).sqrt (hl0 p hp).ne')
  have h3 := (((contDiffOn_fieldCoordinate hdir hΦ hq hl hl0 hz).contDiffAt hVp).differentiableAt
    (by simp)).hasFDerivAt
  have h4 (p) (hp : p ∈ V) : (√(l (Φ p).1 (Φ p).2) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (hl0 p hp)).ne'
  have h5 (p) (hp : p ∈ V) : spinorInner (direction he u (Φ p).2)
      (alphaField he u v z (Φ p).1 (Φ p).2) (q p) =
        fieldCoordinate he u l z Φ q p * (√(l (Φ p).1 (Φ p).2) : ℂ) := by
    rw [fieldCoordinate_eq hn (hv1 p hp) (hq1 p hp).2, div_mul_cancel₀ _ (h4 p hp)]
  have h6 : HasFDerivAt (fun p => spinorInner (direction he u (Φ p).2)
      (alphaField he u v z (Φ p).1 (Φ p).2) (q p)) _ p :=
    (h3.mul h2).congr_of_eventuallyEq (eventually_of_mem hVp h5)
  have h7 : ((l (Φ p).1 (Φ p).2 : ℝ) : ℂ) = (√(l (Φ p).1 (Φ p).2) : ℂ) ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (hl0 p hp).le]
  rw [covariantDeriv, h6.fderiv, h5 p hp] at h1
  rw [← h1, covariantDeriv]
  have h8 := h4 p hp
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  push_cast
  rw [h7]
  field_simp
  ring

end SeibergWitten.MovingPath
