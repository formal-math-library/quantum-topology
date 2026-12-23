/-
The curvature of solutions with a large perturbation and that of vacua.
-/
import Canon.Lemmas.SeibergWitten.LargeField.BetaMeans
import Canon.Lemmas.SeibergWitten.LargeField.HarmonicCurvature
import Canon.Lemmas.SeibergWitten.LargeField.Stress

/-!
# The curvature of solutions and of vacua

For a large perturbation `r v` the curvature of a solution, paired with a field that is positive on
`v` and vanishes near the zeros of `v`, exceeds that of the vacua only by small errors in the mean.
Both are given by the vector of the spinor through one linear operator, up to the derivatives of the
spinor that are not those of a vacuum, and these enter with a sign up to the part that is opposite
to the field.

## Main results

* `SeibergWitten.LargeField.exists_le_integral_sub_starCurvature`
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology
open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set

noncomputable section

namespace SeibergWitten.LargeField

/-- The direction of a vector. -/
theorem sqrt_dotProduct_spec {v V : Fin 3 → ℝ} (hv : v ≠ 0) (hV : V = (√(v ⬝ᵥ v))⁻¹ • v) :
    0 < √(v ⬝ᵥ v) ∧ v = √(v ⬝ᵥ v) • V ∧ V ⬝ᵥ V = 1 := by
  have h1 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h2 : 0 < √(v ⬝ᵥ v) := Real.sqrt_pos.2
    (h1.lt_of_ne fun h => hv (dotProduct_self_eq_zero.1 h.symm))
  refine ⟨h2, by rw [hV, smul_inv_smul₀ h2.ne'], ?_⟩
  rw [hV, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt h1, inv_mul_cancel₀ (Real.sqrt_pos.1 h2).ne']

section Algebra

variable {V n η : Fin 3 → ℝ} (hV : V ⬝ᵥ V = 1) (hn : n ⬝ᵥ n = 1)
include hV hn

/-- The vector of a spinor is near the field, if the part `β` is small. -/
theorem abs_inner_imQ_mul_sub_le (η : Fin 3 → ℝ) (X : ℍ[ℝ]) :
    |⟪imQ η * X, X * imQ n⟫ - ‖alphaPart V n X‖ ^ 2 * (η ⬝ᵥ V)| ≤
      3 * (‖imQ η‖ * ‖X‖ * ‖betaPart V n X‖) := by
  have h1 := alphaPart_add_betaPart V n X
  have h2 := imQ_mul_alphaPart (φ := X) hV hn
  have h3 := imQ_mul_betaPart (φ := X) hV hn
  have h4 := norm_sq_eq (φ := X) hV hn
  have h5 := norm_betaPart_le hV hn X
  set α := alphaPart V n X
  set β := betaPart V n X
  have h6 : ‖α‖ ≤ ‖X‖ :=
    abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖β‖]) (norm_nonneg _) |>.2
  have h7 (a : ℍ[ℝ]) : ⟪imQ η * a, imQ V * a⟫ = ‖a‖ ^ 2 * (η ⬝ᵥ V) := by
    rw [dotProduct, ← inner_imQ, sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, star_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]
    ring
  have h8 : X * imQ n = imQ V * α - imQ V * β := by
    rw [h2, h3, sub_neg_eq_add, ← add_mul, h1]
  have h9 : ⟪imQ η * X, X * imQ n⟫ - ‖α‖ ^ 2 * (η ⬝ᵥ V) =
      ⟪imQ η * β, imQ V * α⟫ - ⟪imQ η * X, imQ V * β⟫ := by
    rw [← h7, h8, inner_sub_right]
    nth_rw 1 [← h1]
    rw [mul_add, inner_add_left]
    ring
  have h10 (p q : ℍ[ℝ]) : |⟪imQ η * p, imQ V * q⟫| ≤ ‖imQ η‖ * (‖p‖ * ‖q‖) := by
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    rw [norm_mul, norm_mul, norm_imQ hV, one_mul, mul_assoc]
  rw [h9]
  refine (abs_sub _ _).trans ((add_le_add (h10 β α) (h10 X β)).trans ?_)
  have h11 : ‖imQ η‖ * (‖β‖ * ‖α‖) ≤ ‖imQ η‖ * (‖β‖ * ‖X‖) := by gcongr
  have h12 : 0 ≤ ‖imQ η‖ * (‖β‖ * ‖X‖) := by positivity
  linarith

/-- The product of the curvature and a field that is positive on `V`. -/
theorem neg_le_mul_dotProduct_sub {s : ℝ} (hη : 0 ≤ η ⬝ᵥ V) (hs : 0 ≤ s) (φ : ℍ[ℝ]) :
    -(8 * (‖imQ η‖ * ‖φ‖ * ‖betaPart V n φ‖) * ‖spinorVector n φ - s • V‖) ≤
      (‖φ‖ ^ 2 - s) * (η ⬝ᵥ (spinorVector n φ - s • V)) := by
  have h1 := abs_inner_imQ_mul_sub_le hV hn η φ
  have h2 := norm_sq_eq (φ := φ) hV hn
  have h3 := norm_betaPart_le hV hn φ
  have h4 : η ⬝ᵥ V ≤ ‖imQ η‖ := by
    refine le_trans ?_ ((real_inner_le_norm (imQ η) (imQ V)).trans_eq ?_)
    · rw [inner_imQ, dotProduct]
    · rw [norm_imQ hV, mul_one]
  have h5 : |‖φ‖ ^ 2 - s| ≤ 2 * ‖spinorVector n φ - s • V‖ := by
    have h6 := abs_norm_sub_norm_le (imQ (spinorVector n φ)) (imQ (s • V))
    have h7 : imQ (s • V) = s • imQ V := map_smul imQCLM s V
    have h8 : imQ (spinorVector n φ) - imQ (s • V) = imQ (spinorVector n φ - s • V) :=
      (map_sub imQCLM _ _).symm
    rw [h8, norm_imQ_spinorVector hn, h7, norm_smul, norm_imQ hV, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hs] at h6
    exact h6.trans (norm_imQ_le_of_abs_le fun k => norm_le_pi_norm (spinorVector n φ - s • V) k)
  have h6 : η ⬝ᵥ (spinorVector n φ - s • V) = ⟪imQ η * φ, φ * imQ n⟫ - s * (η ⬝ᵥ V) := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, ← sum_spinorVector_mul_eq, dotProduct_comm]
    rfl
  set d := ‖φ‖ ^ 2 - s with hd
  set b := ‖betaPart V n φ‖
  set k := ‖imQ η‖ * ‖φ‖ * b
  have hk : 0 ≤ k := by positivity
  have h7 : b ^ 2 * (η ⬝ᵥ V) ≤ k := by
    have h8 : b * b * (η ⬝ᵥ V) ≤ ‖φ‖ * b * ‖imQ η‖ := by gcongr
    linarith [mul_comm (‖φ‖ * b) ‖imQ η‖, mul_assoc ‖imQ η‖ ‖φ‖ b, sq b]
  have h9 : η ⬝ᵥ (spinorVector n φ - s • V) = (⟪imQ η * φ, φ * imQ n⟫ -
      ‖alphaPart V n φ‖ ^ 2 * (η ⬝ᵥ V)) + d * (η ⬝ᵥ V) - b ^ 2 * (η ⬝ᵥ V) := by
    rw [h6, hd, h2]
    ring
  set E := ⟪imQ η * φ, φ * imQ n⟫ - ‖alphaPart V n φ‖ ^ 2 * (η ⬝ᵥ V)
  have h10 : -(|d| * (3 * k)) ≤ d * E := by
    have := mul_le_mul_of_nonneg_left h1 (abs_nonneg d)
    rw [← abs_mul] at this
    linarith [neg_abs_le (d * E)]
  have h11 : d * (b ^ 2 * (η ⬝ᵥ V)) ≤ |d| * k :=
    mul_le_mul (le_abs_self d) h7 (by positivity) (abs_nonneg d)
  have h12 : |d| * k ≤ 2 * ‖spinorVector n φ - s • V‖ * k := by gcongr
  have h13 : 0 ≤ d * d * (η ⬝ᵥ V) := mul_nonneg (mul_self_nonneg d) hη
  rw [h9]
  linarith

omit hV hn in
/-- The part `β` of a difference. -/
theorem betaPart_sub_mul {B U : ℍ[ℝ]} (hU : U = B * imQ V - imQ V * B) (X φ : ℍ[ℝ]) :
    betaPart V n (X - B * φ) =
      betaPart V n X + (1 / 2 : ℝ) • (U * φ * imQ n) - B * betaPart V n φ := by
  rw [betaPart, betaPart, betaPart, mul_smul_comm, ← smul_add, ← smul_sub, hU]
  congr 1
  noncomm_ring

end Algebra

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

section Point

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {v : Y → Fin 3 → ℝ}
  {x : MonopoleFloer.Field Y} {y : Y} (hx : IsVacuumAt he u v x y) (hy : v y ≠ 0)
include hdir hn hx hy

/-- **The derivatives of a vacuum** are multiples of the vacuum by the derivatives of the field. -/
theorem IsVacuumAt.covariantPath_eq (j : Fin 3) :
    covariantPath he u (fun _ => x.1) (some j) (fun _ => x.2) 0 y =
      -(√(v y ⬝ᵥ v y))⁻¹ ^ 2 • (vectorJet he v j y * imQ (v y)) * x.2 y := by
  have h1 := vectorJet_spinorVector hdir hn hx.isSmoothField hx.dirac_eq_zero j
  rw [vectorJet_congr hx.spinorVector_eq] at h1
  have h2 := imQ_spinorVector_mul_self (direction he u y) (x.2 y)
  have h3 := norm_imQ_spinorVector (hn y) (x.2 y)
  rw [hx.spinorVector_eq.self_of_nhds] at h2 h3
  rw [norm_imQ_eq] at h3
  have h4 : √(v y ⬝ᵥ v y) ≠ 0 := fun h4 => hy (dotProduct_self_eq_zero.1 ((Real.sqrt_eq_zero
    (Finset.sum_nonneg fun i _ => mul_self_nonneg _)).1 h4))
  set D := covariantPath he u (fun _ => x.1) (some j) (fun _ => x.2) 0 y
  have h5 : vectorJet he v j y * imQ (v y) * x.2 y = -(√(v y ⬝ᵥ v y)) ^ 2 • D := by
    have h6 : star (x.2 y) * x.2 y = ((‖x.2 y‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
    calc _ = ‖x.2 y‖ ^ 2 • (D * imQ (direction he u y) * (star (x.2 y) * x.2 y) *
          imQ (direction he u y)) := by
          rw [h1, mul_assoc, h2, mul_smul_comm]
          simp only [mul_assoc]
      _ = ‖x.2 y‖ ^ 2 • ‖x.2 y‖ ^ 2 • (D * (imQ (direction he u y) * imQ (direction he u y))) := by
          rw [h6, Quaternion.mul_coe_eq_smul, smul_mul_assoc, mul_assoc]
      _ = _ := by
          rw [imQ_mul_self_of_dotProduct_self (hn y), mul_neg_one, smul_neg, smul_neg, smul_smul,
            ← h3, ← sq, neg_smul]
  rw [neg_smul, neg_mul, smul_mul_assoc, h5, neg_smul, smul_neg, neg_neg, smul_smul, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 h4), one_smul]

/-- The derivatives of the direction of the field. -/
theorem IsVacuumAt.unitDeriv_eq {V : Y → Fin 3 → ℝ} (hV : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ V)
    (hVv : ∀ᶠ z in 𝓝 y, V z = (√(v z ⬝ᵥ v z))⁻¹ • v z) (hvc : ContinuousAt v y) {B : ℍ[ℝ]}
    {j : Fin 3} (hB : covariantPath he u (fun _ => x.1) (some j) (fun _ => x.2) 0 y = B * x.2 y) :
    unitDeriv he (some j) (fun y => imQ (V y)) y = B * imQ (V y) - imQ (V y) * B := by
  have hφ : IsSmoothFunctionFamily fun (_ : ℝ) => x.2 :=
    isSmoothFunctionFamily_const hx.isSmoothField.2
  have hV' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (V y) := imQCLM.contMDiff.comp hV
  have h1 := congrFun (congrFun (covariantPath_mul_left (he := he) (u := u) (a := fun _ => x.1)
    (some j) hV' hφ) 0) y
  have h2 := congrFun (congrFun (covariantPath_mul_direction (he := he) (u := u)
    (a := fun _ => x.1) hdir hn (some j) hφ) 0) y
  have h3 : ∀ᶠ z in 𝓝 y, imQ (V z) * x.2 z = x.2 z * imQ (direction he u z) := by
    filter_upwards [hx.spinorVector_eq.eventually_nhds, hx.dirac_eq_zero.eventually_nhds, hVv,
      hvc.eventually_ne hy] with z h4 h5 h6 h7
    rw [h6]
    exact IsVacuumAt.imQ_mul_eq hn ⟨hx.isSmoothField, h4, h5⟩ h7
  have h4 := covariantPath_congr (he := he) (u := u) (a := fun _ => x.1) (t := 0) (y := y)
    (f := fun _ y => imQ (V y) * x.2 y) (g := fun _ y => x.2 y * imQ (direction he u y))
      (by filter_upwards [continuous_snd.continuousAt.eventually h3] with p hp using hp) (some j)
  have h5 : x.2 y ≠ 0 := fun h5 => hy <| by
    rw [← hx.spinorVector_eq.self_of_nhds, h5]
    funext k
    simp [spinorVector]
  refine mul_right_cancel₀ h5 ?_
  rw [h1, h2, hB] at h4
  rw [sub_mul, mul_assoc B, h3.self_of_nhds, ← mul_assoc B, ← h4, mul_assoc (imQ (V y)) B]
  exact (add_sub_cancel_right _ _).symm

/-- **The curvature of a vacuum** by the derivatives of the field. -/
theorem IsVacuumAt.mul_dotProduct_starCurvature (ζ : Y → Fin 3 → ℝ) {B : Fin 3 → Y → ℍ[ℝ]}
    (hB : ∀ j, B j y = -(√(v y ⬝ᵥ v y))⁻¹ ^ 2 • (vectorJet he v j y * imQ (v y))) :
    √(v y ⬝ᵥ v y) * (ζ y ⬝ᵥ MonopoleFloer.starCurvature he u x.1 y) =
      -linearCurvature he ζ B v y := by
  have h1 := norm_sq_mul_dotProduct_starCurvature hdir hn hx.isSmoothField hx.dirac_eq_zero ζ B
  have h2 := norm_imQ_spinorVector (hn y) (x.2 y)
  rw [hx.spinorVector_eq.self_of_nhds, norm_imQ_eq] at h2
  have h3 (j : Fin 3) := hx.covariantPath_eq hdir hn hy j
  rw [linearCurvature_congr ζ B hx.spinorVector_eq] at h1
  simpa only [hB, h3, sub_self, mul_zero, inner_zero_left, Finset.sum_const_zero, sub_zero, ← h2]
    using h1

variable {V : Y → Fin 3 → ℝ} (hV : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ V)
  (hVv : ∀ᶠ z in 𝓝 y, V z = (√(v z ⬝ᵥ v z))⁻¹ • v z) (hvc : ContinuousAt v y)
include hV hVv hvc

/-- The derivatives of a spinor that differ from those of a multiple of a vacuum. -/
theorem IsVacuumAt.neg_inner_le {x' : MonopoleFloer.Field Y} (hx' : IsSmoothField x')
    {ζ : Fin 3 → ℝ} (hζ : 0 ≤ ζ ⬝ᵥ v y) {j : Fin 3} {B : ℍ[ℝ]}
    (hB : B = -(√(v y ⬝ᵥ v y))⁻¹ ^ 2 • (vectorJet he v j y * imQ (v y))) {r b : ℝ} (hr : 0 < r)
    (hb : ‖B‖ ≤ b) {X : ℍ[ℝ]}
    (hX : X = covariantPath he u (fun _ => x'.1) (some j) (fun _ => x'.2) 0 y - B * x'.2 y) :
    -⟪imQ ζ * X, X * imQ (direction he u y)⟫ ≤ 3 * ‖imQ ζ‖ * ((√r)⁻¹ *
      (gradientNorm he u (fun _ => x'.1) (fun _ => x'.2) 0 y ^ 2 + b ^ 2 * ‖x'.2 y‖ ^ 2 +
        r * (gradientNorm he u (fun _ => x'.1) (betaPath he u V fun _ => x') 0 y ^ 2 +
          b ^ 2 * ‖betaPart (V y) (direction he u y) (x'.2 y)‖ ^ 2))) := by
  obtain ⟨hs, hvV, hV1⟩ := sqrt_dotProduct_spec hy hVv.self_of_nhds
  have h1 := hx.unitDeriv_eq hdir hn hy hV hVv hvc (B := B) (j := j)
    (by rw [hx.covariantPath_eq hdir hn hy, hB])
  have h2 := betaPart_sub_mul (n := direction he u y) h1 (covariantPath he u (fun _ => x'.1)
    (some j) (fun _ => x'.2) 0 y) (x'.2 y)
  have h3 := covariantPath_betaPath hdir hn hV (z := fun _ => x') ⟨isSmoothFunctionFamily_const
    (P := ℝ) hx'.1, isSmoothFunctionFamily_const (P := ℝ) hx'.2⟩ 0 y (some j)
  rw [← hX, ← h3] at h2
  set g := gradientNorm he u (fun _ => x'.1) (fun _ => x'.2) 0 y
  set D := gradientNorm he u (fun _ => x'.1) (betaPath he u V fun _ => x') 0 y
  set β := ‖betaPart (V y) (direction he u y) (x'.2 y)‖
  have h4 : ‖betaPart (V y) (direction he u y) X‖ ≤ D + b * β := by
    rw [h2]
    refine (norm_sub_le _ _).trans (add_le_add (norm_covariantPath_le (some j) 0 y) ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have h5 : ‖X‖ ≤ g + b * ‖x'.2 y‖ := by
    rw [hX]
    refine (norm_sub_le _ _).trans (add_le_add (norm_covariantPath_le (some j) 0 y) ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have h6 := (abs_le.1 (abs_inner_imQ_mul_sub_le hV1 (hn y) ζ X)).1
  have h7 : 0 ≤ ζ ⬝ᵥ V y := by
    rw [hvV, dotProduct_smul, smul_eq_mul] at hζ
    exact nonneg_of_mul_nonneg_right hζ hs
  have h8 : 0 ≤ ‖alphaPart (V y) (direction he u y) X‖ ^ 2 * (ζ ⬝ᵥ V y) := by positivity
  have hr2 : 0 < √r := Real.sqrt_pos.2 hr
  have h9 : ‖X‖ * ‖betaPart (V y) (direction he u y) X‖ ≤
      (√r)⁻¹ * (g ^ 2 + b ^ 2 * ‖x'.2 y‖ ^ 2 + r * (D ^ 2 + b ^ 2 * β ^ 2)) := by
    rw [le_inv_mul_iff₀ hr2]
    have h10 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    have h11 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h4 2) hr.le
    have h12 := mul_nonneg hr.le (sq_nonneg (D - b * β))
    have h13 := sq_nonneg (‖X‖ - √r * ‖betaPart (V y) (direction he u y) X‖)
    have h14 : (‖X‖ - √r * ‖betaPart (V y) (direction he u y) X‖) ^ 2 = ‖X‖ ^ 2 +
        √r * √r * ‖betaPart (V y) (direction he u y) X‖ ^ 2 -
          2 * (√r * (‖X‖ * ‖betaPart (V y) (direction he u y) X‖)) := by ring
    rw [Real.mul_self_sqrt hr.le] at h14
    linarith [sq_nonneg (g - b * ‖x'.2 y‖)]
  have h10 := mul_le_mul_of_nonneg_left h9 (norm_nonneg (imQ ζ))
  linarith [mul_assoc ‖imQ ζ‖ ‖X‖ ‖betaPart (V y) (direction he u y) X‖]

/-- **The curvature of a solution** along a field is at most that of a vacuum, up to small terms. -/
theorem IsVacuumAt.mul_dotProduct_starCurvature_le {x' : MonopoleFloer.Field Y} {r : ℝ}
    (hr : 0 < r) (hx' : IsPath he u v 0 r fun _ => x') (ζ : Y → Fin 3 → ℝ) (hζ : 0 ≤ ζ y ⬝ᵥ v y)
    {B : Fin 3 → Y → ℍ[ℝ]}
    (hB : ∀ j, B j y = -(√(v y ⬝ᵥ v y))⁻¹ ^ 2 • (vectorJet he v j y * imQ (v y)))
    {b N S m : ℝ} (hb : ∀ j, ‖B j y‖ ≤ b) (hN : ‖imQ (ζ y)‖ ≤ N) (hS : ‖x'.2 y‖ ≤ S)
    (hm : √r * ‖betaPart (V y) (direction he u y) (x'.2 y)‖ ≤ m) :
    √(v y ⬝ᵥ v y) * (ζ y ⬝ᵥ MonopoleFloer.starCurvature he u x'.1 y) ≤
      -linearCurvature he ζ B (fun y => spinorVector (direction he u y) (x'.2 y)) y + (√r)⁻¹ *
        (18 * N * (gradientNorm he u (fun _ => x'.1) (fun _ => x'.2) 0 y ^ 2 +
          b ^ 2 * ‖x'.2 y‖ ^ 2 +
            r * (gradientNorm he u (fun _ => x'.1) (betaPath he u V fun _ => x') 0 y ^ 2 +
              b ^ 2 * ‖betaPart (V y) (direction he u y) (x'.2 y)‖ ^ 2)) +
          8 * N * S * m * (r * ‖spinorVector (direction he u y) (x'.2 y) - v y‖)) := by
  obtain ⟨hs, hvV, hV1⟩ := sqrt_dotProduct_spec hy hVv.self_of_nhds
  obtain ⟨hxs, h1, h2⟩ := isPath_const_iff.1 hx'
  have h3 := norm_sq_mul_dotProduct_starCurvature (y := y) hdir hn hxs (.of_forall h2) ζ B
  have h4 : MonopoleFloer.starCurvature he u x'.1 y =
      r • (spinorVector (direction he u y) (x'.2 y) - v y) := by
    funext k
    rw [h1 y k]
    simp
  have h5 : 0 ≤ ζ y ⬝ᵥ V y := by
    rw [hvV, dotProduct_smul, smul_eq_mul] at hζ
    exact nonneg_of_mul_nonneg_right hζ hs
  have h6 (j : Fin 3) := hx.neg_inner_le hdir hn hy hV hVv hvc hxs hζ (hB j) hr (hb j) rfl
  have h7 := neg_le_mul_dotProduct_sub hV1 (hn y) h5 hs.le (x'.2 y)
  rw [← hvV] at h7
  set β := ‖betaPart (V y) (direction he u y) (x'.2 y)‖
  set q := spinorVector (direction he u y) (x'.2 y)
  set G := gradientNorm he u (fun _ => x'.1) (fun _ => x'.2) 0 y ^ 2 + b ^ 2 * ‖x'.2 y‖ ^ 2 +
    r * (gradientNorm he u (fun _ => x'.1) (betaPath he u V fun _ => x') 0 y ^ 2 + b ^ 2 * β ^ 2)
  have hr2 : 0 < √r := Real.sqrt_pos.2 hr
  have hG : 0 ≤ (√r)⁻¹ * G := by positivity
  have h8 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (h6 j).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN zero_le_three) hG)
  rw [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h8
  have h9 : 8 * (‖imQ (ζ y)‖ * ‖x'.2 y‖ * β) * ‖q - v y‖ * r ≤
      (√r)⁻¹ * (8 * N * S * m * (r * ‖q - v y‖)) := by
    have h10 : β ≤ (√r)⁻¹ * m := (le_inv_mul_iff₀ hr2).2 hm
    have h11 : 0 ≤ N := (norm_nonneg _).trans hN
    have h12 : 0 ≤ S := (norm_nonneg _).trans hS
    calc _ ≤ 8 * (N * S * ((√r)⁻¹ * m)) * ‖q - v y‖ * r := by gcongr
      _ = _ := by ring
  have h10 := mul_le_mul_of_nonneg_right h7 hr.le
  have h11 : √(v y ⬝ᵥ v y) * (ζ y ⬝ᵥ MonopoleFloer.starCurvature he u x'.1 y) =
      ‖x'.2 y‖ ^ 2 * (ζ y ⬝ᵥ MonopoleFloer.starCurvature he u x'.1 y) -
        (‖x'.2 y‖ ^ 2 - √(v y ⬝ᵥ v y)) * (ζ y ⬝ᵥ (q - v y)) * r := by
    rw [h4, dotProduct_smul, smul_eq_mul]
    ring
  rw [h11, h3, mul_add (√r)⁻¹]
  push_cast at h8
  linarith

end Point

variable [CompactSpace Y] [T2Space Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v : W → Y → Fin 3 → ℝ}

/-- There is a cut-off that is one on a compact set where a family of fields has no zeros. -/
theorem exists_contMDiff_eq_one_of_ne_zero (hv : IsSmoothFunctionFamily v) (hM : IsCompact M)
    {K : Set Y} (hK : IsCompact K) (hK0 : ∀ w ∈ M, ∀ y ∈ K, v w y ≠ 0) :
    ∃ χ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ ∧ (∀ y, 0 ≤ χ y) ∧ (∀ y ∈ K, χ y = 1) ∧
      ∀ w ∈ M, ∀ y ∈ tsupport χ, v w y ≠ 0 := by
  obtain ⟨O, U, -, hU, hMO, hKU, h1⟩ := generalized_tube_lemma hM hK
    (isOpen_ne_fun hv.continuous continuous_const) fun p hp => hK0 _ hp.1 _ hp.2
  obtain ⟨U', hU', hKU', hU'U⟩ := normal_exists_closure_subset hK.isClosed hU hKU
  obtain ⟨χ, h2, h3, h4⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤)
    hU'.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKU')
  refine ⟨χ, χ.contMDiff, fun y => (h4 y).1, fun y hy => h3 hy, fun w hw y hy =>
    h1 (mk_mem_prod (hMO hw) (hU'U (closure_mono (fun z hz => ?_) hy)))⟩
  by_contra h5
  exact hz (h2 h5)

variable [MeasurableSpace Y] [BorelSpace Y] (hE : IsFrameFamily e)
  (hdir : IsSmoothFunctionFamily fun w => direction (he w) (u w))
  (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1)
  (hv : IsSmoothFunctionFamily v)
  (hv0 : ∀ w y, FrameHodge.codifferential (he w) (fun k x => v w x k) y = 0)
  (hM : IsCompact M)
  (hvol : ∃ C, ∀ w ∈ M, ∀ ε > 0,
    (frameVolume (e w)).real {y | √(v w y ⬝ᵥ v w y) ≤ ε} ≤ C * ε ^ 2)

section CutOff

variable {χ : Y → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ) (hχ0 : ∀ y, 0 ≤ χ y) {c : ℝ} (hc : 0 < c)
  (hcχ : ∀ w ∈ M, ∀ y ∈ tsupport χ, c ≤ √(v w y ⬝ᵥ v w y)) {σ : W → Y → ℝ}
  (hσ : IsSmoothFunctionFamily σ)
  (hσv : ∀ w ∈ M, ∀ y ∈ tsupport χ, ∀ᶠ p in 𝓝 (w, y),
    σ p.1 p.2 = (√(v p.1 p.2 ⬝ᵥ v p.1 p.2))⁻¹)

include hE hdir hn hv hM hvol hχ hχ0 hc hcχ hσ hσv in
/-- The error terms of the curvature of a solution in the mean. -/
theorem exists_integral_error_le (b N S : ℝ) (hN : 0 ≤ N) (hS : 0 ≤ S) :
    ∃ C, 0 < C ∧ ∀ w ∈ M, ∀ r, C ≤ r → ∀ x, IsPath (he w) (u w) (v w) 0 r (fun _ => x) →
      ∃ m, ∃ Z : Y → ℝ, Continuous Z ∧ (∀ y, 0 ≤ Z y) ∧ (∀ y, χ y = 1 →
        √r * ‖betaPart (σ w y • v w y) (direction (he w) (u w) y) (x.2 y)‖ ≤ m ∧
          18 * N * (gradientNorm (he w) (u w) (fun _ => x.1) (fun _ => x.2) 0 y ^ 2 +
            b ^ 2 * ‖x.2 y‖ ^ 2 + r * (gradientNorm (he w) (u w) (fun _ => x.1)
              (betaPath (he w) (u w) (fun y => σ w y • v w y) fun _ => x) 0 y ^ 2 + b ^ 2 *
                ‖betaPart (σ w y • v w y) (direction (he w) (u w) y) (x.2 y)‖ ^ 2)) +
            8 * N * S * m * (r * ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖) ≤
          Z y) ∧
        ∫ y, Z y ∂frameVolume (e w) ≤ C *
          (∫ y, r * ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖
            ∂frameVolume (e w) + 1) := by
  have hV : IsSmoothFunctionFamily fun w y => σ w y • v w y := hσ.smul hv
  obtain ⟨P, hP, h₁⟩ := exists_norm_le_of_isCompact hM fun _ : Unit => hv
  obtain ⟨Q, hQ, hVol⟩ := hE.exists_frameVolume_le he hM
  obtain ⟨R, hR, h₂⟩ := exists_norm_sq_spinor_le_const (he := he) hE (fun w => hdir.contMDiff w) hn
    hM hv
  obtain ⟨C₁, hC₁, h₃⟩ := exists_mul_norm_sq_betaPart_le (he := he) hE (fun w => hdir.contMDiff w)
    hn hM hv hc hcχ
  obtain ⟨C₂, hC₂, h₄⟩ := exists_integral_gradientNorm_sq_le (he := he) hE
    (fun w => hdir.contMDiff w) hn hM hv hvol
  obtain ⟨C₃, hC₃, h₅⟩ := exists_integral_mul_gradientNorm_sq_betaPath_le (he := he) hE
    (fun w => hdir.contMDiff w) hn hM hV hv hvol hχ hχ0 hc hcχ
      fun w hw y hy => congrArg (· • v w y) (hσv w hw y hy).self_of_nhds
  set m := C₁ * (R + P + 1) + 1
  have hm : 1 ≤ m := le_add_of_nonneg_left (by positivity)
  refine ⟨1 + C₁ + C₃ + (18 * N * (C₂ + b ^ 2 * (R * Q) + C₃ + b ^ 2 * (C₁ * (1 + Q))) +
    8 * N * S * m), by positivity, fun w hw r hr x hx => ?_⟩
  have hC₄ : 0 ≤ 18 * N * (C₂ + b ^ 2 * (R * Q) + C₃ + b ^ 2 * (C₁ * (1 + Q))) +
    8 * N * S * m := by positivity
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := one_pos.trans_le hr1
  obtain ⟨hxs, -, -⟩ := isPath_const_iff.1 hx
  have hz : MonopoleFloer.IsSmoothFamily fun _ => x :=
    ⟨isSmoothFunctionFamily_const (P := ℝ) hxs.1, isSmoothFunctionFamily_const (P := ℝ) hxs.2⟩
  set D : Y → ℝ := gradientNorm (he w) (u w) (fun _ => x.1)
    (betaPath (he w) (u w) (fun y => σ w y • v w y) fun _ => x) 0
  set g : Y → ℝ := gradientNorm (he w) (u w) (fun _ => x.1) (fun _ => x.2) 0
  set T : Y → ℝ := fun y => r * ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖
  have hT (y : Y) : 0 ≤ T y := by positivity
  have hDc : Continuous fun y => D y ^ 2 := ((isSmoothFunctionFamily_gradientNorm_sq (he := he w)
    (a := fun _ => x.1) (hdir.contMDiff w) hz.1 (isSmoothFunctionFamily_betaPath (hdir.contMDiff w)
      (hV.contMDiff w) hz)).contMDiff 0).continuous
  have hgc : Continuous fun y => g y ^ 2 := ((isSmoothFunctionFamily_gradientNorm_sq (he := he w)
    (a := fun _ => x.1) (f := fun _ => x.2) (hdir.contMDiff w) hz.1 hz.2).contMDiff 0).continuous
  have hTc : Continuous T := continuous_const.mul ((continuous_pi fun k =>
    ((isSmoothFunctionFamily_spinorVector (f := fun _ => x.2) (hdir.contMDiff w) hz.2
      k).contMDiff 0).continuous).sub (hv.contMDiff w).continuous).norm
  have hxc : Continuous fun y => ‖x.2 y‖ ^ 2 := hxs.2.continuous.norm.pow 2
  have hχc := hχ.continuous
  refine ⟨m, fun y => 18 * N * (g y ^ 2 + b ^ 2 * ‖x.2 y‖ ^ 2 + r * (χ y * D y ^ 2) +
    b ^ 2 * (C₁ * (T y + 1))) + 8 * N * S * m * T y, by fun_prop, fun y => ?_, fun y hy => ?_, ?_⟩
  · have := hχ0 y
    have := hT y
    positivity
  · have hy' : y ∈ tsupport χ := subset_tsupport χ (by simp [hy])
    set β := ‖betaPart (σ w y • v w y) (direction (he w) (u w) y) (x.2 y)‖
    have h6 : r ^ 2 * β ^ 2 ≤ C₁ * (T y + 1) := h₃ w hw r (by linarith) x hx y hy' _
      (congrArg (· • v w y) (hσv w hw y hy').self_of_nhds)
    have h7 : ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖ ≤ R + P :=
      (norm_sub_le _ _).trans (add_le_add ((pi_norm_le_iff_of_nonneg hR).2 fun k =>
        (abs_spinorVector_le (hn w y) _ k).trans (h₂ w hw r hr1 x hx y)) (h₁ () w hw y))
    have h8 : r * β ^ 2 ≤ r ^ 2 * β ^ 2 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hr1 two_ne_zero) (sq_nonneg β)
    constructor
    · refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
      have h9 : r * (r * β ^ 2) ≤ r * (C₁ * (R + P + 1)) := by
        have h10 : T y + 1 ≤ r * (R + P + 1) := by
          have := mul_le_mul_of_nonneg_left h7 hr0.le
          simp only [T]
          linarith
        have h11 := mul_le_mul_of_nonneg_left h10 hC₁.le
        linarith
      have h10 := le_of_mul_le_mul_left h9 hr0
      rw [mul_pow, Real.sq_sqrt hr0.le]
      have h11 : m ≤ m ^ 2 := le_self_pow₀ hm two_ne_zero
      linarith
    · beta_reduce
      rw [hy, one_mul]
      have h9 : b ^ 2 * (r * β ^ 2) ≤ b ^ 2 * (C₁ * (T y + 1)) :=
        mul_le_mul_of_nonneg_left (h8.trans h6) (sq_nonneg b)
      gcongr ?_ + _
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      change _ ≤ g y ^ 2 + b ^ 2 * ‖x.2 y‖ ^ 2 + r * D y ^ 2 + b ^ 2 * (C₁ * (T y + 1))
      linarith
  · set I := ∫ y, T y ∂frameVolume (e w)
    have hI : 0 ≤ I := integral_nonneg hT
    have hfin := isFiniteMeasure_frameVolume (he w)
    have h6 : ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (e w) ≤ R * Q := by
      refine (integral_mono (integrable_frameVolume (he w) hxc) (integrable_const R)
        (h₂ w hw r hr1 x hx)).trans ?_
      rw [integral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hVol w hw) hR
    have h7 : ∫ y, C₁ * (T y + 1) ∂frameVolume (e w) ≤ C₁ * (I + Q) := by
      rw [integral_const_mul, integral_add (integrable_frameVolume (he w) hTc)
        (integrable_const 1), integral_const, smul_eq_mul, mul_one]
      gcongr
      exact hVol w hw
    have h8 : ∫ y, r * (χ y * D y ^ 2) ∂frameVolume (e w) ≤ C₃ * (I + 1) := by
      rw [integral_const_mul]
      have := mul_le_mul_of_nonneg_left (h₅ w hw r (by linarith) x hx) hr0.le
      refine this.trans_eq ?_
      rw [← mul_assoc, mul_div_cancel₀ _ hr0.ne']
    have h9 : ∫ y, (18 * N * (g y ^ 2 + b ^ 2 * ‖x.2 y‖ ^ 2 + r * (χ y * D y ^ 2) +
        b ^ 2 * (C₁ * (T y + 1))) + 8 * N * S * m * T y) ∂frameVolume (e w) =
        18 * N * (∫ y, g y ^ 2 ∂frameVolume (e w) + b ^ 2 * ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (e w) +
          ∫ y, r * (χ y * D y ^ 2) ∂frameVolume (e w) +
            b ^ 2 * ∫ y, C₁ * (T y + 1) ∂frameVolume (e w)) + 8 * N * S * m * I := by
      rw [integral_add, integral_const_mul, integral_const_mul, integral_add, integral_add,
        integral_add, integral_const_mul, integral_const_mul (b ^ 2)]
      all_goals exact integrable_frameVolume (he w) (by fun_prop)
    have h10 : C₁ * (I + Q) ≤ C₁ * ((1 + Q) * (I + 1)) := by
      gcongr
      nlinarith
    have h11 : R * Q ≤ R * Q * (I + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
    rw [h9]
    calc _ ≤ 18 * N * (C₂ * (I + 1) + b ^ 2 * (R * Q * (I + 1)) + C₃ * (I + 1) +
          b ^ 2 * (C₁ * ((1 + Q) * (I + 1)))) + 8 * N * S * m * (I + 1) := by
          gcongr
          · exact h₄ w hw r hr1 x hx
          · exact h6.trans h11
          · exact h7.trans h10
          · linarith
      _ = (18 * N * (C₂ + b ^ 2 * (R * Q) + C₃ + b ^ 2 * (C₁ * (1 + Q))) + 8 * N * S * m) *
          (I + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

end CutOff

variable {K : Set Y} (hK : IsCompact K) (hK0 : ∀ w ∈ M, ∀ y ∈ K, v w y ≠ 0)
  {A : W → Y → Fin 3 → ℝ} {τ : W → Y → Fin 3 → Fin 3 → ℝ}
  (hA : ∀ w, IsVacuumData (he w) (u w) (v w) (A w) (τ w))

include hE hdir hn hv hv0 hM hK hK0 hvol hA in
/-- **The curvature of a solution** exceeds that of the vacua nowhere along the field, in the mean
and up to small errors. -/
theorem exists_le_integral_sub_starCurvature {η : W → Y → Fin 3 → ℝ}
    (hη : IsSmoothFunctionFamily η) (hη0 : ∀ w, ∀ y ∉ K, η w y = 0)
    (hηv : ∀ w ∈ M, ∀ y, 0 ≤ η w y ⬝ᵥ v w y) :
    ∃ C, 0 < C ∧ ∀ w ∈ M, ∀ r, C ≤ r → ∀ x, IsPath (he w) (u w) (v w) 0 r (fun _ => x) →
      -(C / √r * (∫ y, r * ‖spinorVector (direction (he w) (u w) y) (x.2 y) - v w y‖
          ∂frameVolume (e w) + 1)) ≤
        ∫ y, η w y ⬝ᵥ (A w y - starCurvature (he w) (u w) x.1 y) ∂frameVolume (e w) := by
  obtain ⟨χ, hχ, hχ0, hχ1, hχv⟩ := exists_contMDiff_eq_one_of_ne_zero hv hM hK hK0
  obtain ⟨c, hc, hcχ, σ, hσ, h₀⟩ := exists_inv_sqrt_eventuallyEq hv hM
    (isClosed_tsupport χ).isCompact hχv
  have hKχ {y : Y} (hy : y ∈ K) : y ∈ tsupport χ := subset_tsupport χ (by simp [hχ1 y hy])
  set ζ : W → Y → Fin 3 → ℝ := fun w y => σ w y • η w y
  have hζ : IsSmoothFunctionFamily ζ := hσ.smul hη
  set B : Fin 3 → W → Y → ℍ[ℝ] :=
    fun j w y => -σ w y ^ 2 • (vectorJet (he w) (v w) j y * imQ (v w y)) with hB'
  have hB (j : Fin 3) : IsSmoothFunctionFamily (B j) := (ContMDiff.neg (hσ.pow 2)).smul
    (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (hE.vectorJet he hv j) (hv.clm_comp imQCLM))
  have hBv {w : W} (hw : w ∈ M) {y : Y} (hy : y ∈ K) (j : Fin 3) : B j w y =
      -(√(v w y ⬝ᵥ v w y))⁻¹ ^ 2 • (vectorJet (he w) (v w) j y * imQ (v w y)) := by
    rw [← (h₀ w hw y (hKχ hy)).self_of_nhds]
  have hηζ {w : W} (hw : w ∈ M) {y : Y} (hy : y ∈ K) (F : Fin 3 → ℝ) :
      η w y ⬝ᵥ F = √(v w y ⬝ᵥ v w y) * (ζ w y ⬝ᵥ F) := by
    simp only [ζ, (h₀ w hw y (hKχ hy)).self_of_nhds]
    rw [smul_dotProduct, smul_eq_mul,
      mul_inv_cancel_left₀ (hc.trans_le (hcχ w hw y (hKχ hy))).ne']
  obtain ⟨H, hH, hI⟩ := exists_integral_linearCurvature hE he hζ hB
  obtain ⟨H₀, hH₀, h₁⟩ := exists_norm_le_of_isCompact hM fun _ : Unit => hH
  obtain ⟨N, hN, h₂⟩ := exists_norm_le_of_isCompact hM fun _ : Unit => hζ.clm_comp imQCLM
  obtain ⟨b, hb, h₃⟩ := exists_norm_le_of_isCompact hM hB
  obtain ⟨S, hS, h₄⟩ := exists_norm_sq_spinor_le_const (he := he) hE (fun w => hdir.contMDiff w) hn
    hM hv
  obtain ⟨C, hC, h₅⟩ := exists_integral_error_le (he := he) hE hdir hn hv hM hvol hχ hχ0 hc hcχ hσ
    h₀ b N (S + 1) hN (by positivity)
  have hz {w : W} {y : Y} (hy : y ∉ K) (f : Y → Fin 3 → ℝ) :
      linearCurvature (he w) (ζ w) (fun j => B j w) f y = 0 := by
    have h1 : ζ w y = 0 := by simp only [ζ, hη0 w y hy, smul_zero]
    have h2 : imQ (0 : Fin 3 → ℝ) = 0 := map_zero imQCLM
    simp [linearCurvature, h1, h2]
  have h₆ {w : W} (hw : w ∈ M) (y : Y) : η w y ⬝ᵥ A w y =
      -linearCurvature (he w) (ζ w) (fun j => B j w) (v w) y := by
    by_cases hy : y ∈ K
    · obtain ⟨a, ψ, -, -, h⟩ := exists_isVacuumAt hE hdir hn hv hv0 (hK0 w hw y hy)
      rw [hηζ hw hy, ← (hA w).starCurvature_eq (hK0 w hw y hy) h.self_of_nhds]
      exact h.self_of_nhds.mul_dotProduct_starCurvature (hdir.contMDiff w) (hn w) (hK0 w hw y hy) _
        (hBv hw hy)
    · rw [hη0 w y hy, zero_dotProduct, hz hy, neg_zero]
  refine ⟨1 + C + 2 * H₀, by positivity, fun w hw r hr x hx => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  obtain ⟨m, Z, hZ, hZ0, h7, h8⟩ := h₅ w hw r (by linarith) x hx
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hr2 : 0 < √r := Real.sqrt_pos.2 hr0
  obtain ⟨hxs, hF, -⟩ := isPath_const_iff.1 hx
  set q : Y → Fin 3 → ℝ := fun y => spinorVector (direction (he w) (u w) y) (x.2 y)
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ q := contMDiff_pi_space.2 fun k =>
    (isSmoothFunctionFamily_spinorVector (f := fun _ => x.2) (hdir.contMDiff w)
      (isSmoothFunctionFamily_const (P := ℝ) hxs.2) k).contMDiff 0
  have hqv : Continuous fun y => q y - v w y := hq.continuous.sub (hv.contMDiff w).continuous
  have h9 (y : Y) : η w y ⬝ᵥ starCurvature (he w) (u w) x.1 y ≤
      -linearCurvature (he w) (ζ w) (fun j => B j w) q y + (√r)⁻¹ * Z y := by
    by_cases hy : y ∈ K
    · obtain ⟨a, ψ, -, -, h⟩ := exists_isVacuumAt hE hdir hn hv hv0 (hK0 w hw y hy)
      obtain ⟨h10, h11⟩ := h7 y (hχ1 y hy)
      have h12 : ‖x.2 y‖ ≤ S + 1 := by nlinarith [norm_nonneg (x.2 y), h₄ w hw r hr1 x hx y]
      have h13 : 0 ≤ ζ w y ⬝ᵥ v w y := by
        have := hηv w hw y
        rw [hηζ hw hy] at this
        exact nonneg_of_mul_nonneg_right this (hc.trans_le (hcχ w hw y (hKχ hy)))
      rw [hηζ hw hy]
      refine (h.self_of_nhds.mul_dotProduct_starCurvature_le (hdir.contMDiff w) (hn w)
        (hK0 w hw y hy) ((hσ.smul hv).contMDiff w) (((Continuous.prodMk_right
          w).continuousAt.eventually (h₀ w hw y (hKχ hy))).mono fun z hz => congrArg (· • v w z) hz)
          (hv.contMDiff w).continuous.continuousAt hr0 hx (ζ w) h13 (hBv hw hy)
            (fun j => h₃ j w hw y) (h₂ () w hw y) h12 h10).trans ?_
      gcongr
    · rw [hη0 w y hy, zero_dotProduct, hz hy, neg_zero, zero_add]
      have := hZ0 y
      positivity
  have hF' : starCurvature (he w) (u w) x.1 = fun y => r • (q y - v w y) := by
    funext y k
    rw [hF y k]
    simp [q]
  have hcη := (hη.contMDiff w).continuous
  have hcF : Continuous fun y => η w y ⬝ᵥ starCurvature (he w) (u w) x.1 y := by
    rw [hF']
    exact hcη.dotProduct (hqv.const_smul r)
  have hc1 := continuous_linearCurvature (he := he w) (hζ.contMDiff w).continuous
    (fun j => ((hB j).contMDiff w).continuous) (hv.contMDiff w)
  have hc2 := continuous_linearCurvature (he := he w) (hζ.contMDiff w).continuous
    (fun j => ((hB j).contMDiff w).continuous) hq
  have h10 (y : Y) : η w y ⬝ᵥ (A w y - starCurvature (he w) (u w) x.1 y) =
      -linearCurvature (he w) (ζ w) (fun j => B j w) (v w) y -
        η w y ⬝ᵥ starCurvature (he w) (u w) x.1 y := by
    rw [dotProduct_sub, h₆ hw]
  have h11 : -(2 * H₀ / √r * ∫ y, r * ‖q y - v w y‖ ∂frameVolume (e w)) ≤
      ∫ y, linearCurvature (he w) (ζ w) (fun j => B j w) q y ∂frameVolume (e w) -
        ∫ y, linearCurvature (he w) (ζ w) (fun j => B j w) (v w) y ∂frameVolume (e w) := by
    have hHc := (hH.contMDiff w).continuous
    have c1 : Continuous fun y => ⟪H w y, imQ (q y)⟫ :=
      hHc.inner (imQCLM.continuous.comp hq.continuous)
    have c2 : Continuous fun y => ⟪H w y, imQ (v w y)⟫ :=
      hHc.inner (imQCLM.continuous.comp (hv.contMDiff w).continuous)
    rw [hI w _ hq, hI w _ (hv.contMDiff w), ← integral_sub (integrable_frameVolume (he w) c1)
      (integrable_frameVolume (he w) c2), ← integral_const_mul, ← integral_neg]
    refine integral_mono (integrable_frameVolume (he w) (by fun_prop))
      (integrable_frameVolume (he w) (c1.sub c2)) fun y => ?_
    have h12 : imQ (q y) - imQ (v w y) = imQ (q y - v w y) := (map_sub imQCLM _ _).symm
    have h13 := norm_imQ_le_of_abs_le fun k => norm_le_pi_norm (q y - v w y) k
    have h14 : |⟪H w y, imQ (q y - v w y)⟫| ≤ H₀ * (2 * ‖q y - v w y‖) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (h₁ () w hw y) h13 (norm_nonneg _) hH₀)
    have h15 : H₀ * (2 * ‖q y - v w y‖) ≤ 2 * H₀ / √r * (r * ‖q y - v w y‖) := by
      have h16 : 1 ≤ r / √r := by
        rw [Real.div_sqrt]
        exact Real.one_le_sqrt.2 hr1
      calc H₀ * (2 * ‖q y - v w y‖) ≤ H₀ * (2 * ‖q y - v w y‖) * (r / √r) :=
            le_mul_of_one_le_right (by positivity) h16
        _ = _ := by ring
    change _ ≤ ⟪H w y, imQ (q y)⟫ - ⟪H w y, imQ (v w y)⟫
    rw [← inner_sub_right, h12]
    linarith [neg_abs_le ⟪H w y, imQ (q y - v w y)⟫]
  have h12 : ∫ y, (linearCurvature (he w) (ζ w) (fun j => B j w) q y -
      linearCurvature (he w) (ζ w) (fun j => B j w) (v w) y - (√r)⁻¹ * Z y) ∂frameVolume (e w) ≤
        ∫ y, η w y ⬝ᵥ (A w y - starCurvature (he w) (u w) x.1 y) ∂frameVolume (e w) := by
    simp only [h10]
    exact integral_mono (integrable_frameVolume (he w) ((hc2.sub hc1).sub (hZ.const_mul _)))
      (integrable_frameVolume (he w) (hc1.neg.sub hcF)) fun y => by linarith [h9 y]
  refine le_trans ?_ h12
  rw [integral_sub, integral_sub, integral_const_mul (√r)⁻¹]
  · have h13 := mul_le_mul_of_nonneg_left h8 (inv_nonneg.2 hr2.le)
    set I := ∫ y, r * ‖q y - v w y‖ ∂frameVolume (e w)
    have hI0 : 0 ≤ I := integral_nonneg fun y => by positivity
    have h14 : (1 + C + 2 * H₀) / √r * (I + 1) = 2 * H₀ / √r * I + (√r)⁻¹ * (C * (I + 1)) +
      (√r)⁻¹ * (I + 1 + 2 * H₀) := by ring
    have h15 : 0 ≤ (√r)⁻¹ * (I + 1 + 2 * H₀) := by positivity
    linarith
  all_goals exact integrable_frameVolume (he w) (by fun_prop)

end SeibergWitten.LargeField
