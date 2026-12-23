/-
The nearest modes on one normal disc of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscFunction
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscOperator

/-!
# The nearest mode on a normal disc

On the normal discs of a holomorphic curve the linearised Seiberg-Witten equations bound the
distance of a slow variation from the modes of the first type, and their formal adjoint bounds that
of a slow value from the modes of the second type.

## Main definition

* `SeibergWitten.VortexSurface.slowDensity`: the terms that bound the distance.

## Main result

* `SeibergWitten.VortexSurface.exists_mode_disc`: the distance from the nearest mode.
-/

open Complex Filter Manifold MeasureTheory Metric MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine Set
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Modes decay. -/
theorem norm_modeValue_le {κ ρ r C δ : ℝ} {g : ℂ → ℝ} (hC : HasRadialBounds g C δ) (hρ : 0 ≤ ρ)
    (hr : 0 ≤ r) (q w : ℍ[ℝ]) : (1 + ρ * r) ^ 4 * ‖modeValue κ g ρ r q w‖ ≤
      ρ * (√(κ / 2) * C * ‖q‖ + C ^ 2 * ‖w‖) := by
  have ht : 0 ≤ ρ * r := by positivity
  have h2 := hC.one_sub_nonneg (ρ * r) ht
  have h3 := (hC.mul_one_sub_le (ρ * r) ht).trans
    (mul_le_of_le_one_right hC.nonneg (hC.exp_neg_le_one ht))
  have h4 := (hC.mul_one_add_le (ρ * r) ht).trans
    (mul_le_of_le_one_right hC.nonneg (hC.exp_neg_le_one ht))
  have h5 := mul_le_mul (hC.exp_le ht) h4 (by positivity) hC.nonneg
  rw [modeValue, norm_smul, Real.norm_of_nonneg hρ, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (norm_toLp_pair_le _ _)
    (by positivity)).trans ?_) hρ
  rw [norm_smul, norm_smul, norm_neg, norm_mul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg h2, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs, mul_add]
  refine add_le_add ?_ ?_
  · have h6 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (Real.sqrt_nonneg (κ / 2)) (norm_nonneg q))
    linarith
  · have h6 := mul_le_mul_of_nonneg_right h5 (norm_nonneg w)
    linarith

/-- Differences of modes decay. -/
theorem norm_modeValue_sub_le {κ ρ r C δ : ℝ} {g : ℂ → ℝ} (hC : HasRadialBounds g C δ)
    (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (q q' w w' : ℍ[ℝ]) :
    (1 + ρ * r) ^ 4 * ‖modeValue κ g ρ r q w - modeValue κ g ρ r q' w'‖ ≤
      ρ * (√(κ / 2) * C * ‖q - q'‖ + C ^ 2 * ‖w - w'‖) := by
  have h1 := modeValue_add (κ := κ) (g := g) (ρ := ρ) r (q - q') q' (w - w') w'
  rw [sub_add_cancel, sub_add_cancel] at h1
  rw [h1, add_sub_cancel_right]
  exact norm_modeValue_le hC hρ hr _ _

/-- A function with the decay of a vortex, in lengths `ρ⁻¹`. -/
theorem exists_integral_inv_pow : ∃ I : ℝ, 0 ≤ I ∧ ∀ {ρ : ℝ}, 0 < ρ →
    Integrable (fun z : ℂ => ((1 + ρ * ‖z‖) ^ 6)⁻¹) ∧
      ρ ^ 2 * ∫ z : ℂ, ((1 + ρ * ‖z‖) ^ 6)⁻¹ = I := by
  have h1 : Integrable fun z : ℂ => ((1 + ‖z‖) ^ 6)⁻¹ := by
    refine (integrable_one_add_norm (E := ℂ) (μ := volume) (r := 6)
      (by rw [finrank_real_complex]; norm_num)).congr (.of_forall fun z => ?_)
    show (1 + ‖z‖) ^ (-6 : ℝ) = _
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  refine ⟨∫ z : ℂ, ((1 + ‖z‖) ^ 6)⁻¹, integral_nonneg fun z => by positivity, fun {ρ} hρ => ?_⟩
  have h2 (z : ℂ) : ‖ρ • z‖ = ρ * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hρ.le]
  have h3 := h1.comp_smul hρ.ne'
  have h4 := Measure.integral_comp_smul volume (fun z : ℂ => ((1 + ‖z‖) ^ 6)⁻¹) ρ
  simp only [h2] at h3 h4
  refine ⟨h3, ?_⟩
  rw [h4, finrank_real_complex, abs_of_pos (by positivity), smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity)]

/-- Sums of squares of terms of different kinds. -/
private theorem sq_add_sq_le {C a s ρ u x y : ℝ} {d : Fin 4 → ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ C * (a + s * ∑ k, d k + (ρ * s + 1) * u)) (hy : y ≤ C * s * u) :
    x ^ 2 + ρ ^ 2 * y ^ 2 ≤
      17 * C ^ 2 * (a ^ 2 + ∑ k, (s * d k) ^ 2 + ρ ^ 2 * (s * u) ^ 2 + u ^ 2) := by
  have h1 := pow_le_pow_left₀ hx0 hx 2
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hy 2) (sq_nonneg ρ)
  have h3 : (∑ k, s * d k) ^ 2 ≤ 4 * ∑ k, (s * d k) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => s * d k)
  rw [← Finset.mul_sum] at h3
  generalize ∑ k, (s * d k) ^ 2 = D at *
  generalize s * ∑ k, d k = E at *
  have h4 : (a + E + (ρ * s + 1) * u) ^ 2 ≤ 4 * (a ^ 2 + E ^ 2 + ρ ^ 2 * (s * u) ^ 2 + u ^ 2) := by
    nlinarith [sq_nonneg (a - E), sq_nonneg (a - ρ * s * u), sq_nonneg (a - u),
      sq_nonneg (E - ρ * s * u), sq_nonneg (E - u), sq_nonneg (ρ * s * u - u)]
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg C)
  have h6 := mul_le_mul_of_nonneg_left h3 (sq_nonneg C)
  have h7 : 0 ≤ C ^ 2 * (a ^ 2 + ρ ^ 2 * (s * u) ^ 2 + u ^ 2) := by positivity
  have h8 : 0 ≤ C ^ 2 * D := by nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg E)]
  nlinarith

/-- The square of a sum of two terms, one of which decays. -/
private theorem sq_mul_le {ρ t x a b D : ℝ} (ht : 0 ≤ t) (hx0 : 0 ≤ x) (hb0 : 0 ≤ b)
    (hx : x ≤ a + b) (hb : (1 + t) ^ 3 * b ≤ D) :
    ρ ^ 2 * x ^ 2 ≤ 2 * ρ ^ 2 * a ^ 2 + 2 * D ^ 2 * (ρ ^ 2 * ((1 + t) ^ 6)⁻¹) := by
  have h1 : b ^ 2 ≤ D ^ 2 * ((1 + t) ^ 6)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h2 := pow_le_pow_left₀ (by positivity) hb 2
    linarith
  have h2 : x ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    have h3 := pow_le_pow_left₀ hx0 hx 2
    nlinarith [sq_nonneg (a - b)]
  have h3 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left h1 zero_le_two) _)) (sq_nonneg ρ)
  linarith

/-- Integrals of functions that vanish off a ball. -/
theorem integral_le_integral_ball {F G : ℂ → ℝ} {s : ℝ} (h0 : ∀ z, s ≤ ‖z‖ → F z = 0)
    (hF : ∀ z, 0 ≤ F z) (hG : IntegrableOn G (ball 0 s)) (h : ∀ z, ‖z‖ < s → F z ≤ G z) :
    ∫ z, F z ≤ ∫ z in ball 0 s, G z := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : ℂ) s) fun z hz =>
    h0 z (not_lt.1 fun h => hz (mem_ball_zero_iff.2 h))]
  exact integral_mono_of_nonneg (.of_forall hF) hG
    ((ae_restrict_iff' measurableSet_ball).2 (.of_forall fun z hz => h z (mem_ball_zero_iff.1 hz)))

/-- The linearised equations on flat space at functions that agree near a point. -/
private theorem flatHessian_congr {s : ℝ} {v n : Fin 3 → ℝ} {τ ν : ℍ[ℝ]} {A φ : ℂ → ℍ[ℝ]}
    {U U' : ℂ → SpinorPair} {b z : ℂ} (h : U =ᶠ[𝓝 z] U') :
    flatHessian s v n τ ν A φ (fun _ => U) b z = flatHessian s v n τ ν A φ (fun _ => U') b z := by
  rw [flatHessian_const, flatHessian_const, h.fderiv_eq, h.self_of_nhds]

private theorem flatHessian_zero (s : ℝ) (v n : Fin 3 → ℝ) (τ ν : ℍ[ℝ]) (A φ : ℂ → ℍ[ℝ]) (b z : ℂ) :
    flatHessian s v n τ ν A φ (fun _ _ => 0) b z = 0 := by
  have h1 (q : ℍ[ℝ]) : pathSymbol s q 0 = 0 := map_zero (symbolBilin s q)
  rw [flatHessian_const]
  simp [h1, fieldTerm]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The terms that bound the distance of a slow variation from the modes for `s = 1`, and that of a
slow value for `s = -1`. -/
def slowDensity (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (κ : ℝ) (g : ℂ → ℝ) (s ρ : ℝ)
    (P σ B : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair) (p : ℝ × Y) : ℝ :=
  ‖pathHessian he u s (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) U p.1 p.2‖ ^ 2 +
    ∑ i, ‖‖σ p.1 p.2‖ • pathDeriv e U p.1 p.2 (unit i)‖ ^ 2 +
    ρ ^ 2 * ‖‖σ p.1 p.2‖ • U p.1 p.2‖ ^ 2 + ‖U p.1 p.2‖ ^ 2

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {κ d r r' s K : ℝ} {g : ℂ → ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The terms of the estimate are integrable on normal discs. -/
theorem IsDiscChart.integrableOn_slowDensity (hu : ContMDiff (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B) (hg : IsProfile κ g)
    {ρ : ℝ} (hρ : 0 < ρ) (hr : r' < r) {c : ℍ[ℝ]} {A : ℝ → Y → ℂ} {V : Set (ℝ × Y)} {S : Set ℂ}
    {Φ : ℂ × ℂ → ℝ × Y} (h : IsDiscChart he u v σ foot R r K c A V S Φ) {U : ℝ → Y → SpinorPair}
    (hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => U p.1 p.2) {b : ℂ}
    (hb : b ∈ S) :
    IntegrableOn (fun z => slowDensity he u v κ g s ρ P σ B U (Φ (b, z))) (ball 0 r') := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 := fun y => dotProduct_direction_self he u (hu0 y)
  obtain ⟨h1, h2⟩ := contMDiff_vortexForm_vortexSpinor hg hρ hn hn1 hv hv1 hσ.contMDiff
    hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul (κ := κ)
  have h3 := (contMDiff_pathHessian (he := he) hu hu0 h1 h2 hU s).continuous
  have h4 (i : Fin 4) := (contMDiff_pathDeriv he hU (unit i)).continuous
  have h5 := hσ.contMDiff.continuous
  have h6 : Continuous (slowDensity he u v κ g s ρ P σ B U) := by
    unfold slowDensity
    exact (((h3.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
      ((h5.norm.smul (h4 i)).norm.pow 2))).add (((h5.norm.smul hU.continuous).norm.pow 2).const_mul
        _)).add (hU.continuous.norm.pow 2)
  have h7 : ContinuousOn (fun z => Φ (b, z)) (closedBall 0 r') :=
    h.contMDiffOn.continuousOn.comp (Continuous.prodMk_right b).continuousOn fun z hz =>
      ⟨hb, closedBall_subset_ball hr hz⟩
  exact ((h6.comp_continuousOn h7).integrableOn_compact (isCompact_closedBall 0 r')).mono_set
    ball_subset_closedBall

section Centre

variable {c : ℍ[ℝ]} {A : ℝ → Y → ℂ} {V : Set (ℝ × Y)} {S : Set ℂ} {Φ : ℂ × ℂ → ℝ × Y}
  (h : IsDiscChart he u v σ foot R r K c A V S Φ)
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : IsNormalSection he u v Ω σ P B) (hr : 0 < r) {b : ℂ} (hb : b ∈ S)
include h hn1 hv1 hσ hr hb

/-- A frame for a flat vortex at the centre of a normal disc. -/
theorem IsDiscChart.exists_isFlatFrame {q : ℝ × Y} (hq : Φ (b, 0) = q) (hqΩ : q ∈ Ω) {d : ℝ}
    (hrd : r ≤ d) (hm : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → ∀ w : ℍ[ℝ],
      imQ (v t y) * w = w * imQ (direction he u y) →
        ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
          C * ‖σ t y‖ * ‖w‖) :
    σ q.1 q.2 = 0 ∧ normalVector e σ q.1 q.2 (cutSection he u v c q.1 q.2) * imQ (m q.1 q.2) =
      imQ (v q.1 q.2) * normalVector e σ q.1 q.2 (cutSection he u v c q.1 q.2) ∧
    ∃ τ, IsFlatFrame (v q.1 q.2) (direction he u q.2) τ
      (normalVector e σ q.1 q.2 (cutSection he u v c q.1 q.2)) (cutSection he u v c q.1 q.2) := by
  have hb0 : (b, (0 : ℂ)) ∈ S ×ˢ ball (0 : ℂ) r := ⟨hb, mem_ball_self hr⟩
  have hqV := h.bijOn.mapsTo hb0
  rw [hq] at hqV
  have h0 : σ q.1 q.2 = 0 := by
    rw [← norm_eq_zero, ← hq, h.norm_eq hn1 hv1 hσ hb0, norm_zero]
  have ha := imQ_mul_cutSection (he := he) (c := c) hn1 hv1 (t := q.1) (y := q.2)
  have hq1 := h.norm_cutSection q hqV.1 hqV.2
  obtain ⟨C, hC⟩ := hm
  have h1 := hC q.1 q.2 hqΩ (hqV.1.trans_le hrd) _ ha
  rw [h0, norm_zero, mul_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
  exact ⟨h0, h1, VortexSurface.exists_isFlatFrame (hv1 q.1 q.2) (hn1 q.2)
    ((hσ.norm_normalVector h0 hqΩ ha).trans hq1) hq1 ha⟩

/-- Functions with support in `Ω` vanish near the normal discs with other centres. -/
theorem IsDiscChart.eventually_eq_zero (hd : IsRetraction e σ d foot R) (hrd : r ≤ d)
    (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {U : ℝ → Y → W} (hU : IsTestField Ω U)
    (hq : Φ (b, 0) ∉ Ω) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    ∀ᶠ p : ℝ × Y in 𝓝 (Φ (b, z)), U p.1 p.2 = 0 := by
  have hb0 : (b, (0 : ℂ)) ∈ S ×ˢ ball (0 : ℂ) r := ⟨hb, mem_ball_self hr⟩
  have hbz : (b, z) ∈ S ×ˢ ball (0 : ℂ) r := ⟨hb, hz⟩
  refine notMem_tsupport_iff_eventuallyEq.1 fun h1 => hq (hΩ (Φ (b, z)) (Φ (b, 0))
    ((h.bijOn.mapsTo hbz).1.trans_le hrd) ((h.bijOn.mapsTo hb0).1.trans_le hrd) ?_ (hU.2.2 h1))
  rw [h.foot_eq hn1 hv1 hσ hd hrd hbz, h.foot_eq hn1 hv1 hσ hd hrd hb0]

end Centre

variable [T2Space Y] [CompactSpace Y]
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
  (hml : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e m l t y‖ ≤ C)
  (hσ : IsNormalSection he u v Ω σ P B) (hd : IsRetraction e σ d foot R)
  (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
    (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
  (hg : IsProfile κ g) (hκ : 0 < κ) (hK : 0 ≤ K) (hrd : r ≤ d) (hr : r' < r)
  (hs : s = 1 ∨ s = -1)
include hn hn1 hv hvl hv1 hm hml hσ hd hc hg hκ hK hrd hr hs

/-- **The linearised equations in the normal plane** of a point of the curve. -/
private theorem exists_integral_flatHessian_le : ∃ C, 0 ≤ C ∧ ∀ {ρ : ℝ}, 1 ≤ ρ →
    ∀ {c : ℍ[ℝ]} {A : ℝ → Y → ℂ} {V : Set (ℝ × Y)} {S : Set ℂ} {Φ : ℂ × ℂ → ℝ × Y},
    IsDiscChart he u v σ foot R r K c A V S Φ → ∀ {U : ℝ → Y → SpinorPair},
    IsTestField {p | ‖σ p.1 p.2‖ < r'} U →
    (∀ t y, slowHalf s (v t y) (m t y) (direction he u y) (U t y) = U t y) →
    ∀ {b : ℂ}, b ∈ S → ∀ {q : ℝ × Y}, Φ (b, 0) = q → q ∈ Ω → m q.1 q.2 ⬝ᵥ m q.1 q.2 = 1 →
    normalVector e σ q.1 q.2 (cutSection he u v c q.1 q.2) * imQ (m q.1 q.2) =
      imQ (v q.1 q.2) * normalVector e σ q.1 q.2 (cutSection he u v c q.1 q.2) →
    ∀ {τ : ℍ[ℝ]} (hτ : IsFlatFrame (v q.1 q.2) (direction he u q.2) τ
      (normalVector e σ q.1 q.2 (cutSection he u v c q.1 q.2)) (cutSection he u v c q.1 q.2)),
    IntegrableOn (fun z => slowDensity he u v κ g s ρ P σ B U (Φ (b, z))) (ball 0 r') →
    ∫ z, (‖((hτ.halfIsometry (-s)).symm (flatHessian s (v q.1 q.2) (direction he u q.2) τ
      (normalVector e σ q.1 q.2 (cutSection he u v c q.1 q.2))
      (flatForm g ρ (v q.1 q.2) (normalVector e σ q.1 q.2 (cutSection he u v c q.1 q.2)))
      (flatSpinor κ g ρ (direction he u q.2) (cutSection he u v c q.1 q.2))
      (fun _ => discFunction Φ r U b) 0 z)).snd‖ ^ 2 +
        ρ ^ 2 * ‖((hτ.halfIsometry s).symm (discFunction Φ r U b z)).snd‖ ^ 2) ≤
      C * ∫ z in ball 0 r', slowDensity he u v κ g s ρ P σ B U (Φ (b, z)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_snd_flatHessian_le hn hn1 hv hvl hv1 hm hml hσ hd hc hg hκ hK
    hrd hs
  refine ⟨17 * C ^ 2, by positivity,
    fun {ρ} hρ {c A V S Φ} h {U} hU hUs {b} hb {q} hq hqΩ hmq hmν {τ} hτ hG => ?_⟩
  rw [← integral_const_mul]
  refine integral_le_integral_ball (fun z hz => ?_) (fun z => by positivity) (hG.const_mul _)
    fun z hz => ?_
  · have h1 : discFunction Φ r U b =ᶠ[𝓝 z] fun _ => 0 :=
      (Continuous.prodMk_right b).continuousAt.eventually
        (h.discFunction_eventuallyEq_zero hn1 hv1 hσ hr hU (x := (b, z)) hb hz)
    rw [flatHessian_congr h1, flatHessian_zero, h1.self_of_nhds, map_zero, map_zero]
    simp
  · have hzr : z ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 (hz.trans hr)
    have h1 : discFunction Φ r U b =ᶠ[𝓝 z] fun z => U (Φ (b, z)).1 (Φ (b, z)).2 := by
      filter_upwards [isOpen_ball.mem_nhds hzr] with w hw using indicator_of_mem hw _
    rw [flatHessian_congr h1, h1.self_of_nhds]
    have h2 : (b, z) ∈ S ×ˢ ball (0 : ℂ) r := ⟨hb, hzr⟩
    obtain ⟨h3, h4⟩ := hC hρ h hU.1 hUs h2 ((h.foot_eq hn1 hv1 hσ hd hrd h2).trans hq) hqΩ hmq hmν
      hτ
    refine (sq_add_sq_le (norm_nonneg _) (norm_nonneg _) h3 h4).trans_eq ?_
    simp only [slowDensity, norm_smul, norm_norm]

/-- **The nearest mode** on one normal disc. The spinors of the modes at the centre are multiples of
`a`. -/
theorem exists_mode_disc : ∃ C N : ℝ, 0 ≤ C ∧ 0 < N ∧ ∀ {ρ : ℝ}, 1 ≤ ρ →
    ∀ {c : ℍ[ℝ]} {A : ℝ → Y → ℂ} {V : Set (ℝ × Y)} {S : Set ℂ} {Φ : ℂ × ℂ → ℝ × Y},
    IsDiscChart he u v σ foot R r K c A V S Φ → ∀ {U : ℝ → Y → SpinorPair},
    IsTestField {p | ‖σ p.1 p.2‖ < r'} U →
    (∀ t y, slowHalf s (v t y) (m t y) (direction he u y) (U t y) = U t y) →
    ∀ {b : ℂ}, b ∈ S → ∀ {q : ℝ × Y}, Φ (b, 0) = q → q ∈ Ω → m q.1 q.2 ⬝ᵥ m q.1 q.2 = 1 →
    normalVector e σ q.1 q.2 (cutSection he u v c q.1 q.2) * imQ (m q.1 q.2) =
      imQ (v q.1 q.2) * normalVector e σ q.1 q.2 (cutSection he u v c q.1 q.2) →
    IntegrableOn (fun z => slowDensity he u v κ g s ρ P σ B U (Φ (b, z))) (ball 0 r') →
    ∀ {τ : ℍ[ℝ]} (hτ : IsFlatFrame (v q.1 q.2) (direction he u q.2) τ
      (normalVector e σ q.1 q.2 (cutSection he u v c q.1 q.2)) (cutSection he u v c q.1 q.2))
      {n : Fin 3 → ℝ} {a : ℍ[ℝ]} {F : ℍ[ℝ] → ℍ[ℝ]}, ‖a‖ = 1 → n ⬝ᵥ n = 1 →
    imQ n * a = -(a * imQ (direction he u q.2)) → IsLinearMap ℝ F →
    (∀ k z : ℂ, modeValue κ g ρ ‖z‖ (F (k.re • a + k.im • (a * imQ (direction he u q.2))))
      (k.re • a + k.im • (a * imQ (direction he u q.2))) = hτ.halfIsometry s (WithLp.toLp 2
        ((ρ * conj k) • translationMode κ (realConnection g) (profileSection g) (ρ * z), 0))) →
    ∀ {W : ℍ[ℝ]}, nearSpinor κ g ρ N n (direction he u q.2) F (discFunction Φ r U b) = W →
      (∃ k : ℂ, W = k.re • a + k.im • (a * imQ (direction he u q.2))) ∧
      N * ‖W‖ ^ 2 ≤ ∫ z in ball 0 r', ‖U (Φ (b, z)).1 (Φ (b, z)).2‖ ^ 2 ∧
      ∀ {D : ℝ} {X : ℂ → SpinorPair},
        (∀ z ∈ ball 0 r', (1 + ρ * ‖z‖) ^ 3 * ‖modeValue κ g ρ ‖z‖ (F W) W - X z‖ ≤ D) →
          ∫ z in ball 0 r', ρ ^ 2 * ‖U (Φ (b, z)).1 (Φ (b, z)).2 - X z‖ ^ 2 ≤
            C * (∫ z in ball 0 r', slowDensity he u v κ g s ρ P σ B U (Φ (b, z))) + C * D ^ 2 := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_integral_flatHessian_le hn hn1 hv hvl hv1 hm hml hσ hd hc hg hκ
    hK hrd hr hs
  obtain ⟨C₂, N, hC₂, hN, h2⟩ := exists_integral_norm_sub_modeValue_le hg hκ
  obtain ⟨J, hJ0, hJ⟩ := exists_integral_inv_pow
  refine ⟨2 * C₂ * C₁ + 2 * J, N, by positivity, hN, fun {ρ} hρ {c A V S Φ} h {U} hU hUs {b} hb {q}
    hq hqΩ hmq hmν hG {τ} hτ {n a F} ha hn2 hna hF hM {W} hW => ?_⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  obtain ⟨hUb, hUc⟩ := h.contDiff_discFunction hn1 hv1 hσ hr hU hb
  obtain ⟨h3, h4, h5, h6⟩ := h2 hτ hs ha hn2 hna hF hρ0 hM hUb hUc hW
  have hUz (z : ℂ) (hz : z ∈ ball (0 : ℂ) r') :
      discFunction Φ r U b z = U (Φ (b, z)).1 (Φ (b, z)).2 :=
    indicator_of_mem (ball_subset_ball hr.le hz) _
  refine ⟨h3, h4.trans_eq ?_, fun {D X} hX => ?_⟩
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : ℂ) r') fun z hz => ?_]
    · exact setIntegral_congr_fun measurableSet_ball fun z hz => by rw [hUz z hz]
    · rw [(h.discFunction_eventuallyEq_zero hn1 hv1 hσ hr hU (x := (b, z)) hb
        (not_lt.1 fun h => hz (mem_ball_zero_iff.2 h))).self_of_nhds]
      simp
  · have h7 (z : ℂ) (hz : z ∈ ball (0 : ℂ) r') : ρ ^ 2 * ‖U (Φ (b, z)).1 (Φ (b, z)).2 - X z‖ ^ 2 ≤
        2 * ρ ^ 2 * ‖discFunction Φ r U b z - modeValue κ g ρ ‖z‖ (F W) W‖ ^ 2 +
          2 * D ^ 2 * (ρ ^ 2 * ((1 + ρ * ‖z‖) ^ 6)⁻¹) := by
      rw [← hUz z hz]
      exact sq_mul_le (by positivity) (norm_nonneg _) (norm_nonneg _)
        (norm_sub_le_norm_sub_add_norm_sub _ _ _) (hX z hz)
    obtain ⟨hJ1, hJ2⟩ := hJ hρ0
    have h8 := h5.const_mul (2 * ρ ^ 2)
    have h9 := (hJ1.const_mul (ρ ^ 2)).const_mul (2 * D ^ 2)
    refine (integral_mono_of_nonneg (.of_forall fun z => by positivity)
      (h8.add h9).integrableOn ((ae_restrict_iff' measurableSet_ball).2 (.of_forall h7))).trans ?_
    refine (setIntegral_le_integral (h8.add h9) (.of_forall fun z => ?_)).trans ?_
    · show (0 : ℝ) ≤ _ * _ + _ * _
      positivity
    refine (integral_add h8 h9).trans_le ?_
    rw [integral_const_mul, integral_const_mul, integral_const_mul, hJ2]
    have h10 := mul_le_mul_of_nonneg_left (hC₁ hρ h hU hUs hb hq hqΩ hmq hmν hτ hG) hC₂.le
    have h11 : 0 ≤ ∫ z in ball 0 r', slowDensity he u v κ g s ρ P σ B U (Φ (b, z)) :=
      integral_nonneg fun z => by unfold slowDensity; positivity
    have h12 := mul_nonneg (mul_nonneg zero_le_two hJ0) h11
    have h13 : 0 ≤ 2 * C₂ * C₁ * D ^ 2 := by positivity
    linarith

end SeibergWitten.VortexSurface
