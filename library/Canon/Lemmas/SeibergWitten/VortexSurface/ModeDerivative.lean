/-
Derivatives of integrals over the normal discs of a holomorphic curve.
-/
import Canon.Lemmas.Analysis.DiracSystem.Mollify
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscMode
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionCoordinates
import Canon.Lemmas.SeibergWitten.VortexSurface.VectorDerivative

/-!
# Integrals over normal discs along a holomorphic curve

The products of a function with the modes on the normal discs are a function on the curve. Its
derivative is bounded by the function, its derivatives along planes that contain the tangent vectors
of the curve, and all its derivatives times the distance from the curve.

## Main definition

* `SeibergWitten.VortexSurface.tangentDensity`: the terms that bound the derivative.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_pathDeriv_chartVector_le`: derivatives along the curve.
* `SeibergWitten.VortexSurface.exists_sq_fderiv_integral_le`: derivatives of the integrals.
-/

open Complex Filter Manifold MeasureTheory Metric MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Integrals against functions with the decay of a vortex. -/
private theorem exists_sq_integral_le : ∃ J : ℝ, 0 ≤ J ∧ ∀ {ρ : ℝ}, 0 < ρ →
    ∀ {s : ℝ} {I T : ℂ → ℝ}, (∀ z, s ≤ ‖z‖ → I z = 0) → ContinuousOn T (closedBall 0 s) →
      (∀ z, ‖z‖ < s → (1 + ρ * ‖z‖) ^ 3 * |I z| ≤ ρ * T z) →
        (∫ z, I z) ^ 2 ≤ J * ∫ z in ball 0 s, T z ^ 2 := by
  obtain ⟨J, hJ0, hJ⟩ := exists_integral_inv_pow
  refine ⟨J, hJ0, fun {ρ} hρ {s I T} h0 hT h => ?_⟩
  obtain ⟨hJ1, hJ2⟩ := hJ hρ
  have hb {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 s)) : IntegrableOn f (ball 0 s) :=
    (hf.integrableOn_compact (isCompact_closedBall 0 s)).mono_set ball_subset_closedBall
  have h1 (z : ℂ) : 0 < 1 + ρ * ‖z‖ := by positivity
  have h2 : Continuous fun z : ℂ => 1 + ρ * ‖z‖ := by fun_prop
  have h3 (z : ℂ) : ρ ^ 2 * ((1 + ρ * ‖z‖) ^ 6)⁻¹ * ((1 + ρ * ‖z‖) ^ 3 * T z / ρ) =
      ρ * T z / (1 + ρ * ‖z‖) ^ 3 := by
    have h4 := (h1 z).ne'
    field_simp
  have h4 (z : ℂ) :
      ρ ^ 2 * ((1 + ρ * ‖z‖) ^ 6)⁻¹ * ((1 + ρ * ‖z‖) ^ 3 * T z / ρ) ^ 2 = T z ^ 2 := by
    have h4 := (h1 z).ne'
    field_simp
  have h5 : IntegrableOn (fun z => ρ * T z / (1 + ρ * ‖z‖) ^ 3) (ball 0 s) :=
    hb ((continuousOn_const.mul hT).div (h2.pow 3).continuousOn fun z _ => pow_ne_zero 3 (h1 z).ne')
  have h6 := DiracSystem.sq_integral_mul_le (ν := volume.restrict (ball (0 : ℂ) s))
    (h := fun z => ρ ^ 2 * ((1 + ρ * ‖z‖) ^ 6)⁻¹) (f := fun z => (1 + ρ * ‖z‖) ^ 3 * T z / ρ)
    (fun z => by positivity) (hJ1.const_mul _).integrableOn (by simp only [h3]; exact h5)
    (by simp only [h4]; exact hb (hT.pow 2))
  simp only [h3, h4] at h6
  have h7 : |∫ z, I z| ≤ ∫ z in ball 0 s, ρ * T z / (1 + ρ * ‖z‖) ^ 3 :=
    abs_integral_le_integral_abs.trans (integral_le_integral_ball
      (fun z hz => by rw [h0 z hz, abs_zero]) (fun z => abs_nonneg _) h5 fun z hz => by
        rw [le_div_iff₀' (pow_pos (h1 z) 3)]
        exact h z hz)
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h7 2).trans (h6.trans (mul_le_mul_of_nonneg_right ?_
    (integral_nonneg fun z => sq_nonneg _)))
  rw [← hJ2, ← integral_const_mul]
  exact setIntegral_le_integral (hJ1.const_mul _) (.of_forall fun z => by
    show (0 : ℝ) ≤ _ * _
    positivity)

/-- Derivatives of products with modes. -/
private theorem abs_fderiv_inner_modeValue_le {κ ρ r C δ : ℝ} {g : ℂ → ℝ}
    (hC : HasRadialBounds g C δ) (hρ : 0 ≤ ρ) (hr : 0 ≤ r) {a w : ℂ → ℍ[ℝ]} {U : ℂ → SpinorPair}
    {b : ℂ} (ha : DifferentiableAt ℝ a b) (hw : DifferentiableAt ℝ w b)
    (hU : DifferentiableAt ℝ U b) (x : ℂ) :
    (1 + ρ * r) ^ 4 * |fderiv ℝ (fun b => ⟪modeValue κ g ρ r (a b) (w b), U b⟫) b x| ≤
      ρ * ((√(κ / 2) * C * ‖a b‖ + C ^ 2 * ‖w b‖) * ‖fderiv ℝ U b x‖ +
        (√(κ / 2) * C * ‖fderiv ℝ a b x‖ + C ^ 2 * ‖fderiv ℝ w b x‖) * ‖U b‖) := by
  let L : ℍ[ℝ] × ℍ[ℝ] →ₗ[ℝ] SpinorPair :=
    { toFun := fun q => modeValue κ g ρ r q.1 q.2
      map_add' := fun p q => modeValue_add _ _ _ _ _
      map_smul' := fun c q => modeValue_smul _ _ _ _ }
  have h1 : HasFDerivAt (fun b => modeValue κ g ρ r (a b) (w b))
      (L.toContinuousLinearMap.comp ((fderiv ℝ a b).prod (fderiv ℝ w b))) b :=
    L.toContinuousLinearMap.hasFDerivAt.comp b (ha.hasFDerivAt.prodMk hw.hasFDerivAt)
  rw [fderiv_inner_apply ℝ h1.differentiableAt hU, h1.fderiv]
  have h2 := norm_modeValue_le (κ := κ) hC hρ hr (a b) (w b)
  have h3 := norm_modeValue_le (κ := κ) hC hρ hr (fderiv ℝ a b x) (fderiv ℝ w b x)
  have h4 := abs_real_inner_le_norm (modeValue κ g ρ r (a b) (w b)) (fderiv ℝ U b x)
  have h5 := abs_real_inner_le_norm (modeValue κ g ρ r (fderiv ℝ a b x) (fderiv ℝ w b x)) (U b)
  have h6 : 0 ≤ (1 + ρ * r) ^ 4 := by positivity
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h4 h5)) h6).trans ?_
  have h7 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (fderiv ℝ U b x))
  have h8 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (U b))
  linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The terms that bound derivatives along the curve. -/
def tangentDensity (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (v m : ℝ → Y → Fin 3 → ℝ)
    (σ : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair) (p : ℝ × Y) : ℝ :=
  ‖U p.1 p.2‖ ^ 2 + ∑ i, ‖planeDeriv e v m U i p.1 p.2‖ ^ 2 +
    ∑ i, ‖‖σ p.1 p.2‖ • pathDeriv e U p.1 p.2 (unit i)‖ ^ 2

omit [IsManifold (𝓡 3) ∞ Y] in
/-- These terms are not negative. -/
theorem tangentDensity_nonneg (v m : ℝ → Y → Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair)
    (p : ℝ × Y) : 0 ≤ tangentDensity e v m σ U p := by
  unfold tangentDensity
  positivity

/-- These terms are continuous. -/
theorem continuous_tangentDensity (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {v m : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]} {U : ℝ → Y → SpinorPair}
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => U p.1 p.2) :
    Continuous (tangentDensity e v m σ U) := by
  have h1 (k : Fin 4) := (contMDiff_planeDeriv he hv hm hU k).continuous
  have h2 (k : Fin 4) := (contMDiff_pathDeriv he hU (unit k)).continuous
  unfold tangentDensity
  exact ((hU.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ => (h1 i).norm.pow 2)).add
    (continuous_finsetSum _ fun i _ => (hσ.continuous.norm.smul (h2 i)).norm.pow 2)

/-- The derivatives along the base of coordinates. -/
private theorem fderiv_comp_base {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ → Y → W} {Φ : ℂ × ℂ → ℝ × Y}
    {b z : ℂ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => F p.1 p.2)
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ (b, z)) :
    DifferentiableAt ℝ (fun b => F (Φ (b, z)).1 (Φ (b, z)).2) b ∧ ∀ x,
      fderiv ℝ (fun b => F (Φ (b, z)).1 (Φ (b, z)).2) b x =
        pathDeriv e F (Φ (b, z)).1 (Φ (b, z)).2 (chartVector he Φ (b, z) (x, 0)) := by
  have h1 := hF.mdifferentiableAt (x := Φ (b, z)) (by simp)
  have h2 : DifferentiableAt ℝ (fun x => F (Φ x).1 (Φ x).2) (b, z) :=
    (h1.comp (b, z) hΦ).differentiableAt
  have h3 := h2.hasFDerivAt.comp b (hasFDerivAt_prodMk_left (𝕜 := ℝ) b z)
  refine ⟨h3.differentiableAt, fun x => ?_⟩
  rw [← fderiv_comp_chart he h1 hΦ]
  exact congrArg (fun L : ℂ →L[ℝ] W => L x) h3.fderiv

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {κ d d₁ r s K : ℝ} {g : ℂ → ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} [CompactSpace Y]
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hK : 0 ≤ K) (hrd : r ≤ d)
  (hm1 : ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d₁ → m t y ⬝ᵥ m t y = 1)
  (hm2 : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d₁ → ∀ w : ℍ[ℝ],
    imQ (v t y) * w = w * imQ (direction he u y) →
      ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
        C * ‖σ t y‖ * ‖w‖)
include hn hn1 hv hvl hv1 hσ hd hK hrd hm1 hm2

/-- **Derivatives along the curve** in coordinates on the normal discs. -/
theorem exists_norm_pathDeriv_chartVector_le : ∃ C, 0 ≤ C ∧
    ∀ {c : ℍ[ℝ]} {A : ℝ → Y → ℂ} {V : Set (ℝ × Y)} {S : Set ℂ} {Φ : ℂ × ℂ → ℝ × Y},
    IsDiscChart he u v σ foot R r K c A V S Φ → ∀ {U : ℝ → Y → SpinorPair},
    IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < d₁}) U → ∀ {x : ℂ × ℂ}, x ∈ S ×ˢ ball 0 r → ∀ a : ℂ,
    ‖pathDeriv e U (Φ x).1 (Φ x).2 (chartVector he Φ x (a, 0))‖ ≤
      C * √(tangentDensity e v m σ U (Φ x)) * ‖a‖ := by
  obtain ⟨M, hM0, hM⟩ := hσ.exists_norm_alphaPart_le hn1 hv1 hm1 hm2
  obtain ⟨D, hD0, hD⟩ := exists_norm_pathDeriv_sectionCoordinate_sub_le (e := e) hn hn1 hv hv1 hvl
    hσ.contMDiff
  refine ⟨K + M * (1 + D) * K, by positivity, fun {c A V S Φ} h {U} hU {x} hx a => ?_⟩
  obtain ⟨X, hX⟩ : ∃ X, X = chartVector he Φ x (a, 0) := ⟨_, rfl⟩
  have hX1 : ‖X‖ ≤ K * ‖a‖ := by
    simpa [hX] using h.norm_chartVector_le hx hσ.contMDiff hn hv hd hrd (a, 0)
  have hp := h.bijOn.mapsTo hx
  rw [← hX]
  by_cases hU1 : Φ x ∈ tsupport fun p : ℝ × Y => U p.1 p.2
  · obtain ⟨hpΩ, hpd⟩ := hU.2.2 hU1
    have h1 := (h.pathDeriv_chartVector hx hσ.contMDiff hn hv hd hrd (a, 0)).2
    have h2 := hD c h.norm_eq_one (Φ x).1 (Φ x).2 X
    rw [hX, h1, zero_sub, norm_neg, norm_spinorQuotient_eq (hv1 _ _) (hn1 _)
      (imQ_mul_cutSection hn1 hv1) (h.norm_cutSection _ hp.1 hp.2), ← hX] at h2
    have h3 := hM _ _ hpΩ hpd X
    have h4 : ‖pathDeriv e U (Φ x).1 (Φ x).2 (betaPart (v (Φ x).1 (Φ x).2) (m (Φ x).1 (Φ x).2) X)‖ ≤
        √(tangentDensity e v m σ U (Φ x)) * ‖X‖ := by
      rw [pathDeriv_betaPart_eq_sum]
      refine (norm_sum_inner_smul_le _ X).trans (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt ?_) (norm_nonneg X))
      rw [tangentDensity, add_right_comm]
      exact le_add_of_nonneg_left (by positivity)
    have h5 : ‖σ (Φ x).1 (Φ x).2‖ * √(∑ k, ‖pathDeriv e U (Φ x).1 (Φ x).2 (unit k)‖ ^ 2) ≤
        √(tangentDensity e v m σ U (Φ x)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), Finset.mul_sum, tangentDensity]
      simp only [norm_smul, norm_norm, mul_pow]
      exact le_add_of_nonneg_left (by positivity)
    have h6 := norm_sum_inner_smul_le (fun k => pathDeriv e U (Φ x).1 (Φ x).2 (unit k))
      (alphaPart (v (Φ x).1 (Φ x).2) (m (Φ x).1 (Φ x).2) X)
    rw [← pathDeriv_eq_sum] at h6
    rw [← alphaPart_add_betaPart (v (Φ x).1 (Φ x).2) (m (Φ x).1 (Φ x).2) X,
      (isLinearMap_pathDeriv _ _ _).map_add]
    refine (norm_add_le _ _).trans ?_
    have h7 := (norm_nonneg _).trans h4
    have h8 := Real.sqrt_nonneg (tangentDensity e v m σ U (Φ x))
    have h9 := Real.sqrt_nonneg (∑ k, ‖pathDeriv e U (Φ x).1 (Φ x).2 (unit k)‖ ^ 2)
    generalize √(tangentDensity e v m σ U (Φ x)) = T at *
    generalize √(∑ k, ‖pathDeriv e U (Φ x).1 (Φ x).2 (unit k)‖ ^ 2) = Q at *
    have h10 := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right h2 _) hM0)) h9
    have h11 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ M * (1 + D) * ‖X‖ by positivity)
    have h12 := mul_le_mul_of_nonneg_left hX1 (show 0 ≤ T * (1 + M * (1 + D)) by positivity)
    linarith
  · rw [pathDeriv_congr (g := fun _ _ => 0) (notMem_tsupport_iff_eventuallyEq.1 hU1),
      pathDeriv_const, norm_zero]
    positivity

/-- **Derivatives of the products with modes** along the curve. -/
theorem exists_sq_fderiv_integral_le (hg : IsProfile κ g) (hκ : 0 < κ)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
    (hr : 0 < r) (hsr : s < r) (hrd₁ : r ≤ d₁) {a w : ℝ → Y → ℍ[ℝ]} (ha : HasBoundedDerivs e a)
    (hw : HasBoundedDerivs e w) : ∃ C, 0 ≤ C ∧ ∀ {ρ : ℝ}, 0 < ρ →
    ∀ {c : ℍ[ℝ]} {A : ℝ → Y → ℂ} {V : Set (ℝ × Y)} {S : Set ℂ} {Φ : ℂ × ℂ → ℝ × Y},
    IsDiscChart he u v σ foot R r K c A V S Φ → ∀ {U : ℝ → Y → SpinorPair},
    IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < s}) U → ∀ {b : ℂ}, b ∈ S → ∀ {f : ℂ → ℝ},
    (∀ b, f b = ∫ z, ⟪modeValue κ g ρ ‖z‖ (a (Φ (b, 0)).1 (Φ (b, 0)).2)
      (w (Φ (b, 0)).1 (Φ (b, 0)).2), discFunction Φ r U b z⟫) → DifferentiableAt ℝ f b ∧
    ∀ x, fderiv ℝ f b x ^ 2 ≤
      C * (∫ z in ball 0 s, tangentDensity e v m σ U (Φ (b, z))) * ‖x‖ ^ 2 := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_pathDeriv_chartVector_le hn hn1 hv hvl hv1 hσ hd hK hrd hm1
    hm2
  obtain ⟨C₀, δ, hC₀⟩ := hg.exists_radialBounds hκ
  obtain ⟨J, hJ0, hJ⟩ := exists_sq_integral_le
  have hC₀0 := hC₀.nonneg
  have hbound {f : ℝ → Y → ℍ[ℝ]} (hf : HasBoundedDerivs e f) :
      ∃ D, 0 ≤ D ∧ ∀ t y, ‖f t y‖ ≤ D ∧ ∀ h, ‖pathDeriv e f t y h‖ ≤ D * ‖h‖ := by
    obtain ⟨D₁, h1⟩ := hf.exists_norm_le []
    obtain ⟨D₂, h2, h3⟩ := exists_norm_pathDeriv_le_of_forall hf.exists_norm_le
    refine ⟨|D₁| + D₂, by positivity, fun t y => ⟨(h1 t y).trans ((le_abs_self D₁).trans
      (le_add_of_nonneg_right h2)), fun h => (h3 t y h).trans ?_⟩⟩
    gcongr
    exact le_add_of_nonneg_left (abs_nonneg D₁)
  obtain ⟨Da, hDa0, hDa⟩ := hbound ha
  obtain ⟨Dw, hDw0, hDw⟩ := hbound hw
  refine ⟨J * ((√(κ / 2) * C₀ * Da + C₀ ^ 2 * Dw) * (C₁ + K)) ^ 2, by positivity,
    fun {ρ} hρ {c A V S Φ} h {U} hU {b} hb {f} hf => ?_⟩
  have hU' : IsTestField {p | ‖σ p.1 p.2‖ < s} U := ⟨hU.1, hU.2.1, hU.2.2.trans inter_subset_right⟩
  have hU₁ : IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < d₁}) U := ⟨hU.1, hU.2.1, hU.2.2.trans
    (inter_subset_inter_right _ fun p hp => (lt_trans hp hsr).trans_le hrd₁)⟩
  obtain ⟨h1, h2⟩ := h.contDiffOn_inner_modeValue hg hρ hn1 hv1 hσ hr hsr ha.contMDiff hw.contMDiff
    hU'
  rw [funext hf]
  refine ⟨((AngularForm.contDiffOn_integral h.isOpen_base h1 continuousOn_const h2).contDiffAt
    (h.isOpen_base.mem_nhds hb)).differentiableAt (by simp), fun x => ?_⟩
  rw [AngularForm.fderiv_integral_apply h.isOpen_base h1 continuousOn_const h2 hb]
  refine (hJ hρ (s := s) (T := fun z => (√(κ / 2) * C₀ * Da + C₀ ^ 2 * Dw) * (C₁ + K) * ‖x‖ *
    √(tangentDensity e v m σ U (Φ (b, z)))) (fun z hz => ?_) ?_ fun z hz => ?_).trans_eq ?_
  · have h3 : (fun b => ⟪modeValue κ g ρ ‖z‖ (a (Φ (b, 0)).1 (Φ (b, 0)).2)
        (w (Φ (b, 0)).1 (Φ (b, 0)).2), discFunction Φ r U b z⟫) =ᶠ[𝓝 b] fun _ => 0 := by
      filter_upwards [(Continuous.prodMk_left z).continuousAt.eventually
        (h.discFunction_eventuallyEq_zero hn1 hv1 hσ hsr hU' (x := (b, z)) hb hz)] with b' hb'
      rw [hb', inner_zero_right]
    rw [h3.fderiv_eq]
    simp
  · have h3 : ContinuousOn (fun z => Φ (b, z)) (closedBall 0 s) :=
      h.contMDiffOn.continuousOn.comp (Continuous.prodMk_right b).continuousOn fun z hz =>
        ⟨hb, closedBall_subset_ball hsr hz⟩
    exact continuousOn_const.mul
      (((continuous_tangentDensity he hv hm hσ.contMDiff hU.1).comp_continuousOn h3).sqrt)
  · have hz0 : (b, z) ∈ S ×ˢ ball (0 : ℂ) r := ⟨hb, mem_ball_zero_iff.2 (hz.trans hsr)⟩
    have hb0 : (b, (0 : ℂ)) ∈ S ×ˢ ball (0 : ℂ) r := ⟨hb, mem_ball_self hr⟩
    obtain ⟨hUd, hUx⟩ := fderiv_comp_base (he := he) hU.1 (h.mdifferentiableAt hz0)
    obtain ⟨had, hax⟩ := fderiv_comp_base (he := he) ha.contMDiff (h.mdifferentiableAt hb0)
    obtain ⟨hwd, hwx⟩ := fderiv_comp_base (he := he) hw.contMDiff (h.mdifferentiableAt hb0)
    have h3 : (fun b => ⟪modeValue κ g ρ ‖z‖ (a (Φ (b, 0)).1 (Φ (b, 0)).2)
        (w (Φ (b, 0)).1 (Φ (b, 0)).2), discFunction Φ r U b z⟫) =
          fun b => ⟪modeValue κ g ρ ‖z‖ (a (Φ (b, 0)).1 (Φ (b, 0)).2) (w (Φ (b, 0)).1 (Φ (b, 0)).2),
            U (Φ (b, z)).1 (Φ (b, z)).2⟫ :=
      funext fun b => congrArg _ (indicator_of_mem hz0.2 _)
    have h4 := abs_fderiv_inner_modeValue_le (κ := κ) hC₀ hρ.le (norm_nonneg z) had hwd hUd x
    rw [hUx, hax, hwx] at h4
    rw [h3]
    have h5 := h.norm_chartVector_le hb0 hσ.contMDiff hn hv hd hrd (x, 0)
    rw [norm_zero, add_zero] at h5
    have h6 := hC₁ h hU₁ hz0 x
    have h7 : ‖U (Φ (b, z)).1 (Φ (b, z)).2‖ ≤ √(tangentDensity e v m σ U (Φ (b, z))) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [tangentDensity, add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    have h8 {f : ℝ → Y → ℍ[ℝ]} {D : ℝ} (hD : 0 ≤ D) (hf : ∀ t y, ‖f t y‖ ≤ D ∧ ∀ h,
        ‖pathDeriv e f t y h‖ ≤ D * ‖h‖) : ‖pathDeriv e f (Φ (b, 0)).1 (Φ (b, 0)).2
          (chartVector he Φ (b, 0) (x, 0))‖ ≤ D * (K * ‖x‖) :=
      ((hf _ _).2 _).trans (mul_le_mul_of_nonneg_left h5 hD)
    have h9 := h8 hDa0 hDa
    have h10 := h8 hDw0 hDw
    have h11 := (hDa (Φ (b, 0)).1 (Φ (b, 0)).2).1
    have h12 := (hDw (Φ (b, 0)).1 (Φ (b, 0)).2).1
    have h13 : 0 ≤ √(κ / 2) * C₀ := by positivity
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_add_of_nonneg_right
      (mul_nonneg hρ.le (norm_nonneg z))) (by norm_num : 3 ≤ 4)) (abs_nonneg _)).trans (h4.trans
        (mul_le_mul_of_nonneg_left ((add_le_add
          (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left h11 h13)
            (mul_le_mul_of_nonneg_left h12 (sq_nonneg C₀))) h6 (norm_nonneg _) (by positivity))
          (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left h9 h13)
            (mul_le_mul_of_nonneg_left h10 (sq_nonneg C₀))) h7 (norm_nonneg _)
              (by positivity))).trans_eq ?_) hρ.le))
    ring
  · rw [integral_congr_ae (.of_forall fun z => by
      show _ = (((√(κ / 2) * C₀ * Da + C₀ ^ 2 * Dw) * (C₁ + K)) ^ 2 * ‖x‖ ^ 2) *
        tangentDensity e v m σ U (Φ (b, z))
      simp only [mul_pow, Real.sq_sqrt (tangentDensity_nonneg v m σ U _)]), integral_const_mul]
    ring

end SeibergWitten.VortexSurface
