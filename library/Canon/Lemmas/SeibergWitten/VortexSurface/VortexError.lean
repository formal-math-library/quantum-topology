/-
The errors of the vortex along a holomorphic curve in the Seiberg-Witten equations are exponentially
small far from the curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds

/-!
# The size of the errors of the vortex along a curve

The vortex of width `ρ⁻¹` along the zeros of a normal section solves the Dirac equation up to a
bounded term that decays exponentially in lengths `ρ⁻¹`. So it does with the curvature equation, if
the curvature of the vacuum is taken as a perturbation.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.exists_norm_pathCurvature_vortex_le`
* `SeibergWitten.VortexSurface.IsNormalSection.exists_norm_pathDirac_vortex_le`
* `SeibergWitten.VortexSurface.norm_vortexSpinor_mul_sub_le`: the vector of the spinor.
-/

open Manifold SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Filter Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {σ P B : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}

/-- The normal vectors depend linearly on the spinors. -/
theorem normalVector_smul (c : ℝ) (w : ℍ[ℝ]) :
    normalVector e σ t y (c • w) = c • normalVector e σ t y w := by
  simp only [normalVector, Finset.smul_sum, smul_smul, real_inner_smul_right]

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ ρ C K M δ : ℝ} {g : ℂ → ℝ}

/-- The normal vectors are bounded. -/
theorem HasFieldBounds.norm_normalVector_le (hK : HasFieldBounds he u v σ P B K) (t : ℝ) (y : Y)
    (w : ℍ[ℝ]) : ‖normalVector e σ t y w‖ ≤ 4 * K * ‖w‖ := by
  refine (norm_sum_le_of_le _ (n := fun _ => K * ‖w‖) fun k _ => ?_).trans_eq (by simp; ring)
  rw [norm_smul, norm_unit, mul_one]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
  exact (hK.norm_deriv_le t y _).trans_eq (by rw [norm_unit, mul_one])

/-- The imaginary part is not larger than the quaternion. -/
theorem norm_im_le (q : ℍ[ℝ]) : ‖q.im‖ ≤ ‖q‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [sq, sq, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def', Quaternion.normSq_def']
  simp [sq_nonneg]

/-- The first order of the Dirac operator of the section that is missing in `P` and `B`. -/
def diracDefect (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (σ P B : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  pathDirac he u P σ t y -
    (1 / 2 : ℝ) • (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) * B t y)

/-- The missing first order is continuous. -/
theorem continuous_diracDefect (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => P p.1 p.2)
    (hB : Continuous fun p : ℝ × Y => B p.1 p.2) :
    Continuous fun p : ℝ × Y => diracDefect he u σ P B p.1 p.2 := by
  have h1 := (contMDiff_pathDirac hn hP hσ).continuous
  have h2 := (contMDiff_pathGradient (c := fun t y => ‖σ t y‖ ^ 2) he
    (isSmoothFunctionFamily_norm_sq hσ)).continuous
  have h3 : Continuous fun p : ℝ × Y =>
      star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) p.1 p.2) * B p.1 p.2 := h2.star.mul hB
  exact h1.sub (h3.const_smul (1 / 2 : ℝ))

section Vortex

variable (hg : IsProfile κ g) (hκ : 0 < κ) (hρ : 0 < ρ)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
  (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => P p.1 p.2)
  (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
  (hBv : ∀ t y, imQ (v t y) * B t y = -(B t y * imQ (direction he u y)))

include hg hκ hρ hn hn1 hv hv1 hσ hP hσv hBv

/-- The error of the vortex in the curvature equation, off the zeros of the section. -/
theorem norm_pathCurvature_vortex_sub_le (hC : HasRadialBounds g C δ)
    (hK : HasFieldBounds he u v σ P B K) {c : Fin 3 → ℝ} (hc : ‖imQ c‖ ≤ M)
    (h0 : σ t y ≠ 0) (hcσ : pathCurvature he u (vacuumForm he u v σ) t y = imQ c) :
    ‖pathCurvature he u (vortexForm he u v g ρ P σ) t y - vortexSpinor κ g ρ σ B t y *
        imQ (direction he u y) * star (vortexSpinor κ g ρ σ B t y) + (2 * κ * ρ ^ 2) • imQ (v t y) -
          imQ c‖ ≤
      (C * (K + M) + κ * C ^ 4 * K ^ 2 + 8 * κ * K ^ 2) *
        (Real.exp (-(δ * (ρ * ‖σ t y‖))) +
          ρ ^ 2 * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2) *
            (|1 - ‖normalVector e σ t y (‖σ t y‖⁻¹ • σ t y)‖ ^ 2| +
              ‖diracDefect he u σ P B t y‖)) := by
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have hs : 0 < ‖σ t y‖ := norm_pos_iff.2 h0
  have hσ1 := hσ.mdifferentiableAt (x := (t, y)) (by simp)
  have hN : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => ‖σ p.1 p.2‖ ^ 2) (t, y) :=
    (isSmoothFunctionFamily_norm_sq hσ).mdifferentiableAt (by simp)
  have h1 : pathGradient e (fun s z => ‖σ s z‖) t y =
      normalVector e σ t y (‖σ t y‖⁻¹ • σ t y) := by
    rw [pathGradient_norm hN h0, pathGradient_norm_sq hσ1, normalVector_smul, smul_smul]
    congr 1
    field_simp
  have h2 := hK.norm_normalVector_le t y (‖σ t y‖⁻¹ • σ t y)
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs.ne', mul_one] at h2
  rw [pathCurvature_vortex hg hκ hρ hn hn1 hv hv1 hσ hP hσv hBv t y h0, h1, hcσ, ← diracDefect]
  generalize normalVector e σ t y (‖σ t y‖⁻¹ • σ t y) = N at h2 ⊢
  generalize diracDefect he u σ P B t y = D
  have hC0 := hC.nonneg
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have hM := (norm_nonneg _).trans hc
  have hx := Real.exp_pos (-(δ * (ρ * ‖σ t y‖)))
  have h3 := hC.abs_one_add_le hr
  have h4 := hC.one_sub_mul_exp_neg_nonneg hr
  have h5 := hC.one_sub_mul_exp_neg_le hr
  have h5' := hC.one_sub_mul_exp_neg_le_const hr
  have h6 := hC.one_sub_nonneg _ hr
  set a := 1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖) with ha
  set E := Real.exp (-(δ * (ρ * ‖σ t y‖)))
  set R := 1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2
  set E' := Real.exp (-g (ρ * ‖σ t y‖ : ℝ))
  have h7 : (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖) = a - 1 := by rw [ha]; ring
  have h8 : ‖a • (pathCurvature he u P t y - imQ c)‖ ≤ C * (K + M) * E := by
    rw [norm_smul]
    refine (mul_le_mul h3 (norm_sub_le_of_le (hK.norm_pathCurvature_le t y) hc) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have h9 : ‖(κ / 2 * R ^ 2 * E' ^ 2 * ‖B t y‖ ^ 2) • imQ (v t y)‖ ≤ κ * C ^ 4 * K ^ 2 * E := by
    rw [norm_smul, norm_imQ (hv1 t y), mul_one, Real.norm_of_nonneg (by positivity)]
    calc κ / 2 * R ^ 2 * E' ^ 2 * ‖B t y‖ ^ 2
      _ = κ / 2 * ((R * E') * (R * E')) * ‖B t y‖ ^ 2 := by ring
      _ ≤ κ / 2 * ((C ^ 2 * E) * C ^ 2) * K ^ 2 := by
        have := hK.norm_spinor_le t y
        gcongr
      _ ≤ _ := by linarith [show 0 ≤ κ * C ^ 4 * K ^ 2 * E by positivity]
  have h10 : ‖(1 - ‖N‖ ^ 2) • (imQ (v t y) - B t y * imQ (direction he u y) * star (σ t y)) +
      ‖σ t y‖⁻¹ • (N * D * imQ (direction he u y) * star (σ t y)).im‖ ≤
        4 * K ^ 2 * (|1 - ‖N‖ ^ 2| + ‖D‖) := by
    have h11 : ‖imQ (v t y) - B t y * imQ (direction he u y) * star (σ t y)‖ ≤ 1 + K * K := by
      refine norm_sub_le_of_le (norm_imQ (hv1 t y)).le ?_
      rw [norm_mul, norm_mul, norm_star, norm_imQ (hn1 y), mul_one]
      exact mul_le_mul (hK.norm_spinor_le t y) (hK.norm_le t y) (norm_nonneg _) hK0
    have h12 : ‖‖σ t y‖⁻¹ • (N * D * imQ (direction he u y) * star (σ t y)).im‖ ≤ 4 * K * ‖D‖ := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hs]
      refine (norm_im_le _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_star, norm_imQ (hn1 y), mul_one, mul_comm]
      gcongr
    refine (norm_add_le_of_le ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left h11
      (norm_nonneg _))) h12).trans ?_
    rw [Real.norm_eq_abs]
    have h13 : 1 ≤ K ^ 2 := one_le_pow₀ hK.one_le
    have h14 : K ≤ K ^ 2 := le_self_pow₀ hK.one_le two_ne_zero
    nlinarith [mul_le_mul_of_nonneg_left h13 (abs_nonneg (1 - ‖N‖ ^ 2)),
      mul_le_mul_of_nonneg_left h14 (norm_nonneg D), abs_nonneg (1 - ‖N‖ ^ 2)]
  have h11 : a • pathCurvature he u P t y - ((ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)) • imQ c =
      a • (pathCurvature he u P t y - imQ c) + imQ c := by
    rw [h7]
    module
  have h12 : ‖(2 * κ * ρ ^ 2 * R) • ((1 - ‖N‖ ^ 2) • (imQ (v t y) -
      B t y * imQ (direction he u y) * star (σ t y)) +
        ‖σ t y‖⁻¹ • (N * D * imQ (direction he u y) * star (σ t y)).im)‖ ≤
      8 * κ * K ^ 2 * (ρ ^ 2 * R * (|1 - ‖N‖ ^ 2| + ‖D‖)) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left h10 (by positivity)).trans_eq (by ring)
  rw [h11, add_assoc, add_sub_right_comm, add_sub_cancel_right, ← add_assoc]
  refine (norm_add_le_of_le (norm_add_le_of_le h8 h9) h12).trans ?_
  have h13 : 0 ≤ ρ ^ 2 * R * (|1 - ‖N‖ ^ 2| + ‖D‖) := by positivity
  have h14 : 0 ≤ C * (K + M) + κ * C ^ 4 * K ^ 2 := by positivity
  nlinarith [mul_nonneg h14 h13, show 0 ≤ 8 * κ * K ^ 2 * E by positivity]

end Vortex

section Curvature

variable {Ω : Set (ℝ × Y)}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)

include hn1 hv1 hσ

/-- The zeros of a normal section are not isolated in the set of all points: there are nearby
points at which the section is not zero, and its direction has a limit. -/
theorem IsNormalSection.exists_ultrafilter {p : ℝ × Y} (hp : p ∈ Ω) (h0 : σ p.1 p.2 = 0) :
    ∃ U : Ultrafilter (ℝ × Y), U ≤ 𝓝 p ∧ (∀ᶠ q : ℝ × Y in U, σ q.1 q.2 ≠ 0) ∧
      ∃ w : ℍ[ℝ], ‖w‖ = 1 ∧
        Filter.Tendsto (fun q : ℝ × Y => ‖σ q.1 q.2‖⁻¹ • σ q.1 q.2) U (𝓝 w) := by
  have h1 : ∃ᶠ q : ℝ × Y in 𝓝 p, σ q.1 q.2 ≠ 0 := by
    intro h
    simp only [not_not] at h
    obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero (v p.1 p.2) (direction he u p.2)
    obtain ⟨C, hC⟩ := hσ.exists_normalVector_le
    have h2 (k : Fin 4) : pathDeriv e σ p.1 p.2 (unit k) = 0 := by
      rw [pathDeriv_congr (g := fun _ _ => 0) h, pathDeriv_const]
    have h3 := hC p.1 p.2 hp _ (imQ_mul_alphaPart (φ := q) (hv1 _ _) (hn1 _))
    simp [normalVector, h2, h0] at h3
    exact hq h3
  have h2 : (𝓝 p ⊓ 𝓟 {q : ℝ × Y | σ q.1 q.2 ≠ 0}).NeBot := Filter.frequently_mem_iff_neBot.1 h1
  have h3 := Ultrafilter.of_le (𝓝 p ⊓ 𝓟 {q : ℝ × Y | σ q.1 q.2 ≠ 0})
  have h4 : ∀ᶠ q : ℝ × Y in Ultrafilter.of (𝓝 p ⊓ 𝓟 {q : ℝ × Y | σ q.1 q.2 ≠ 0}),
    σ q.1 q.2 ≠ 0 := h3 (Filter.mem_inf_of_right (Filter.mem_principal_self _))
  refine ⟨_, h3.trans inf_le_left, h4, ?_⟩
  obtain ⟨w, hw, h5⟩ := (isCompact_sphere (0 : ℍ[ℝ]) 1).ultrafilter_le_nhds
    ((Ultrafilter.of (𝓝 p ⊓ 𝓟 {q : ℝ × Y | σ q.1 q.2 ≠ 0})).map
      fun q : ℝ × Y => ‖σ q.1 q.2‖⁻¹ • σ q.1 q.2) (by
        rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
        filter_upwards [h4] with q hq
        rw [Set.mem_preimage, mem_sphere_zero_iff_norm]
        exact norm_smul_inv_norm (𝕜 := ℝ) hq)
  exact ⟨w, mem_sphere_zero_iff_norm.1 hw, h5⟩

include hn hv

/-- The error of the vortex in the curvature equation, at the zeros of the section. -/
theorem IsNormalSection.norm_pathCurvature_vortex_le_of_eq_zero (hg : IsProfile κ g) (hκ : 0 < κ)
    (hρ : 0 < ρ) (hC : HasRadialBounds g C δ) (hK : HasFieldBounds he u v σ P B K)
    {c : ℝ → Y → Fin 3 → ℝ} (hc : Continuous fun p : ℝ × Y => c p.1 p.2)
    (hcM : ∀ t y, ‖imQ (c t y)‖ ≤ M)
    (hcσ : ∀ t y, σ t y ≠ 0 → pathCurvature he u (vacuumForm he u v σ) t y = imQ (c t y))
    (hp : (t, y) ∈ Ω) (h0 : σ t y = 0) :
    ‖pathCurvature he u (vortexForm he u v g ρ P σ) t y - vortexSpinor κ g ρ σ B t y *
        imQ (direction he u y) * star (vortexSpinor κ g ρ σ B t y) + (2 * κ * ρ ^ 2) • imQ (v t y) -
          imQ (c t y)‖ ≤ C * (K + M) + κ * C ^ 4 * K ^ 2 + 8 * κ * K ^ 2 := by
  obtain ⟨C₁, h1⟩ := hσ.exists_pathDirac_le
  obtain ⟨C₂, h2⟩ := hσ.exists_normalVector_le
  obtain ⟨U, hU, hU0, w, hw, hUw⟩ := hσ.exists_ultrafilter hn1 hv1 hp h0
  have hs : Continuous fun p : ℝ × Y => ‖σ p.1 p.2‖ := hσ.contMDiff.continuous.norm
  have hn' : Continuous fun p : ℝ × Y => imQ (direction he u p.2) :=
    imQCLM.continuous.comp (hn.continuous.comp continuous_snd)
  have hv' : Continuous fun p : ℝ × Y => imQ (v p.1 p.2) := imQCLM.continuous.comp hv.continuous
  have hgs : Continuous fun p : ℝ × Y => g (ρ * ‖σ p.1 p.2‖ : ℝ) :=
    hg.contDiff.continuous.comp (Complex.continuous_ofReal.comp (continuous_const.mul hs))
  have hF : Continuous fun p : ℝ × Y =>
      ‖pathCurvature he u (vortexForm he u v g ρ P σ) p.1 p.2 - vortexSpinor κ g ρ σ B p.1 p.2 *
        imQ (direction he u p.2) * star (vortexSpinor κ g ρ σ B p.1 p.2) +
          (2 * κ * ρ ^ 2) • imQ (v p.1 p.2) - imQ (c p.1 p.2)‖ := by
    obtain ⟨hA, hφ⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ hn hn1 hv hv1 hσ.contMDiff
      hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
    have hF := (contMDiff_pathCurvature hn hA).continuous
    have hφ := hφ.continuous
    have hc' : Continuous fun p : ℝ × Y => imQ (c p.1 p.2) := imQCLM.continuous.comp hc
    fun_prop
  have hR : Continuous fun p : ℝ × Y =>
      ρ ^ 2 * (1 - (ρ * ‖σ p.1 p.2‖ * Real.exp (g (ρ * ‖σ p.1 p.2‖ : ℝ))) ^ 2) :=
    continuous_const.mul (continuous_const.sub (((continuous_const.mul hs).mul hgs.rexp).pow 2))
  have hE : Continuous fun p : ℝ × Y => Real.exp (-(δ * (ρ * ‖σ p.1 p.2‖))) :=
    (continuous_const.mul (continuous_const.mul hs)).neg.rexp
  have hd : Continuous fun p : ℝ × Y => ‖diracDefect he u σ P B p.1 p.2‖ :=
    (continuous_diracDefect hn hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor.continuous).norm
  have hN : Filter.Tendsto (fun p : ℝ × Y =>
      |1 - ‖normalVector e σ p.1 p.2 (‖σ p.1 p.2‖⁻¹ • σ p.1 p.2)‖ ^ 2|) U
        (𝓝 |1 - ‖normalVector e σ t y w‖ ^ 2|) := by
    refine (((tendsto_finsetSum _ fun k _ => ?_).norm.pow 2).const_sub 1).abs
    exact ((((contMDiff_pathDeriv he hσ.contMDiff (unit k)).continuous.tendsto
      (t, y)).mono_left hU).inner hUw).smul_const _
  have hwv : imQ (v t y) * w = w * imQ (direction he u y) := by
    refine tendsto_nhds_unique (((hv'.tendsto (t, y)).mono_left hU).mul hUw)
      ((hUw.mul ((hn'.tendsto (t, y)).mono_left hU)).congr fun q => ?_)
    rw [mul_smul_comm, smul_mul_assoc, hσ.imQ_mul]
  have h5 : |1 - ‖normalVector e σ t y w‖ ^ 2| = 0 := by
    have h3 := h2 t y hp w hwv
    rw [hw, one_pow, mul_one, abs_sub_comm, h0, norm_zero, zero_pow two_ne_zero, mul_zero] at h3
    exact h3.antisymm (abs_nonneg _)
  have h6 : ‖diracDefect he u σ P B t y‖ = 0 := by
    have h3 := h1 t y hp
    rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero] at h3
    exact h3.antisymm (norm_nonneg _)
  have h4 := le_of_tendsto_of_tendsto ((hF.tendsto (t, y)).mono_left hU)
    ((((hE.tendsto (t, y)).mono_left hU).add (((hR.tendsto (t, y)).mono_left hU).mul
      (hN.add ((hd.tendsto (t, y)).mono_left hU)))).const_mul
        (C * (K + M) + κ * C ^ 4 * K ^ 2 + 8 * κ * K ^ 2)) (hU0.mono fun q hq =>
          norm_pathCurvature_vortex_sub_le hg hκ hρ hn hn1 hv hv1 hσ.contMDiff hσ.contMDiff_form
            hσ.imQ_mul hσ.imQ_mul_spinor hC hK (hcM _ _) hq (hcσ _ _ hq))
  refine h4.trans_eq ?_
  rw [h5, h6, h0]
  simp

/-- **The error of the vortex in the curvature equation.** -/
theorem IsNormalSection.exists_norm_pathCurvature_vortex_le (hg : IsProfile κ g) (hκ : 0 < κ)
    (hC : HasRadialBounds g C δ) (hK : HasFieldBounds he u v σ P B K) {c : ℝ → Y → Fin 3 → ℝ}
    (hc : Continuous fun p : ℝ × Y => c p.1 p.2) (hcM : ∀ t y, ‖imQ (c t y)‖ ≤ M)
    (hcσ : ∀ t y, σ t y ≠ 0 → pathCurvature he u (vacuumForm he u v σ) t y = imQ (c t y)) :
    ∃ D : ℝ, ∀ ρ, 0 < ρ → ∀ t y, (t, y) ∈ Ω →
      ‖pathCurvature he u (vortexForm he u v g ρ P σ) t y - vortexSpinor κ g ρ σ B t y *
        imQ (direction he u y) * star (vortexSpinor κ g ρ σ B t y) + (2 * κ * ρ ^ 2) • imQ (v t y) -
          imQ (c t y)‖ ≤ D * Real.exp (-(δ * (ρ * ‖σ t y‖))) := by
  obtain ⟨C₁, h1⟩ := hσ.exists_pathDirac_le
  obtain ⟨C₂, h2⟩ := hσ.exists_normalVector_le
  have hC0 := hC.nonneg
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  refine ⟨(C * (K + |M|) + κ * C ^ 4 * K ^ 2 + 8 * κ * K ^ 2) * (1 + C * (|C₂| + |C₁|)),
    fun ρ hρ t y hp => ?_⟩
  have hcM' (t : ℝ) (y : Y) := (hcM t y).trans (le_abs_self M)
  have hD : 0 ≤ C * (K + |M|) + κ * C ^ 4 * K ^ 2 + 8 * κ * K ^ 2 := by positivity
  rcases eq_or_ne (σ t y) 0 with h0 | h0
  · refine (hσ.norm_pathCurvature_vortex_le_of_eq_zero hn hn1 hv hv1 hg hκ hρ hC hK hc hcM' hcσ hp
      h0).trans ?_
    rw [h0, norm_zero, mul_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    exact le_mul_of_one_le_right hD (le_add_of_nonneg_right (by positivity))
  · refine (norm_pathCurvature_vortex_sub_le hg hκ hρ hn hn1 hv hv1 hσ.contMDiff hσ.contMDiff_form
      hσ.imQ_mul hσ.imQ_mul_spinor hC hK (hcM' t y) h0 (hcσ t y h0)).trans ?_
    rw [mul_assoc _ (1 + _)]
    refine mul_le_mul_of_nonneg_left ?_ hD
    have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
    have h3 := h2 t y hp (‖σ t y‖⁻¹ • σ t y) (by
      rw [mul_smul_comm, smul_mul_assoc, hσ.imQ_mul])
    have hw : ‖‖σ t y‖⁻¹ • σ t y‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) h0
    rw [hw, one_pow, mul_one, abs_sub_comm] at h3
    have h4 := add_le_add
      (h3.trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (sq_nonneg _)))
      ((h1 t y hp).trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (sq_nonneg _)))
    have h5 : (ρ * ‖σ t y‖) ^ 2 * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2) ≤
        C * Real.exp (-(δ * (ρ * ‖σ t y‖))) :=
      (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (ρ * ‖σ t y‖)])
        (hC.one_sub_nonneg _ hr)).trans (hC.mul_one_sub_le _ hr)
    have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (sq_nonneg ρ) (hC.one_sub_nonneg _ hr))
    have h7 := mul_le_mul_of_nonneg_left h5 (add_nonneg (abs_nonneg C₂) (abs_nonneg C₁))
    rw [← diracDefect] at h6
    linarith

end Curvature

/-- The spinor of the vortex is not larger than `ρ`. -/
theorem norm_vortexSpinor_le (hC : HasRadialBounds g C δ)
    (hK : HasFieldBounds he u v σ P B K) (h1 : 1 ≤ ρ) (t : ℝ) (y : Y) :
    ‖vortexSpinor κ g ρ σ B t y‖ ≤ (√(2 * κ) + √(κ / 2)) * (C ^ 2 * K) * ρ := by
  have hρ : 0 < ρ := zero_lt_one.trans_le h1
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have hC0 := hC.nonneg
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  have h2 : ‖(ρ ^ 2 * √(2 * κ) * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) • σ t y‖ ≤
      √(2 * κ) * (C ^ 2 * K) * ρ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left (hC.radius_mul_exp_le hr) (a := √(2 * κ) * ρ)
      (by positivity)
    have h4 : C ≤ C ^ 2 * K :=
      (le_self_pow₀ hC.one_le two_ne_zero).trans (le_mul_of_one_le_right (sq_nonneg C) hK.one_le)
    have h5 := mul_le_mul_of_nonneg_left h4 (a := √(2 * κ) * ρ) (by positivity)
    linarith
  have h3 : ‖(√(κ / 2) * (1 - (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2) *
      Real.exp (-g (ρ * ‖σ t y‖ : ℝ))) • B t y‖ ≤ √(κ / 2) * (C ^ 2 * K) * ρ := by
    rw [norm_smul, mul_assoc √(κ / 2), norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (hC.one_sub_mul_exp_neg_nonneg hr)]
    have h4 := mul_le_mul (hC.one_sub_mul_exp_neg_le_const hr) (hK.norm_spinor_le t y)
      (norm_nonneg _) (sq_nonneg C)
    have h5 := mul_le_mul_of_nonneg_left (h4.trans (le_mul_of_one_le_right (by positivity) h1))
      (Real.sqrt_nonneg (κ / 2))
    linarith
  refine (norm_add_le_of_le h2 h3).trans_eq (by ring)

/-- The vector of the spinor of the vortex is that of the vacuum, far from the zeros. -/
theorem norm_vortexSpinor_mul_sub_le (hκ : 0 < κ) (hC : HasRadialBounds g C δ)
    (hK : HasFieldBounds he u v σ P B K) (h1 : 1 ≤ ρ)
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hσv : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
    (hBv : ∀ t y, imQ (v t y) * B t y = -(B t y * imQ (direction he u y))) (t : ℝ) (y : Y) :
    ‖vortexSpinor κ g ρ σ B t y * imQ (direction he u y) * star (vortexSpinor κ g ρ σ B t y) -
        (2 * κ * ρ ^ 2) • imQ (v t y)‖ ≤
      5 * κ * C ^ 4 * K ^ 2 * ρ ^ 2 * Real.exp (-(δ * (ρ * ‖σ t y‖))) := by
  have hρ : 0 < ρ := zero_lt_one.trans_le h1
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have hC0 := hC.nonneg
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  rw [vortexSpinor_mul_imQ_mul_star hκ (hv1 t y) (hσv t y) (hBv t y)]
  have h3 := hC.one_sub_mul_exp_neg_nonneg hr
  have h4 := hC.one_sub_mul_exp_neg_le hr
  have h4' := hC.one_sub_mul_exp_neg_le_const hr
  have h5 := hC.one_sub_nonneg _ hr
  have h6 := (le_mul_of_one_le_left h5 (one_le_pow₀ (by linarith))).trans (hC.mul_one_sub_le _ hr)
  set E := Real.exp (-(δ * (ρ * ‖σ t y‖)))
  set x := (ρ * ‖σ t y‖ * Real.exp (g (ρ * ‖σ t y‖ : ℝ))) ^ 2
  set E' := Real.exp (-g (ρ * ‖σ t y‖ : ℝ))
  have h7 : (2 * κ * ρ ^ 2 * x - κ / 2 * (1 - x) ^ 2 * E' ^ 2 * ‖B t y‖ ^ 2) • imQ (v t y) +
      (2 * κ * ρ ^ 2 * (1 - x)) • (B t y * imQ (direction he u y) * star (σ t y)) -
        (2 * κ * ρ ^ 2) • imQ (v t y) =
      (2 * κ * ρ ^ 2 * (1 - x)) • (B t y * imQ (direction he u y) * star (σ t y) - imQ (v t y)) -
        (κ / 2 * ((1 - x) * E') ^ 2 * ‖B t y‖ ^ 2) • imQ (v t y) := by
    module
  have h8 : ‖B t y * imQ (direction he u y) * star (σ t y) - imQ (v t y)‖ ≤ 2 * K ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_star, norm_imQ (hn1 y), norm_imQ (hv1 t y), mul_one]
    have h9 := mul_le_mul (hK.norm_spinor_le t y) (hK.norm_le t y) (norm_nonneg _) hK0
    linarith [one_le_pow₀ hK.one_le (n := 2)]
  rw [h7]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_imQ (hv1 t y), mul_one, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  have h9 : 2 * κ * ρ ^ 2 * (1 - x) * ‖B t y * imQ (direction he u y) * star (σ t y) -
      imQ (v t y)‖ ≤ 2 * κ * ρ ^ 2 * (C ^ 4 * E) * (2 * K ^ 2) := by
    have h10 : 1 - x ≤ C ^ 4 * E :=
      h6.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hC.one_le four_ne_zero)
        (Real.exp_pos _).le)
    gcongr
  have h10 : κ / 2 * ((1 - x) * E') ^ 2 * ‖B t y‖ ^ 2 ≤ κ / 2 * (C ^ 2 * E * C ^ 2) * K ^ 2 := by
    have := hK.norm_spinor_le t y
    have h11 := mul_le_mul h4 h4' h3 (mul_nonneg (sq_nonneg C) (Real.exp_pos _).le)
    rw [sq ((1 - x) * E')]
    gcongr
  have h11 : κ / 2 * (C ^ 2 * E * C ^ 2) * K ^ 2 ≤ κ * C ^ 4 * K ^ 2 * E * ρ ^ 2 := by
    have h12 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1 (n := 2))
      (show 0 ≤ κ * C ^ 4 * K ^ 2 * E by positivity)
    linarith [show 0 ≤ κ * C ^ 4 * K ^ 2 * E by positivity]
  linarith

/-- The Dirac operator is bounded by the covariant derivatives. -/
theorem HasFieldBounds.norm_pathDirac_le (hK : HasFieldBounds he u v σ P B K) {A φ : ℝ → Y → ℍ[ℝ]}
    (h : ∀ k, ‖spinorDeriv he u A φ t y (unit k)‖ ≤ M) :
    ‖pathDirac he u A φ t y‖ ≤ 4 * M + K * ‖φ t y‖ := by
  rw [pathDirac_eq_sum]
  refine norm_sub_le_of_le ((norm_sum_le_of_le _ (n := fun _ => M) fun k _ => ?_).trans_eq
    (by simp)) (hK.norm_dirac_le y _)
  rw [norm_mul, norm_star, norm_unit, one_mul]
  exact h k

/-- The covariant derivatives of a product of a function with values in the quaternions and a
spinor. -/
theorem spinorDeriv_mul {A φ q : ℝ → Y → ℍ[ℝ]}
    (hq : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => q p.1 p.2) (t, y))
    (hφ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => φ p.1 p.2) (t, y))
    (h : ℍ[ℝ]) : spinorDeriv he u A (fun s z => q s z * φ s z) t y h =
      pathDeriv e q t y h * φ t y + q t y * spinorDeriv he u A φ t y h := by
  have h1 : pathDeriv e (fun s z => q s z * φ s z) t y h =
      pathDeriv e q t y h * φ t y + q t y * pathDeriv e φ t y h :=
    pathDeriv_bilin (.mul ℝ ℍ[ℝ]) hq hφ h
  rw [spinorDeriv, h1, spinorDeriv, mul_sub, mul_smul_comm, mul_assoc, add_sub_assoc]

/-- **The error of the vortex in the Dirac equation.** -/
theorem IsNormalSection.exists_norm_pathDirac_vortex_le {Ω : Set (ℝ × Y)}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
    (hg : IsProfile κ g) (hκ : 0 < κ) (hC : HasRadialBounds g C δ)
    (hK : HasFieldBounds he u v σ P B K) : ∃ D : ℝ, ∀ ρ, 0 < ρ → ∀ t y, (t, y) ∈ Ω →
      ‖pathDirac he u (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) t y‖ ≤
        D * Real.exp (-(δ * (ρ * ‖σ t y‖))) := by
  obtain ⟨C₁, h1⟩ := hσ.exists_pathDirac_le
  have hC0 := hC.nonneg
  have hK0 : 0 ≤ K := zero_le_one.trans hK.one_le
  refine ⟨√(2 * κ) * |C₁| * C ^ 2 + √(κ / 2) * C ^ 2 * (7 * K ^ 2 + C * K * (|C₁| * K + 4 * K ^ 2)),
    fun ρ hρ t y hp => ?_⟩
  have hr : 0 ≤ ρ * ‖σ t y‖ := by positivity
  have h2 : ‖diracDefect he u σ P B t y‖ ≤ |C₁| * ‖σ t y‖ ^ 2 :=
    (h1 t y hp).trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (sq_nonneg _))
  have h3 : ‖pathDirac he u P B t y‖ ≤ 7 * K ^ 2 := by
    refine (hK.norm_pathDirac_le (M := K + 1 / 2 * K * K) fun k => ?_).trans ?_
    · refine norm_sub_le_of_le ((hK.norm_deriv_spinor_le t y _).trans_eq ?_) ?_
      · rw [norm_unit, mul_one]
      · rw [norm_smul, norm_mul, norm_mul, norm_imQ (hn1 y), mul_one,
          Real.norm_of_nonneg (by norm_num)]
        refine mul_le_mul (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_)
          (by norm_num)) (hK.norm_spinor_le t y) (norm_nonneg _) (by positivity)
        rw [norm_unit, mul_one]
        exact hK.norm_form_le t y
    · have h4 := mul_le_mul_of_nonneg_left (hK.norm_spinor_le t y) hK0
      nlinarith [hK.one_le]
  have h4 : ‖pathDirac he u P σ t y‖ ≤ (|C₁| * K + 4 * K ^ 2) * ‖σ t y‖ := by
    have h5 : ‖star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y) * B t y‖ ≤
        8 * K * ‖σ t y‖ * K := by
      rw [norm_mul, norm_star, pathGradient_norm_sq (hσ.contMDiff.mdifferentiableAt (by simp)),
        norm_smul, Real.norm_two]
      refine mul_le_mul ?_ (hK.norm_spinor_le t y) (norm_nonneg _) (by positivity)
      linarith [hK.norm_normalVector_le t y (σ t y)]
    have h6 := norm_add_le_of_le h2 ((norm_smul_le (1 / 2 : ℝ) _).trans
      (mul_le_mul_of_nonneg_left h5 (norm_nonneg _)))
    rw [diracDefect, sub_add_cancel, Real.norm_of_nonneg (by norm_num)] at h6
    have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hK.norm_le t y)
      (norm_nonneg (σ t y))) (abs_nonneg C₁)
    linarith
  rw [pathDirac_vortex hg hκ hρ hn hn1 hv hv1 hσ.contMDiff hσ.contMDiff_spinor hσ.imQ_mul
    hσ.imQ_mul_spinor, ← diracDefect, add_mul]
  have hE := Real.exp_pos (-(δ * (ρ * ‖σ t y‖)))
  refine norm_add_le_of_le ?_ ?_
  · rw [norm_smul, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    have h5 : (ρ * ‖σ t y‖) ^ 2 * |1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)| ≤
        C * Real.exp (-(δ * (ρ * ‖σ t y‖))) :=
      (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (ρ * ‖σ t y‖)]) (abs_nonneg _)).trans
        (hC.mul_one_add_le _ hr)
    have h6 := hC.exp_le hr
    calc _ ≤ ρ ^ 2 * √(2 * κ) * Real.exp (g (ρ * ‖σ t y‖ : ℝ)) *
          |1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)| * (|C₁| * ‖σ t y‖ ^ 2) := by gcongr
      _ = √(2 * κ) * |C₁| * Real.exp (g (ρ * ‖σ t y‖ : ℝ)) *
          ((ρ * ‖σ t y‖) ^ 2 * |1 + (ρ * ‖σ t y‖) ^ 2 * slope g (ρ * ‖σ t y‖)|) := by ring
      _ ≤ √(2 * κ) * |C₁| * C * (C * Real.exp (-(δ * (ρ * ‖σ t y‖)))) := by gcongr
      _ = _ := by ring
  · rw [norm_smul, mul_assoc √(κ / 2), norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (hC.one_sub_mul_exp_neg_nonneg hr)]
    have h5 : ‖(ρ ^ 2 * slope g (ρ * ‖σ t y‖)) • (pathDirac he u P σ t y *
        imQ (direction he u y) * star (σ t y) * B t y * imQ (direction he u y))‖ ≤
          C * K * (|C₁| * K + 4 * K ^ 2) := by
      have hn2 (q : ℍ[ℝ]) : ‖q * imQ (direction he u y)‖ = ‖q‖ := by
        rw [norm_mul, norm_imQ (hn1 y), mul_one]
      rw [norm_smul, hn2, norm_mul _ (B t y), norm_mul _ (star _), hn2, norm_star,
        norm_mul (ρ ^ 2), Real.norm_of_nonneg (sq_nonneg ρ), Real.norm_eq_abs]
      have h6 := hC.sq_mul_slope_le hr
      have h7 := hK.norm_spinor_le t y
      calc _ ≤ ρ ^ 2 * |slope g (ρ * ‖σ t y‖)| *
            ((|C₁| * K + 4 * K ^ 2) * ‖σ t y‖ * ‖σ t y‖ * K) := by gcongr
        _ = (ρ * ‖σ t y‖) ^ 2 * |slope g (ρ * ‖σ t y‖)| * (K * (|C₁| * K + 4 * K ^ 2)) := by ring
        _ ≤ C * (K * (|C₁| * K + 4 * K ^ 2)) := by gcongr
        _ = _ := by ring
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (hC.one_sub_mul_exp_neg_le hr)
      (norm_sub_le_of_le h3 h5) (norm_nonneg _) (by positivity)) (Real.sqrt_nonneg _) |>.trans_eq'
        (by ring)).trans_eq (by ring)

end SeibergWitten.VortexSurface
