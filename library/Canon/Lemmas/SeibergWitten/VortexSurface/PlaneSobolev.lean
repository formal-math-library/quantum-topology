/-
The inequality of Sobolev along the planes of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartSobolev
import Canon.Lemmas.SeibergWitten.VortexSurface.LocalSobolev
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionCoordinates
import Canon.Lemmas.SeibergWitten.VortexSurface.Sobolev

/-!
# The inequality of Sobolev along planes

Let `σ` be a section that is zero on a holomorphic curve, with planes that are nearly orthogonal to
the normal vectors of the curve. The norm with exponent four of a function is bounded by its
derivatives along the planes and `σ` times all its derivatives, times all its derivatives: half of
the derivatives is enough in one of the two factors.

## Main definition

* `SeibergWitten.VortexSurface.slowVectors`: the planes, and multiples of `σ`.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.exists_lintegral_pow_four_le`: near a point.
* `SeibergWitten.VortexSurface.exists_pathFour_sq_le_of_planes`: on the product.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine Set
open scoped ContDiff ENNReal Manifold Matrix NNReal Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The component of a quaternion depends on the units in a Lipschitz way. -/
theorem norm_alphaPart_sub_alphaPart_le {v n v' n' : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1)
    (hn' : n' ⬝ᵥ n' = 1) (q : ℍ[ℝ]) :
    ‖alphaPart v n q - alphaPart v' n' q‖ ≤ (‖v - v'‖ + ‖n - n'‖) * ‖q‖ := by
  have h1 (w : Fin 3 → ℝ) : ‖imQ w‖ ≤ 2 * ‖w‖ := norm_imQ_le_of_abs_le fun k => norm_le_pi_norm w k
  have h2 : alphaPart v n q - alphaPart v' n' q =
      -((1 / 2 : ℝ) • (imQ v * q * imQ (n - n') + imQ (v - v') * q * imQ n')) := by
    have h3 (a b : Fin 3 → ℝ) : imQ (a - b) = imQ a - imQ b := map_sub imQCLM a b
    rw [alphaPart, alphaPart, h3, h3, mul_sub, sub_mul, sub_mul]
    module
  rw [h2, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h3 := norm_add_le (imQ v * q * imQ (n - n')) (imQ (v - v') * q * imQ n')
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_imQ hv, norm_imQ hn', one_mul, mul_one] at h3
  nlinarith [mul_le_mul_of_nonneg_left (h1 (n - n')) (norm_nonneg q),
    mul_le_mul_of_nonneg_right (h1 (v - v')) (norm_nonneg q)]

section Vectors

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W] {w : ℝ → Y → W}

/-- The vectors that span the planes, and the units times the length of `σ`. -/
def slowVectors (v m : ℝ → Y → Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ]) : Fin 4 ⊕ Fin 4 → ℝ → Y → ℍ[ℝ] :=
  Sum.elim (planeField v m) fun k t y => ‖σ t y‖ • unit k

/-- Derivatives along a multiple of a vector. -/
private theorem pathDeriv_smul_vector (w : ℝ → Y → W) (t : ℝ) (y : Y) (c : ℝ) (h : ℍ[ℝ]) :
    pathDeriv e w t y (c • h) = c • pathDeriv e w t y h := by
  rw [← pathDerivHom_apply, map_smul, pathDerivHom_apply]

/-- Derivatives along vectors that are nearly in the planes. -/
theorem norm_pathDeriv_le_sqrt_energyAlong {v m : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}
    {M : ℝ} {h : ℍ[ℝ]} (hM : ‖alphaPart (v p.1 p.2) (m p.1 p.2) h‖ ≤ M * ‖σ p.1 p.2‖ * ‖h‖) :
    ‖pathDeriv e w p.1 p.2 h‖ ≤
      √((1 + M ^ 2) * energyAlong e (slowVectors v m σ) w p) * ‖h‖ := by
  obtain ⟨t, y⟩ := p
  set x := ∑ k, ‖planeDeriv e v m w k t y‖ ^ 2
  set z := ∑ k, ‖pathDeriv e w t y (unit k)‖ ^ 2
  have hx : 0 ≤ x := by positivity
  have hz : 0 ≤ z := by positivity
  have h2 : ‖pathDeriv e w t y (betaPart (v t y) (m t y) h)‖ ≤ √x * ‖h‖ :=
    (congrArg norm (pathDeriv_betaPart_eq_sum w v m t y h)).trans_le (norm_sum_inner_smul_le _ _)
  have h3 : ‖pathDeriv e w t y (alphaPart (v t y) (m t y) h)‖ ≤ √z * (M * ‖σ t y‖ * ‖h‖) := by
    rw [pathDeriv_eq_sum]
    exact (norm_sum_inner_smul_le _ _).trans (mul_le_mul_of_nonneg_left hM (Real.sqrt_nonneg _))
  have h4 : x + ‖σ t y‖ ^ 2 * z ≤ energyAlong e (slowVectors v m σ) w (t, y) := by
    simp only [energyAlong, Fintype.sum_sum_type, slowVectors, Sum.elim_inl, Sum.elim_inr,
      pathDeriv_smul_vector, norm_smul, norm_norm, mul_pow, ← Finset.mul_sum]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h5 : √x + M * ‖σ t y‖ * √z ≤
      √((1 + M ^ 2) * energyAlong e (slowVectors v m σ) w (t, y)) := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by positivity)))
    have h6 : x + ‖σ t y‖ ^ 2 * z = √x ^ 2 + ‖σ t y‖ ^ 2 * √z ^ 2 := by
      rw [Real.sq_sqrt hx, Real.sq_sqrt hz]
    rw [h6]
    nlinarith [sq_nonneg (M * √x - ‖σ t y‖ * √z)]
  conv_lhs => rw [← alphaPart_add_betaPart (v t y) (m t y) h, ← pathDerivHom_apply, map_add,
    pathDerivHom_apply, pathDerivHom_apply]
  refine (norm_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h5 (norm_nonneg h)))
  linarith

end Vectors

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- The inequality of Sobolev for functions with compact support. -/
theorem exists_lintegral_pow_four_le_energyAlong
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (W : Type*)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] : ∃ C : ℝ≥0, ∀ w : ℝ → Y → W,
      IsTestField univ w → ∫⁻ p : ℝ × Y, ‖w p.1 p.2‖ₑ ^ 4 ∂(volume.prod (frameVolume e)) ≤
        C * (∫⁻ p, ENNReal.ofReal (energyAlong e (fun k _ _ => unit k) w p)
          ∂(volume.prod (frameVolume e))) ^ 2 := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hμ : frameVolume (InstantonKnot.MetricFrame.ofFrame he).cylinder.frame =
      volume.prod (frameVolume e) := (InstantonKnot.MetricFrame.ofFrame he).volume_cylinder
  obtain ⟨C, hC⟩ := (InstantonKnot.MetricFrame.ofFrame he).exists_isSobolevPiece_cylinder
  refine ⟨C, fun w hw => ?_⟩
  have h1 := hC.lintegral_pow_four_le (g := fun k p => ‖pathDeriv e w p.1 p.2 (unit k)‖) hw.1
    hw.2.1 (subset_univ _) fun k p => by
      rw [abs_norm, pathDeriv_unit (hw.1.mdifferentiableAt (by simp))]
      exact abs_real_inner_le_norm _ _
  have h2 (p : ℝ × Y) : ‖w p.1 p.2‖ₑ ^ 2 + ∑ k, ‖‖pathDeriv e w p.1 p.2 (unit k)‖‖ₑ ^ 2 =
      ENNReal.ofReal (energyAlong e (fun k _ _ => unit k) w p) := by
    simp only [energyAlong, ← ofReal_norm, norm_norm]
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    simp only [ENNReal.ofReal_pow (norm_nonneg _)]
  simp only [h2] at h1
  rwa [hμ] at h1

variable {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {d : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} (hσ : IsNormalSection he u v Ω σ P B)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)

include hσ hv hm

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The vectors are continuous. -/
private theorem continuous_slowVectors (i : Fin 4 ⊕ Fin 4) :
    Continuous fun p : ℝ × Y => slowVectors v m σ i p.1 p.2 := by
  rcases i with k | k
  · exact (contMDiff_betaPart (e := e) hv hm (unit k)).1.continuous
  · exact hσ.contMDiff.continuous.norm.smul continuous_const

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hm1 : ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → m t y ⬝ᵥ m t y = 1)
  (hm2 : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → ∀ w : ℍ[ℝ],
    imQ (v t y) * w = w * imQ (direction he u y) →
      ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
        C * ‖σ t y‖ * ‖w‖)

include hn hn1 hvl hv1 hm1 hm2

/-- **The inequality of Sobolev along planes** near a point. -/
theorem IsNormalSection.exists_lintegral_pow_four_le (x₀ : Y) (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] : ∃ r > 0, ∃ C : ℝ≥0, ∀ (t : ℝ) (w : ℝ → Y → W),
      IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < d} ∩ chartBox x₀ t r) w →
        ∫⁻ p : ℝ × Y, ‖w p.1 p.2‖ₑ ^ 4 ∂(volume.prod (frameVolume e)) ≤
          C * (∫⁻ p, ENNReal.ofReal (energyAlong e (slowVectors v m σ) w p)
            ∂(volume.prod (frameVolume e))) *
              ∫⁻ p, ENNReal.ofReal (energyAlong e (fun k _ _ => unit k) w p)
                ∂(volume.prod (frameVolume e)) := by
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  obtain ⟨s, hs, M, hM, hST⟩ := hσ.exists_slow_coordinates hn1 hv1 hK hm1 hm2
  have hK1 := hK.one_le
  obtain ⟨ε, hε, C₁, hC₁⟩ := exists_lintegral_pow_four_le_inChart he x₀ W
    (K := max K 2) (hK1.trans (le_max_left _ _))
  obtain ⟨C₂, hC₂⟩ := exists_lintegral_pow_four_le_energyAlong he W
  have hσb : HasBoundedDerivs e σ :=
    ⟨hσ.contMDiff, fun l => (hσ.exists_norm_le l).imp fun C h t y => (h t y).1⟩
  have h1 := (eventually_all (ι := Fin 4)).2 fun k =>
    (hσb.pathDeriv he k).eventually_norm_sub_le he x₀ (half_pos hε)
  have h2 := (⟨hv, hvl⟩ : HasBoundedDerivs e v).eventually_norm_sub_le he x₀
    (show (0 : ℝ) < 1 / 4 by norm_num)
  have h3 := (hasBoundedDerivs_const he hn).eventually_norm_sub_le he x₀
    (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨r, hr, h4, h5, h6, h7⟩ :=
    (eventually_mem_nhdsWithin.and (hC₁.and (h1.and (h2.and h3)))).exists
  refine ⟨r, hr, C₁ * (1 + M ^ 2).toNNReal + C₂ * (1 + (s ^ 2)⁻¹).toNNReal, fun t w hw => ?_⟩
  push_cast
  rw [add_mul, add_mul]
  by_cases hA : ∃ p ∈ tsupport (fun p : ℝ × Y => w p.1 p.2), ‖σ p.1 p.2‖ ≤ s
  · refine le_add_of_le_left ?_
    obtain ⟨p₀, hp₀, hps⟩ := hA
    obtain ⟨S, T, hS, hT, hST', hα⟩ := hST p₀.1 p₀.2 (hw.2.2 hp₀).1.1 hps
    have hTσ (p : ℝ × Y) (h : ℍ[ℝ]) : pathDeriv e (fun t y => T (σ t y)) p.1 p.2 h =
        T (pathDeriv e σ p.1 p.2 h) := by
      have h8 := pathDeriv_comp (e := e) (t := p.1) (y := p.2) (g := T)
        (hσ.contMDiff.mdifferentiableAt (by simp)) T.differentiableAt h
      rwa [ContinuousLinearMap.fderiv] at h8
    have h8 := h4 t (fun t y => T (σ t y)) S (T ∘L derivMap e σ p₀) w
      (fun p => (1 + M ^ 2) * energyAlong e (slowVectors v m σ) w p)
      (T.contDiff.comp_contMDiff hσ.contMDiff) hS (fun h => ?_) (fun h => ?_) (fun p hp h => ?_)
      ⟨hw.1, hw.2.1, fun p hp => (hw.2.2 hp).2⟩
      (continuous_const.mul (continuous_energyAlong he (continuous_slowVectors hσ hv hm) hw.1))
      (fun p => mul_nonneg (by positivity) (energyAlong_nonneg p))
      (fun p hp => by rw [energyAlong_eq_zero hp, mul_zero]) fun p hp h hh => ?_
    · refine h8.trans (mul_le_mul' (le_of_eq ?_) (lintegral_mono fun p =>
        ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))))
      simp only [ENNReal.ofReal_mul (show 0 ≤ 1 + M ^ 2 by positivity)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ENNReal.ofReal]
    · rw [ContinuousLinearMap.comp_apply, derivMap_apply]
      exact (hT _).trans ((hK.norm_deriv_le _ _ h).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg h)))
    · rw [ContinuousLinearMap.comp_apply, derivMap_apply]
      have h9 := mul_le_mul_of_nonneg_right (le_max_right K 2)
        (add_nonneg (norm_nonneg (S h)) (norm_nonneg (T (pathDeriv e σ p₀.1 p₀.2 h))))
      linarith [hST' h, norm_nonneg (S h)]
    · rw [hTσ, ContinuousLinearMap.comp_apply, derivMap_apply, ← map_sub]
      refine (hT _).trans ?_
      rw [pathDeriv_eq_sum, pathDeriv_eq_sum σ p₀.1, ← Finset.sum_sub_distrib]
      simp only [← smul_sub]
      refine (norm_sum_inner_smul_le _ h).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
      refine Real.sqrt_le_iff.2 ⟨hε.le, (Finset.sum_le_sum fun k _ => pow_le_pow_left₀
        (norm_nonneg _) (h5 k t p hp p₀ (hw.2.2 hp₀).2) 2).trans_eq ?_⟩
      simp
      ring
    · rw [hTσ] at hh
      refine norm_pathDeriv_le_sqrt_energyAlong (hα p.1 p.2 (hw.2.2 hp).1.1 (hw.2.2 hp).1.2
        (fun q => ?_) h hh)
      refine (norm_alphaPart_sub_alphaPart_le (hv1 _ _) (hn1 _) q).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg q))
      linarith [h6 t p (hw.2.2 hp).2 p₀ (hw.2.2 hp₀).2, h7 t p (hw.2.2 hp).2 p₀ (hw.2.2 hp₀).2]
  · refine le_add_of_le_right ?_
    have h8 := hC₂ w ⟨hw.1, hw.2.1, subset_univ _⟩
    have h9 : ∫⁻ p, ENNReal.ofReal (energyAlong e (fun k _ _ => unit k) w p)
        ∂(volume.prod (frameVolume e)) ≤ (1 + (s ^ 2)⁻¹).toNNReal *
          ∫⁻ p, ENNReal.ofReal (energyAlong e (slowVectors v m σ) w p)
            ∂(volume.prod (frameVolume e)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine lintegral_mono fun p => ?_
      rw [← ENNReal.ofReal, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hp : p ∈ tsupport (fun p : ℝ × Y => w p.1 p.2)
      · have h10 : s < ‖σ p.1 p.2‖ := by
          by_contra h
          exact hA ⟨p, hp, not_lt.1 h⟩
        simp only [energyAlong, Fintype.sum_sum_type, slowVectors, Sum.elim_inl, Sum.elim_inr,
          pathDeriv_smul_vector, norm_smul, norm_norm, mul_pow, ← Finset.mul_sum]
        set z := ∑ k, ‖pathDeriv e w p.1 p.2 (unit k)‖ ^ 2
        have hz : 0 ≤ z := by positivity
        have h11 : z ≤ (s ^ 2)⁻¹ * (‖σ p.1 p.2‖ ^ 2 * z) := by
          rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le h10.le 2) hz
        have h12 : 0 ≤ ∑ k, ‖pathDeriv e w p.1 p.2 (planeField v m k p.1 p.2)‖ ^ 2 := by
          positivity
        have h13 : 0 ≤ (s ^ 2)⁻¹ := by positivity
        nlinarith [sq_nonneg ‖w p.1 p.2‖, mul_nonneg h13 (sq_nonneg ‖w p.1 p.2‖),
          mul_nonneg h13 h12, mul_nonneg (sq_nonneg ‖σ p.1 p.2‖) hz]
      · rw [energyAlong_eq_zero hp, energyAlong_eq_zero hp, mul_zero]
    rw [sq, ← mul_assoc] at h8
    exact h8.trans ((mul_le_mul' (mul_le_mul' le_rfl h9) le_rfl).trans_eq (by ring))

/-- **The inequality of Sobolev along the planes** of a holomorphic curve. -/
theorem exists_pathFour_sq_le_of_planes
    (hml : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e m l t y‖ ≤ C) (W : Type*)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : ℝ → Y → W,
      IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < d}) V → pathFour e V ^ 2 ≤
        C * ((∑ k, pathMean e (planeDeriv e v m V k)) +
          (∑ i, pathMean e fun t y => ‖σ t y‖ • pathDeriv e V t y (unit i)) + pathMean e V) *
            pathMeanOne e V := by
  obtain ⟨M, hM⟩ := hml []
  obtain ⟨L, hL⟩ := hσ.exists_norm_le []
  have hB : ∀ i t y, ‖slowVectors v m σ i t y‖ ≤ max (1 + M) L := by
    rintro (k | k) t y
    · refine le_max_of_le_left ?_
      have h3 : ‖imQ (m t y)‖ ≤ 2 * M :=
        (norm_imQ_le_of_abs_le fun k => norm_le_pi_norm (m t y) k).trans
          (mul_le_mul_of_nonneg_left (hM t y) zero_le_two)
      have h4 := norm_add_le (unit k) (imQ (v t y) * unit k * imQ (m t y))
      rw [norm_mul, norm_mul, norm_unit, norm_imQ (hv1 t y), one_mul, one_mul] at h4
      show ‖betaPart (v t y) (m t y) (unit k)‖ ≤ _
      rw [betaPart, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    · refine le_max_of_le_right ?_
      show ‖‖σ t y‖ • unit k‖ ≤ L
      rw [norm_smul, norm_norm, norm_unit, mul_one]
      exact (hL t y).1
  obtain ⟨C, hC⟩ := exists_pathFour_sq_le_of_chartBox he (continuous_slowVectors hσ hv hm) hB
    fun x₀ => hσ.exists_lintegral_pow_four_le hv hm hn hn1 hvl hv1 hm1 hm2 x₀ W
  refine ⟨|C|, abs_nonneg C, fun V hV => (hC V hV).trans ?_⟩
  have h1 (k : Fin 4) : (fun t y => pathDeriv e V t y (slowVectors v m σ (.inr k) t y)) =
      fun t y => ‖σ t y‖ • pathDeriv e V t y (unit k) :=
    funext₂ fun t y => pathDeriv_smul_vector V t y _ _
  rw [Fintype.sum_sum_type]
  simp only [h1]
  change C * (pathMean e V + ((∑ k, pathMean e (planeDeriv e v m V k)) + _)) * _ ≤ _
  rw [add_comm (pathMean e V)]
  have h2 (f : ℝ → Y → W) := pathMean_nonneg (e := e) f
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
    (add_nonneg (add_nonneg (Finset.sum_nonneg fun k _ => h2 _) (Finset.sum_nonneg fun k _ => h2 _))
      (h2 V))) (add_nonneg (h2 V) (Finset.sum_nonneg fun k _ => h2 _))

end SeibergWitten.VortexSurface
