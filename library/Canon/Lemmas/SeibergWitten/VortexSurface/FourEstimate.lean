/-
The estimates for slow and fast parts at the vortex along a regular curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldSize
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowEstimates

/-!
# Estimates at a regular curve

Near a regular curve the vortex changes slowly along the curve, and elsewhere its spinor is large.
In both cases there are estimates for the slow and the fast parts of variations, and a cut-off
function joins them.

## Main results

* `SeibergWitten.VortexSurface.IsMassiveWeight.exists_hasSlowEstimates`: the estimates where the
  spinor is large.
* `SeibergWitten.VortexSurface.exists_hasSlowEstimates`: the estimates at a regular curve.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Cut-offs of the norm have bounded derivatives. -/
private theorem exists_norm_fderiv_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {d : ℝ} (hd : 0 < d) : ∃ C, ∀ w : V,
    ‖fderiv ℝ (fun w : V => Real.smoothTransition (2 - 3 * ‖w‖ / d)) w‖ ≤ C ∧
      ‖fderiv ℝ (fun w : V => 1 - Real.smoothTransition (2 - 3 * ‖w‖ / d)) w‖ ≤ C := by
  have h1 : HasCompactSupport fun w : V => Real.smoothTransition (2 - 3 * ‖w‖ / d) :=
    HasCompactSupport.intro (isCompact_closedBall 0 d) fun w hw => by
      rw [mem_closedBall_zero_iff, not_le] at hw
      refine Real.smoothTransition.zero_of_nonpos ?_
      rw [sub_nonpos, le_div_iff₀ hd]
      linarith
  obtain ⟨C, hC⟩ := (h1.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((contDiff_smoothTransition_norm hd).continuous_fderiv (by simp))
  refine ⟨C, fun w => ⟨hC w, ?_⟩⟩
  rw [fderiv_const_sub, norm_neg]
  exact hC w

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} [CompactSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {κ d : ℝ} {g : ℂ → ℝ} (hσ : IsNormalSection he u v Ω σ P B)
  (hg : IsProfile κ g) (hκ : 0 < κ) [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

include hu hu0 hv1

/-- **The estimates where the spinor is large.** -/
theorem IsMassiveWeight.exists_hasSlowEstimates {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, ∀ (ρ : ℝ)
    (Ω : Set (ℝ × Y)) (m : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]), 1 ≤ ρ →
      (∀ t y, m t y ⬝ᵥ m t y ≤ 1) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ t y, (t, y) ∈ Ω → ‖A t y‖ ≤ K * ρ ∧ ‖φ t y‖ ≤ K * ρ) →
      IsMassiveWeight he u Ω K ρ A φ (fun _ _ => 1) → HasSlowEstimates he u v m Ω C ρ A φ := by
  obtain ⟨C₁, N, h1⟩ := IsMassiveWeight.exists_pathMeanOne_le (he := he) hu hu0
  obtain ⟨C₂, h2⟩ := exists_pathFour_le he SpinorPair
  set D := |C₁ * K ^ N|
  have hD : 0 ≤ D := abs_nonneg _
  have hC : 0 ≤ |C₂| := abs_nonneg _
  refine ⟨2 * ((|C₂| * D) ^ 2 + |C₂| * D + D), fun ρ Ω m A φ hρ hm hA hφ hΩ hw => ?_⟩
  have h3 {V : ℝ → Y → SpinorPair} (hV : IsTestField Ω V) {s : ℝ} (hs : s = 1 ∨ s = -1) :
      ρ * pathMean e V + pathMeanOne e V ≤
        D * (pathMean e V + pathMean e (pathHessian he u s A φ V)) := by
    have h4 := h1 K ρ s Ω A φ _ V hK hρ hs hA hφ contMDiff_const hΩ hw hV
    simp only [one_smul] at h4
    refine h4.trans ((mul_le_mul_of_nonneg_right (le_abs_self _)
      (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _))).trans_eq ?_)
    rw [add_comm (pathMean e V)]
  have h4 (V : ℝ → Y → SpinorPair) : 0 ≤ pathMeanOne e V :=
    add_nonneg (pathMean_nonneg _) (Finset.sum_nonneg fun _ _ => pathMean_nonneg _)
  have h5 {V : ℝ → Y → SpinorPair} (hV : IsTestField Ω V) : pathFour e V ≤
      |C₂| * D * (pathMean e V + pathMean e (pathHessian he u 1 A φ V)) := by
    have h6 := mul_nonneg (zero_le_one.trans hρ) (pathMean_nonneg (e := e) V)
    refine (h2 V ⟨hV.1, hV.2.1, Set.subset_univ _⟩).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) (by linarith [h3 hV (.inl rfl)]) (h4 V) hC
  have h6 (s : ℝ) (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) :
      ‖V t y - slowHalf s (v t y) (m t y) (direction he u y) (V t y)‖ ≤ 2 * ‖V t y‖ := by
    have := norm_slowHalf_le (hv1 t y).le (hm t y) (dotProduct_direction_self he u (hu0 y)).le s
      (V t y)
    exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨fun V hV => ?_, fun V hV => ?_, fun U hU => ?_⟩
  · have h7 := pathMean_nonneg (e := e) V
    have h8 := pathMean_nonneg (e := e) (pathHessian he u 1 A φ V)
    have h9 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h5 hV) 2
    generalize pathMean e V = a at *
    generalize pathMean e (pathHessian he u 1 A φ V) = l at *
    have h10 : (a + l) ^ 2 ≤ 2 * (ρ * a * (a + l) + l ^ 2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hρ) (mul_nonneg h7 (add_nonneg h7 h8))]
    calc pathFour e V ^ 2 ≤ (|C₂| * D * (a + l)) ^ 2 := h9
      _ = (|C₂| * D) ^ 2 * (a + l) ^ 2 := mul_pow _ _ _
      _ ≤ (|C₂| * D) ^ 2 * (2 * (ρ * a * (a + l) + l ^ 2)) := by gcongr
      _ = 2 * (|C₂| * D) ^ 2 * (ρ * a * (a + l) + l ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hC hD]) (by positivity)
  · refine (hV.isCompactPath.pathFour_le_mul he zero_le_two fun t y => ?_).trans
      ((mul_le_mul_of_nonneg_left (h5 hV) zero_le_two).trans ?_)
    · simpa [slowHalf] using h6 1 V t y
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (|C₂| * D)])
        (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _))
  · have h7 := hU.isCompactPath.pathMean_le_mul he zero_le_two (h6 (-1) U)
    simp only [slowHalf, show ¬(0 : ℝ) < -1 by norm_num, if_false] at h7
    have h8 := add_nonneg (pathMean_nonneg (e := e) U)
      (pathMean_nonneg (e := e) (pathHessian he u (-1) A φ U))
    have h9 := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (|C₂| * D), mul_nonneg hC hD] :
      2 * D ≤ 2 * ((|C₂| * D) ^ 2 + |C₂| * D + D)) h8
    linarith [mul_le_mul_of_nonneg_left h7 (zero_le_one.trans hρ), h3 hU (.inr rfl), h4 U]

variable {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hd : IsRetraction e σ d foot R)
  (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
    ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
  (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
  (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
  (hml : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e m l t y‖ ≤ C)
  (hm1 : ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → m t y ⬝ᵥ m t y = 1)
  (hm2 : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → ∀ w : ℍ[ℝ],
    imQ (v t y) * w = w * imQ (direction he u y) →
      ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
        C * ‖σ t y‖ * ‖w‖)

include hv hvl hσ hg hκ hd hc hΩ hm hml hm1 hm2

/-- **The estimates at a regular curve.** -/
theorem exists_hasSlowEstimates (hm3 : ∀ t y, m t y ⬝ᵥ m t y ≤ 1) : ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ →
    HasSlowEstimates he u v m Ω C ρ (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hd0 := hd.pos
  obtain ⟨K₁, ρ₁, h1⟩ := exists_isSlowRegion hu hu0 hv hvl hv1 hσ hg hκ hm hml hd hc hΩ hm1 hm2
  obtain ⟨K₂, h2⟩ := hσ.exists_le_norm_vortexSpinor hu hu0 hv hvl hv1 hg hκ 2
  obtain ⟨C₃, N, h3⟩ := IsSlowRegion.exists_hasSlowEstimates (he := he) hu hu0 hv hvl hv1
  obtain ⟨K₄, h4⟩ := hσ.exists_norm_vortex_le hn hn1 hv hvl hv1 hκ hg
  obtain ⟨K₅, h5⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  obtain ⟨K₆, h6⟩ := exists_norm_fderiv_le (V := ℍ[ℝ]) hd0
  obtain ⟨K, hK⟩ := Finset.exists_le ({1, K₁, K₂, K₄, K₆ * K₅} : Finset ℝ)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hK
  obtain ⟨hK0, hK1, hK2, hK4, hK6⟩ := hK
  obtain ⟨C₇, h7⟩ := IsMassiveWeight.exists_hasSlowEstimates (he := he) hu hu0 hv1 hK0
  obtain ⟨K', hK'⟩ := Finset.exists_le ({1, K, C₃ * K ^ N, C₇} : Finset ℝ)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hK'
  obtain ⟨hK'0, hK'1, hK'2, hK'3⟩ := hK'
  refine ⟨37 * Fintype.card (Fin 2) ^ 2 * K' ^ 3, max (max 1 ρ₁) (max K₂ (3 * K / d)),
    fun ρ hρ => ?_⟩
  obtain ⟨⟨hρ1, hρ2⟩, hρ3, hρ4⟩ := max_le_iff.1 hρ |>.imp max_le_iff.1 max_le_iff.1
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  obtain ⟨hA, hφ⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff
    hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  have hσ1 (t : ℝ) (y : Y) (i : Fin 4) : ‖pathDeriv e σ t y (unit i)‖ ≤ K₅ :=
    (h5.norm_deriv_le t y (unit i)).trans_eq (by rw [norm_unit, mul_one])
  -- near the curve
  have h12 := h3 K ρ _ m _ _ _ hK0 hρ1 ((h1 ρ hρ2).mono subset_rfl hK1 hρ0.le)
  -- away from the curve
  have h13 : HasSlowEstimates he u v m (Ω ∩ {p | d / 3 ≤ ‖σ p.1 p.2‖}) C₇ ρ
      (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) := by
    refine h7 ρ _ m _ _ hρ1 hm3 hA hφ (fun t y _ => ?_) ⟨fun t y i _ => ⟨by simpa using hK0, ?_⟩,
      fun t y hp _ => (h2 ρ hρ3 t y ?_).imp_left fun h =>
        h.trans (mul_le_mul_of_nonneg_right hK2 (norm_nonneg _))⟩
    · have := mul_le_mul_of_nonneg_right hK4 hρ0.le
      exact (h4 ρ hρ1 t y).imp this.trans' this.trans'
    · simpa [pathDeriv, frameDeriv_fun_const] using zero_le_one.trans hK0
    · refine hK2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hp.2 hρ0.le))
      rw [div_le_iff₀ hd0] at hρ4
      linarith
  have hf := contDiff_smoothTransition_norm (V := ℍ[ℝ]) hd0
  have h14 {f : ℍ[ℝ] → ℝ} (hf : ContDiff ℝ ∞ f) (h : ∀ w, ‖fderiv ℝ f w‖ ≤ K₆) (t : ℝ) (y : Y)
      (j : Fin 4) : |pathDeriv e (fun t y => f (σ t y)) t y (unit j)| ≤ K' := by
    rw [pathDeriv_comp (hσ.contMDiff.mdifferentiableAt (by simp)) (hf.differentiable (by simp) _)]
    exact ((fderiv ℝ f (σ t y)).le_opNorm _).trans ((mul_le_mul (h _) (hσ1 t y j)
      (norm_nonneg _) ((norm_nonneg (fderiv ℝ f 0)).trans (h 0))).trans (hK6.trans hK'1))
  refine HasSlowEstimates.of_cover hu hu0 hv.continuous hm.continuous hA hφ
    (Ω := ![Ω ∩ {p | ‖σ p.1 p.2‖ < d}, Ω ∩ {p | d / 3 ≤ ‖σ p.1 p.2‖}])
    (χ := ![tubeCutoff σ d, fun t y => 1 - tubeCutoff σ d t y])
    (Fin.forall_fin_two.2 ⟨h12.mono hK'2 hρ0.le, h13.mono hK'3 hρ0.le⟩) hK'0 hρ1
    (Fin.forall_fin_two.2 ⟨⟨hf.comp_contMDiff hσ.contMDiff, ?_, fun t y j => ⟨?_, ?_⟩⟩,
      ⟨((contDiff_const (c := (1 : ℝ))).sub hf).comp_contMDiff hσ.contMDiff, ?_,
        fun t y j => ⟨?_, ?_⟩⟩⟩) fun t y => by simp
  · rintro p ⟨hp, hpΩ⟩
    refine ⟨hpΩ, lt_of_le_of_lt ?_ (by linarith : 2 * d / 3 < d)⟩
    refine closure_minimal (t := {p : ℝ × Y | ‖σ p.1 p.2‖ ≤ 2 * d / 3}) (fun q hq => ?_)
      (isClosed_le hσ.contMDiff.continuous.norm continuous_const) hp
    refine (not_lt.1 fun h => hq (Real.smoothTransition.zero_of_nonpos ?_) :
      ‖σ q.1 q.2‖ ≤ 2 * d / 3)
    rw [sub_nonpos, le_div_iff₀ hd0]
    linarith
  · exact (abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le
      ((Real.smoothTransition.le_one _).trans hK'0)
  · exact h14 hf (fun w => (h6 w).1) t y j
  · rintro p ⟨hp, hpΩ⟩
    refine ⟨hpΩ, closure_minimal (t := {p : ℝ × Y | d / 3 ≤ ‖σ p.1 p.2‖}) (fun q hq => ?_)
      (isClosed_le continuous_const hσ.contMDiff.continuous.norm) hp⟩
    refine (not_lt.1 fun h => hq (sub_eq_zero.2 (Real.smoothTransition.one_of_one_le ?_).symm) :
      d / 3 ≤ ‖σ q.1 q.2‖)
    have : 3 * ‖σ q.1 q.2‖ / d ≤ 1 := by
      rw [div_le_one hd0]
      linarith
    linarith
  · have h15 := Real.smoothTransition.nonneg (2 - 3 * ‖σ t y‖ / d)
    have h16 := Real.smoothTransition.le_one (2 - 3 * ‖σ t y‖ / d)
    exact (abs_of_nonneg (sub_nonneg.2 h16)).trans_le ((sub_le_self _ h15).trans hK'0)
  · exact h14 (contDiff_const.sub hf) (fun w => (h6 w).2) t y j

end SeibergWitten.VortexSurface
