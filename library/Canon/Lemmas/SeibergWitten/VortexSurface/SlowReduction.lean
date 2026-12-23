/-
The linearised Seiberg-Witten equations and their adjoint at a vortex along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveEquation
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldSize
import Canon.Lemmas.SeibergWitten.VortexSurface.RadialWeight
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowEstimates
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowMono
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexMass

/-!
# The reduction to slow fields near the curve

The Seiberg-Witten equations, linearised at the vortex of width `ρ⁻¹` along a holomorphic curve,
bound a test field up to its slow part near the curve. The adjoint does the same for slow values.

## Main result

* `SeibergWitten.VortexSurface.exists_slowHalf_near`
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The sum of the bounds. -/
private theorem add_le_of_bounds {K X Z ρ l a l₁ a₁ l₂ a₂ r x₁ y₁ x₂ y₂ S T D : ℝ} (hK : 1 ≤ K)
    (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hρ : 0 ≤ ρ) (hl : 0 ≤ l) (ha : 0 ≤ a) (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁)
    (hl₁ : l₁ ≤ K * l + 4 * K * a) (ha₁ : a₁ ≤ a) (ha₂ : a₂ ≤ a₁)
    (h₁ : l₂ + y₁ + ρ * x₁ ≤ X * (l₁ + a₁)) (h₂ : ρ * x₂ + y₂ ≤ Z * (l₂ + a₂))
    (hr : ρ * r ≤ Z * (l + a)) (hS : S ≤ y₂ + 4 * K * a₂) (hT : T ≤ x₂) (hD : D ≤ r + x₁) :
    l₂ + S + ρ * T + a₂ + ρ * D ≤
      (5 * K * X + Z * (5 * K * X + 2) + 4 * K + 1) * (l + a) := by
  have h3 : l₁ + a₁ ≤ 5 * K * (l + a) := by
    linarith [mul_nonneg (zero_le_one.trans hK) hl, mul_le_mul_of_nonneg_right hK ha]
  have h4 : l₂ + y₁ + ρ * x₁ ≤ 5 * K * X * (l + a) := by
    linarith [mul_le_mul_of_nonneg_left h3 hX]
  have h5 : ρ * x₂ + y₂ ≤ Z * (5 * K * X + 1) * (l + a) := by
    have h6 : l₂ + a₂ ≤ (5 * K * X + 1) * (l + a) := by linarith [mul_nonneg hρ hx₁]
    linarith [mul_le_mul_of_nonneg_left h6 hZ]
  have h6 : 4 * K * a₂ ≤ 4 * K * (l + a) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_left hT hρ, mul_le_mul_of_nonneg_left hD hρ]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {v : ℝ → Y → Fin 3 → ℝ}
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  {κ d : ℝ} {g : ℂ → ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {m : ℝ → Y → Fin 3 → ℝ}
  (hσ : IsNormalSection he u v Ω σ P B) (hg : IsProfile κ g) (hκ : 0 < κ) (hd : 0 < d)
  (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
  (hml : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e m l t y‖ ≤ C)
  (hm1 : ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → m t y ⬝ᵥ m t y = 1)
  (hm2 : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → ∀ w : ℍ[ℝ],
    imQ (v t y) * w = w * imQ (direction he u y) →
      ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
        C * ‖σ t y‖ * ‖w‖)

include hu hu0 hv hvl hv1 hσ hg hκ hd hm hml hm1 hm2

/-- **The reduction to slow fields near the curve.** The linearised equations or their adjoint, for
the sign `s`, bound the difference of a field and a slow field `V` near the curve. They also bound
their own value at `V`, and the products of `V` and of its derivatives with the distance from the
curve. -/
theorem exists_slowHalf_near {s : ℝ} (hs : s = 1 ∨ s = -1) : ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ →
    ∀ U : ℝ → Y → SpinorPair, IsTestField Ω U → ∃ V : ℝ → Y → SpinorPair,
      IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < d}) V ∧
      (∀ t y, slowHalf s (v t y) (m t y) (direction he u y) (V t y) = V t y) ∧
      pathMean e (pathHessian he u s (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) V) +
        (∑ i, pathMean e fun t y => ‖σ t y‖ • pathDeriv e V t y (unit i)) +
        ρ * pathMean e (fun t y => ‖σ t y‖ • V t y) + pathMean e V +
        ρ * pathMean e (fun t y => U t y - V t y) ≤
          C * (pathMean e (pathHessian he u s (vortexForm he u v g ρ P σ)
            (vortexSpinor κ g ρ σ B) U) + pathMean e U) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨K₂, ρ₂, h2⟩ := exists_isSlowAlong hu hu0 hv hvl hv1 hσ hg hκ hml hm1 hm2
  obtain ⟨K₃, h3⟩ := hσ.exists_norm_vortex_le hn hn1 hv hvl hv1 hκ hg
  obtain ⟨K₄, h4⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  obtain ⟨K₅, hK₅, h5⟩ := exists_abs_pathDeriv_tubeCutoff_le hσ.contMDiff h4.norm_deriv_le
  obtain ⟨B₁, N, h6⟩ := exists_slowHalf (he := he) hu hu0 hv hvl hv1
  obtain ⟨C₁, N', h7⟩ := IsMassiveWeight.exists_pathMeanOne_le (he := he) hu hu0
  obtain ⟨K, hK⟩ : ∃ K, ∀ x ∈ ({1, K₂ + 1, K₃, K₄ + 1, K₅ / d} : Finset ℝ), x ≤ K :=
    Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hK
  obtain ⟨hK1, hK2, hK3, hK4, hK5⟩ := hK
  obtain ⟨X, hX⟩ : ∃ X, X = |B₁| * K ^ N := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = |C₁| * K ^ N' := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  refine ⟨5 * K * X + Z * (5 * K * X + 2) + 4 * K + 1, max (max 1 ρ₂) (3 * K / d),
    fun ρ hρ U hU => ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans ((le_max_left _ _).trans hρ)
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  have hρ2 : K ≤ ρ * (d / 3) := by
    have := (le_max_right _ _).trans hρ
    rw [div_le_iff₀ hd] at this
    linarith
  obtain ⟨h8, h9, h10⟩ := h2 ρ ((le_max_right _ _).trans ((le_max_left _ _).trans hρ))
  obtain ⟨hA, hφ⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff
    hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  set A := vortexForm he u v g ρ P σ
  set φ := vortexSpinor κ g ρ σ B
  have hAφ (Ω' : Set (ℝ × Y)) (t : ℝ) (y : Y) (_ : (t, y) ∈ Ω') :
      ‖A t y‖ ≤ K * ρ ∧ ‖φ t y‖ ≤ K * ρ := by
    have := mul_le_mul_of_nonneg_right hK3 hρ0.le
    exact (h3 ρ hρ1 t y).imp this.trans' this.trans'
  have h11 (t : ℝ) (y : Y) (hp : (t, y) ∈ Ω) (hw : K₂ ≤ ρ * ‖σ t y‖) :=
    (h10 t y hp hw).imp_left fun h => h.trans (mul_le_mul_of_nonneg_right
      (by linarith : K₂ ≤ K) (norm_nonneg (φ t y)))
  -- the cut-off function
  have hc := contMDiff_tubeCutoff hσ.contMDiff hd
  set c := tubeCutoff σ d
  have hc01 (t : ℝ) (y : Y) : 0 ≤ c t y ∧ c t y ≤ 1 := tubeCutoff_mem_Icc
  have hc' (t : ℝ) (y : Y) (i : Fin 4) : |pathDeriv e c t y (unit i)| ≤ K :=
    (h5 d hd t y (unit i)).trans ((mul_one _).trans_le hK5 |>.trans' (by rw [norm_unit]))
  have hc1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => 1 - c p.1 p.2 :=
    contMDiff_const.sub hc
  -- away from the curve
  have h12 : IsMassiveWeight he u Ω K ρ A φ fun t y => 1 - c t y := by
    refine ⟨fun t y i _ => ⟨?_, ?_⟩, fun t y hp hw => h11 t y hp ?_⟩
    · rw [abs_of_nonneg (sub_nonneg.2 (hc01 t y).2)]
      linarith [(hc01 t y).1]
    · rw [pathDeriv_comp (g := fun x : ℝ => 1 - x) (hc.mdifferentiableAt (by simp))
        (by fun_prop), fderiv_const_sub, fderiv_fun_id, neg_apply, abs_neg]
      exact hc' t y i
    · by_contra h
      rw [not_le] at h
      have h13 : ‖σ t y‖ ≤ d / 3 := by
        by_contra h13
        rw [not_le] at h13
        linarith [mul_lt_mul_of_pos_left h13 hρ0]
      rw [show c t y = 1 from tubeCutoff_eq_one hd h13, sub_self, abs_zero, mul_zero] at hw
      linarith
  have h13 := h7 K ρ s Ω A φ _ U hK1 hρ1 hs hA hφ hc1 (hAφ Ω) h12 hU
  -- near the curve
  have hcU : IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < d}) fun t y => c t y • U t y := by
    have h14 : IsTestField Ω fun t y => c t y • U t y :=
      hU.bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip hc
    refine ⟨h14.1, h14.2.1, Set.subset_inter h14.2.2 fun p hp => ?_⟩
    have h15 : ‖σ p.1 p.2‖ ≤ 2 * d / 3 := by
      refine closure_minimal (t := {p : ℝ × Y | ‖σ p.1 p.2‖ ≤ 2 * d / 3}) (fun q hq => ?_)
        (isClosed_le hσ.contMDiff.continuous.norm continuous_const) hp
      by_contra h15
      refine hq ?_
      simp only [show c q.1 q.2 = 0 from tubeCutoff_eq_zero hd (not_le.1 h15).le, zero_smul]
    exact lt_of_le_of_lt h15 (by linarith)
  have h14 := pathMean_pathHessian_smul_le (he := he) hu hu0 hs
    (zero_le_one.trans hK1) hA hφ hc hU fun t y _ =>
      ⟨(abs_of_nonneg (hc01 t y).1).trans_le ((hc01 t y).2.trans hK1), hc' t y⟩
  have h15 : pathMean e (fun t y => c t y • U t y) ≤ 1 * pathMean e U :=
    pathMean_le_mul he zero_le_one hU fun t y => by
      rw [norm_smul, Real.norm_of_nonneg (hc01 t y).1]
      exact mul_le_mul_of_nonneg_right (hc01 t y).2 (norm_nonneg _)
  obtain ⟨V, hV, hVt, h16, h17⟩ := h6 K ρ s _ m A φ _ hK1 hρ1 hs hm hA hφ
    (h8.mono le_rfl (by linarith) hρ0.le) (fun f hf => (h9 f ⟨hf.1, hf.2.1, hf.2.2.trans
      Set.inter_subset_left⟩).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) hcU
  -- the weight
  obtain ⟨hw, h18⟩ := isMassiveWeight_sqrt (he := he) (u := u) (A := A) (φ := φ)
    (Ω := Ω ∩ {p | ‖σ p.1 p.2‖ < d}) hσ.contMDiff hρ1
      (fun t y => (add_le_add (h4.norm_le t y) le_rfl).trans hK4) (fun t y i =>
        (h4.norm_deriv_le t y (unit i)).trans (by rw [norm_unit]; linarith)) hK2
          fun t y hp => h11 t y hp.1
  set w : ℝ → Y → ℝ := fun t y => √(‖σ t y‖ ^ 2 + (ρ ^ 2)⁻¹)
  have hσw (t : ℝ) (y : Y) : ‖σ t y‖ ≤ w t y :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
  have h19 := h7 K ρ s _ A φ _ V hK1 hρ1 hs hA hφ hw (hAφ _) h18 hVt
  have h20 := sum_pathMean_smul_le (he := he) (zero_le_one.trans hK1) hw h18 hVt
  have hσV {W : ℝ → Y → SpinorPair} (hW : IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < d}) W) :
      pathMean e (fun t y => ‖σ t y‖ • W t y) ≤ pathMean e fun t y => w t y • W t y := by
    have h21 : IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < d}) fun t y => w t y • W t y :=
      hW.bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip hw
    refine (pathMean_le_mul he zero_le_one h21 fun t y => ?_).trans_eq (one_mul _)
    rw [norm_smul, norm_smul, norm_norm, one_mul]
    exact mul_le_mul_of_nonneg_right ((hσw t y).trans (le_abs_self _)) (norm_nonneg _)
  have h21 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hσV (hVt.pathDeriv he (unit i))
  have h22 : pathMean e (fun t y => U t y - V t y) ≤ pathMean e (fun t y => (1 - c t y) • U t y) +
      pathMean e fun t y => c t y • U t y - V t y := by
    have h23 : IsTestField Ω fun t y => (1 - c t y) • U t y :=
      hU.bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip (g := fun t y => 1 - c t y) hc1
    refine Eq.trans_le (congrArg (pathMean e) (funext fun t => funext fun y => ?_))
      (h23.isCompactPath.pathMean_add_le he (hcU.isCompactPath.sub hVt.isCompactPath))
    module
  refine ⟨V, hVt, fun t y => ?_, ?_⟩
  · by_cases hy : (t, y) ∈ Ω ∩ {p | ‖σ p.1 p.2‖ < d}
    · have h23 := slowHalf_slowHalf (hv1 t y) (h8.dotProduct_plane t y hy) (hn1 y) s
        (c t y • U t y)
      rwa [← hV] at h23
    · have h23 : V t y = 0 := by
        by_contra h23
        exact hy (hVt.2.2 (subset_tsupport _ h23))
      rw [h23, (isLinearMap_slowHalf _ _ _ _).map_zero]
  · have hP (W W' : ℝ → Y → SpinorPair) : 0 ≤ pathMean e W + pathMean e W' :=
      add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)
    have hK0 (n : ℕ) : 0 ≤ K ^ n := by positivity
    refine add_le_of_bounds hK1 hX0 hZ0 hρ0.le (pathMean_nonneg _) (pathMean_nonneg _)
      (pathMean_nonneg _) (pathMeanOne_nonneg _) h14 (h15.trans_eq (one_mul _)) h16 (h17.trans ?_)
        (h19.trans ?_) ?_ (h21.trans h20) (hσV hVt) h22
    · rw [hX]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (hK0 _)) (hP _ _)
    · rw [hZ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (hK0 _)) (hP _ _)
    · rw [hZ]
      exact (le_add_of_nonneg_right (pathMeanOne_nonneg _)).trans (h13.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (hK0 _)) (hP _ _)))

end SeibergWitten.VortexSurface
