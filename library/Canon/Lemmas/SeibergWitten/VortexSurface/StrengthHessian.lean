/-
The linearised equations near a holomorphic curve for a perturbation of variable length.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CovariantHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldSize
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldStrength
import Canon.Lemmas.SeibergWitten.VortexSurface.PlaneDerivative
import Canon.Lemmas.SeibergWitten.VortexSurface.RadialWeight
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexMass
import Canon.Lemmas.SeibergWitten.VortexSurface.WeightedEstimate

/-!
# The linearised equations for a perturbation of variable length

If the length of the perturbation is one on a holomorphic curve, up to second order, then near the
curve the explicit field is close to the one for a perturbation of length one. So the linearised
equations at both are close to each other, too.

## Main result

* `SeibergWitten.VortexSurface.IsNormalSection.exists_pathMean_sub_le`
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The change of the connection is small where the length of the perturbation changes slowly. -/
theorem norm_strengthForm_le {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {t : ℝ} {y : Y} {m b : ℝ}
    (hv : v t y ⬝ᵥ v t y = 1)
    (hμ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun p : ℝ × Y => μ p.1 p.2) (t, y))
    (hm : 0 < m) (hμm : m ≤ μ t y) (hb : ∀ k, |pathDeriv e μ t y (unit k)| ≤ b) :
    ‖strengthForm e v μ t y‖ ≤ 4 * (b / m) := by
  have h0 : 0 < μ t y := hm.trans_le hμm
  rw [strengthForm, norm_mul, norm_imQ hv, one_mul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
    (b := ∑ _ : Fin 4, b / m) (by simp))
  have h1 := Real.hasDerivAt_log h0.ne'
  rw [norm_smul, norm_unit, mul_one, pathDeriv_comp hμ h1.differentiableAt, h1.hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, norm_mul, norm_inv,
    Real.norm_of_nonneg h0.le, Real.norm_eq_abs, ← div_eq_mul_inv]
  exact div_le_div₀ ((abs_nonneg _).trans (hb k)) (hb k) hm hμm

variable [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {v : ℝ → Y → Fin 3 → ℝ} (hv : HasBoundedDerivs e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  {κ : ℝ} {g : ℂ → ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
  (hσ : IsNormalSection he u v Ω σ P B) (hg : IsProfile κ g) (hκ : 0 < κ)
  {μ : ℝ → Y → ℝ} (hμ : HasBoundedDerivs e μ) {m₀ : ℝ} (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)

include hu hu0 hv hv1 hσ hg hκ hμ hm hμm

/-- **Near the surface** the linearised equations at an approximate solution are near those at the
explicit fields for a perturbation of length one. -/
theorem IsNormalSection.exists_pathMean_sub_le (hμσ : ∃ M, ∀ p ∈ Ω,
      |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2 ∧
        ∀ k, |pathDeriv e μ p.1 p.2 (unit k)| ≤ M * ‖σ p.1 p.2‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s d₁ ρ δ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair),
      s = 1 ∨ s = -1 → C * d₁ ≤ 1 → 1 ≤ d₁ * ρ → 0 < d₁ → 0 ≤ δ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖σ p.1 p.2‖ < d₁ →
        ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ δ ∧
          ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ δ) →
      IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < d₁}) V →
        pathMean e (fun t y => pathHessian he u s (vortexForm he u v g ρ P σ)
            (vortexSpinor κ g ρ σ B) V t y - pathHessian he u s A φ V t y) ≤
          C * (d₁ * pathMean e (pathHessian he u s A φ V) + (d₁ + δ) * pathMean e V) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨M, hM⟩ := hμσ
  obtain ⟨C₁, N, h1⟩ := IsMassiveWeight.exists_pathMeanOne_smul_le (he := he) hu hu0
  obtain ⟨C₂, h2⟩ :=
    hσ.exists_norm_vortex_le hn hn1 hv.contMDiff hv.exists_norm_le hv1 hκ hg
  obtain ⟨K₁, h3⟩ :=
    hσ.exists_le_norm_vortexSpinor hu hu0 hv.contMDiff hv.exists_norm_le hv1 hg hκ 2
  obtain ⟨K₄, h4⟩ := hσ.exists_fieldBounds hn hn1 hv.contMDiff hv.exists_norm_le
  obtain ⟨L, hL⟩ : ∃ L, ∀ x ∈ ({1, M, C₂, K₁ + 1, K₄ + 1} : Finset ℝ), x ≤ L :=
    Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hL
  obtain ⟨a1, a2, a3, a4, a5⟩ := hL
  have hL0 : 0 < L := zero_lt_one.trans_le a1
  -- the constants
  obtain ⟨a, ha⟩ : ∃ a, a = 2 + 4 * (L / m₀) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = L ^ 2 * (|C₁| * L ^ N) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  refine ⟨L + 2 * a + 4 * E, by positivity, fun s d₁ ρ δ A φ V hs hd hdρ hd0 hδ hA hφ hAφ hV => ?_⟩
  have hLd : 0 ≤ L * d₁ := by positivity
  have had : 0 ≤ a * d₁ := by positivity
  have hEd : 0 ≤ E * d₁ := by positivity
  have hd1 : d₁ ≤ 1 := by nlinarith
  have hLρ : L ≤ ρ := le_of_mul_le_mul_left (a := d₁) (by linarith) hd0
  have hρ1 : 1 ≤ ρ := a1.trans hLρ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  obtain ⟨hA₀, hφ₀⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 hv.contMDiff hv1
    hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  -- the distance from the curve is a weight
  obtain ⟨w, hwe⟩ : ∃ w : ℝ → Y → ℝ, w = fun t y => √(‖σ t y‖ ^ 2 + (ρ ^ 2)⁻¹) := ⟨_, rfl⟩
  obtain ⟨hw, hw'⟩ := isMassiveWeight_sqrt (he := he) (u := u) (K := L) (K₁ := K₁)
    (A := vortexForm he u v g ρ P σ) (φ := vortexSpinor κ g ρ σ B)
    (Ω := Ω ∩ {p | ‖σ p.1 p.2‖ < d₁}) hσ.contMDiff hρ1
    (fun t y => (add_le_add (h4.norm_le t y) le_rfl).trans a5)
    (fun t y i => (h4.norm_deriv_le t y (unit i)).trans (by rw [norm_unit, mul_one]; linarith))
    a4 fun t y _ hr => (h3 ρ (by linarith) t y hr).imp_left fun h => h.trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hσw (t : ℝ) (y : Y) : ‖σ t y‖ ≤ w t y := by
    rw [hwe]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
  have hwd (t : ℝ) (y : Y) (h : ‖σ t y‖ < d₁) : w t y ≤ 2 * d₁ := by
    rw [hwe]
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    have b1 : (ρ ^ 2)⁻¹ ≤ d₁ ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity), ← mul_pow]
      exact one_le_pow₀ hdρ
    nlinarith [norm_nonneg (σ t y)]
  rw [← hwe] at hw'
  replace hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => w p.1 p.2 := by
    rw [hwe]
    exact hw
  have h5 := h1 L ρ s _ _ _ w V a1 hρ1 hs hA₀ hφ₀ hw (fun t y _ => (h2 ρ hρ1 t y).imp
    (fun h => h.trans (mul_le_mul_of_nonneg_right a3 hρ0.le))
      fun h => h.trans (mul_le_mul_of_nonneg_right a3 hρ0.le)) hw' hV
  have h6 (t : ℝ) (y : Y) := (h2 ρ hρ1 t y).2.trans (mul_le_mul_of_nonneg_right a3 hρ0.le)
  generalize vortexForm he u v g ρ P σ = A₀ at *
  generalize vortexSpinor κ g ρ σ B = φ₀ at *
  have hw0 (t : ℝ) (y : Y) : 0 ≤ w t y := (norm_nonneg _).trans (hσw t y)
  have hwV : IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < d₁}) fun t y => w t y • V t y :=
    hV.bilin (ContinuousLinearMap.lsmul ℝ ℝ).flip hw
  have hL₀ := IsTestField.pathHessian (he := he) hu hu0 hA₀ hφ₀ hV s
  have hL₁ := IsTestField.pathHessian (he := he) hu hu0 hA hφ hV s
  -- the difference of the equations
  have h7 (t : ℝ) (y : Y) : ‖pathHessian he u s A₀ φ₀ V t y - pathHessian he u s A φ V t y‖ ≤
      a * (d₁ + δ) * ‖V t y‖ + L ^ 2 * d₁ * ρ * ‖w t y • V t y‖ := by
    rw [pathHessian_eq_add A φ, add_sub_cancel_left]
    refine (norm_fieldTerm_le hs (hn1 y) _ _ _).trans ?_
    by_cases hp : (t, y) ∈ Ω ∩ {p | ‖σ p.1 p.2‖ < d₁}
    · obtain ⟨b1, b2⟩ := hAφ _ hp.1 hp.2
      obtain ⟨b3, b4⟩ := hM _ hp.1
      rw [norm_smul, Real.norm_of_nonneg (hw0 t y), ← mul_assoc, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hpd : ‖σ t y‖ < d₁ := hp.2
      have b5 : |√(μ t y) - 1| ≤ |μ t y - 1| := by
        have b6 := Real.sqrt_nonneg (μ t y)
        have b7 : μ t y - 1 = (√(μ t y) - 1) * (√(μ t y) + 1) := by
          linear_combination -Real.mul_self_sqrt (hm.le.trans (hμm t y))
        rw [b7, abs_mul, abs_of_nonneg (by linarith : 0 ≤ √(μ t y) + 1)]
        exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      have b6 : |√(μ t y) - 1| ≤ L * (d₁ * w t y) := by
        refine b5.trans (b3.trans (mul_le_mul a2 ?_ (sq_nonneg _) hL0.le))
        rw [sq]
        exact mul_le_mul hpd.le (hσw t y) (norm_nonneg _) hd0.le
      have b7 : ‖φ₀ t y - φ t y‖ ≤ δ + L * (d₁ * w t y) * (L * ρ) := by
        have b8 : φ₀ t y - φ t y = -(φ t y - √(μ t y) • φ₀ t y) - (√(μ t y) - 1) • φ₀ t y := by
          module
        rw [b8]
        refine norm_sub_le_of_le ((norm_neg _).trans_le b2) ?_
        rw [norm_smul]
        exact mul_le_mul b6 (h6 t y) (norm_nonneg _) ((abs_nonneg _).trans b6)
      have b8 : ‖A₀ t y - A t y‖ ≤ δ + 4 * (L * d₁ / m₀) := by
        have b9 : A₀ t y - A t y = -(A t y - (A₀ t y + strengthForm e v μ t y)) -
            strengthForm e v μ t y := by abel
        rw [b9]
        exact norm_sub_le_of_le ((norm_neg _).trans_le b1) (norm_strengthForm_le (hv1 t y)
          (hμ.contMDiff.mdifferentiableAt (by simp)) hm (hμm t y) fun k => (b4 k).trans
            (mul_le_mul a2 hpd.le (norm_nonneg _) hL0.le))
      have b9 : 0 ≤ L / m₀ * δ := by positivity
      calc _ ≤ δ + L * (d₁ * w t y) * (L * ρ) + (δ + 4 * (L * d₁ / m₀)) := add_le_add b7 b8
        _ ≤ _ := by
          rw [ha, mul_div_right_comm]
          linarith
    · simp [hV.apply_eq_zero hp]
  have h8 := hV.pathMean_le_add he hwV (by positivity) (by positivity) h7
  have h9 : pathMean e (fun t y => w t y • pathHessian he u s A₀ φ₀ V t y) ≤
      2 * d₁ * pathMean e (pathHessian he u s A₀ φ₀ V) :=
    pathMean_le_mul he (by positivity) hL₀ fun t y => by
      rw [norm_smul, Real.norm_of_nonneg (hw0 t y)]
      by_cases hp : (t, y) ∈ Ω ∩ {p | ‖σ p.1 p.2‖ < d₁}
      · exact mul_le_mul_of_nonneg_right (hwd t y hp.2) (norm_nonneg _)
      · simp [hL₀.apply_eq_zero hp]
  have h10 := (hL₀.sub hL₁).pathMean_le_add he hL₁ zero_le_one zero_le_one
    (F := pathHessian he u s A₀ φ₀ V) fun t y => by
      rw [one_mul, one_mul]
      exact norm_le_norm_sub_add _ _
  have h11 := pathMeanOne_nonneg (e := e) fun t y => w t y • V t y
  have h12 := pathMean_nonneg (e := e) V
  have h13 := pathMean_nonneg (e := e) (pathHessian he u s A φ V)
  have h14 := pathMean_nonneg (e := e) fun t y => w t y • pathHessian he u s A₀ φ₀ V t y
  have h15 := pathMean_nonneg (e := e) fun t y =>
    pathHessian he u s A₀ φ₀ V t y - pathHessian he u s A φ V t y
  generalize pathMean e (fun t y => pathHessian he u s A₀ φ₀ V t y - pathHessian he u s A φ V t y) =
    x at *
  generalize pathMean e (pathHessian he u s A φ V) = x₁ at *
  generalize pathMean e V = q at *
  have h16 : ρ * pathMean e (fun t y => w t y • V t y) ≤
      |C₁| * L ^ N * (2 * d₁ * (x + x₁) + q) := by
    have b1 : C₁ * L ^ N ≤ |C₁| * L ^ N :=
      mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)
    refine (le_add_of_nonneg_right h11).trans (h5.trans (mul_le_mul b1 (add_le_add_left (h9.trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))) q) (by positivity) (by positivity)))
    linarith
  have h17 : x ≤ a * (d₁ + δ) * q + E * d₁ * (2 * d₁ * (x + x₁) + q) := by
    refine h8.trans (add_le_add le_rfl ?_)
    rw [mul_assoc (L ^ 2 * d₁)]
    refine (mul_le_mul_of_nonneg_left h16 (by positivity)).trans_eq ?_
    rw [hE]
    ring
  have h18 : E * d₁ * (d₁ * x) ≤ 1 / 4 * x :=
    mul_le_mul (by linarith) (mul_le_of_le_one_left h15 hd1) (by positivity) (by norm_num)
  have h19 : E * d₁ * (d₁ * x₁) ≤ E * d₁ * x₁ :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h13 hd1) hEd
  have h20 : 0 ≤ L * (d₁ * x₁ + (d₁ + δ) * q) + 2 * a * (d₁ * x₁) + 4 * E * (δ * q) := by positivity
  have h21 := mul_nonneg hEd h12
  linarith

end SeibergWitten.VortexSurface
