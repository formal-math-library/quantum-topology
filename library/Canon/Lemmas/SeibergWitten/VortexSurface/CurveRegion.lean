/-
The neighbourhood of a holomorphic curve as a region with slow directions.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.RadialWeight
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowMultiple
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowSobolev
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexMass
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The neighbourhood of a curve

Let `σ` be a section whose zeros are a regular holomorphic curve. Near the curve a vortex along the
zeros of `σ` changes slowly along the curve, and its spinor is large where the distance from the
curve is. This holds for perturbations of any length.

## Main results

* `SeibergWitten.VortexSurface.exists_isSlowRegion_of_strength`: perturbations of any length.
* `SeibergWitten.VortexSurface.exists_isSlowRegion`: perturbations of constant length.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
  {m v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {d κ m₀ : ℝ} {g : ℂ → ℝ}
  {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

section Strength

variable (hv : HasBoundedDerivs e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : IsNormalSection he u v Ω σ P B) (hg : IsProfile κ g) (hκ : 0 < κ)
  (hμ : HasBoundedDerivs e μ) (hm₀ : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)

include hu hu0 hv hv1 hσ hg hκ hμ hm₀ hμm

omit [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Away from the curve the explicit spinor is large and nearly parallel. -/
private theorem exists_le_norm_strength : ∃ K : ℝ, ∀ ρ, K ≤ ρ → ∀ t y, K ≤ ρ * ‖σ t y‖ →
    ρ ≤ K * ‖√(μ t y) • vortexSpinor κ g ρ σ B t y‖ ∧
      2 * ∑ i, ‖spinorDeriv he u (fun t y => vortexForm he u v g ρ P σ t y + strengthForm e v μ t y)
        (fun t y => √(μ t y) • vortexSpinor κ g ρ σ B t y) t y (unit i)‖ ≤
          ‖√(μ t y) • vortexSpinor κ g ρ σ B t y‖ ^ 2 := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨D, hD⟩ := exists_norm_spinorDeriv_add_smul_le (he := he) hn1
    (hasBoundedDerivs_strengthForm (he := he) hv hμ hm₀ hμm)
    (hμ.comp_of_pos (he := he) hm₀ hμm (F := Real.sqrt)
      (contDiffOn_id.sqrt fun x hx => (Set.mem_Ioi.1 hx).ne'))
  have hs₀ := Real.sqrt_pos.2 hm₀
  obtain ⟨K, hK⟩ := hσ.exists_le_norm_vortexSpinor hu hu0 hv.contMDiff hv.exists_norm_le hv1 hg hκ
    (4 / √m₀)
  obtain ⟨K', hK'⟩ := Finset.exists_le ({1, K, |K| / √m₀, 16 * |D| * |K| / m₀} : Finset ℝ)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hK'
  obtain ⟨a1, a2, a3, a4⟩ := hK'
  refine ⟨K', fun ρ hρ t y hr => ?_⟩
  have hρ0 : 0 < ρ := (zero_lt_one.trans_le a1).trans_le hρ
  obtain ⟨hA, hφ⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 hv.contMDiff hv1
    hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  obtain ⟨h1, h2⟩ := hK ρ (a2.trans hρ) t y (a2.trans hr)
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    hD (A := vortexForm he u v g ρ P σ) (hφ.mdifferentiableAt (x := (t, y)) (by simp)) (unit i)
  have h4 := Real.sqrt_le_sqrt (hμm t y)
  generalize vortexForm he u v g ρ P σ = A at *
  generalize vortexSpinor κ g ρ σ B = φ at *
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h5 := mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg (φ t y))
  have hK0 : 0 < |K| := pos_of_mul_pos_left (hρ0.trans_le (h1.trans h5)) (norm_nonneg _)
  rw [div_le_iff₀ hs₀] at a3
  rw [div_le_iff₀ hm₀] at a4
  rw [div_mul_eq_mul_div, div_le_iff₀ hs₀] at h2
  constructor
  · refine (h1.trans h5).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (a3.trans (mul_le_mul_of_nonneg_left h4
        (zero_le_one.trans a1)))
      (norm_nonneg _)
  · have h6 : 16 * |D| ≤ μ t y * ‖φ t y‖ := by
      refine le_of_mul_le_mul_right (a := |K|) ?_ hK0
      refine a4.trans ((mul_le_mul (hρ.trans (h1.trans h5)) (hμm t y) hm₀.le
        (by positivity)).trans_eq ?_)
      ring
    have h7 := Real.sq_sqrt (hm₀.le.trans (hμm t y))
    simp only [norm_unit, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h3
    have h8 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (μ t y))
    have h9 := mul_le_mul_of_nonneg_left h4
      (mul_nonneg (Real.sqrt_nonneg (μ t y)) (sq_nonneg ‖φ t y‖))
    have h10 := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (le_abs_self D)
      (by norm_num)).trans h6) (norm_nonneg (φ t y))
    rw [← h7] at h10
    push_cast at h3
    linarith

variable (hm : HasBoundedDerivs e m)
  (hm1 : ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → m t y ⬝ᵥ m t y = 1)
  (hm2 : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → ∀ w : ℍ[ℝ],
    imQ (v t y) * w = w * imQ (direction he u y) →
      ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
        C * ‖σ t y‖ * ‖w‖)

include hm hm1 hm2

/-- **Near a regular curve** the vortex changes slowly along the curve, for a perturbation of any
length. -/
theorem exists_isSlowRegion_of_strength (hd : IsRetraction e σ d foot R)
    (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
      ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
    (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω) :
    ∃ K ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → IsSlowRegion he u v m (Ω ∩ {p | ‖σ p.1 p.2‖ < d}) K ρ
      (fun t y => vortexForm he u v g ρ P σ t y + strengthForm e v μ t y)
      (fun t y => √(μ t y) • vortexSpinor κ g ρ σ B t y)
      fun t y => √(‖σ t y‖ ^ 2 + (ρ ^ 2)⁻¹) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv' := hv.contMDiff
  have hvl := hv.exists_norm_le
  have hml := hm.exists_norm_le
  have hQ := hasBoundedDerivs_strengthForm (he := he) hv hμ hm₀ hμm
  have hs := hμ.comp_of_pos (he := he) hm₀ hμm (F := Real.sqrt)
    (contDiffOn_id.sqrt fun x hx => (Set.mem_Ioi.1 hx).ne')
  have hs₀ := Real.sqrt_pos.2 hm₀
  obtain ⟨K₀, ρ₁, h1⟩ := exists_isSlowAlong hu hu0 hv' hvl hv1 hσ hg hκ hml hm1 hm2
  obtain ⟨K₁, h1'⟩ := IsSlowAlong.exists_add_smul (he := he) hn hn1 hv' hQ hs K₀
  obtain ⟨K₂, h2⟩ := exists_pathFour_sq_le_of_slow hu hu0 hv' hvl hv1 hσ hd hc hΩ hm.contMDiff hml
    hm1 hm2
  obtain ⟨K₃, -, h3⟩ := exists_pathMean_planeDeriv_le_of_slow hu hu0 hv' hvl hv1 hσ hd hc hΩ
    hm.contMDiff hml hm1 hm2
  obtain ⟨K₄, h4⟩ := hσ.exists_fieldBounds hn hn1 hv' hvl
  obtain ⟨K₅, h5⟩ := exists_le_norm_strength hu hu0 hv hv1 hσ hg hκ hμ hm₀ hμm
  obtain ⟨K, hK⟩ := Finset.exists_le
    ({0, K₁, K₂, K₃, K₄ + 1, K₅ + 1, |K₀| * (1 + (√m₀ ^ 2)⁻¹)} : Finset ℝ)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hK
  obtain ⟨hK0, hK1, hK2, hK3, hK4, hK5, hK6⟩ := hK
  refine ⟨K, max 1 (max ρ₁ K₅), fun ρ hρ => ?_⟩
  obtain ⟨hρ1, hρ2, hρ3⟩ := (max_le_iff.trans (and_congr_right' max_le_iff)).1 hρ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  obtain ⟨h6, h7, -⟩ := h1 ρ hρ2
  obtain ⟨hA, hφ⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 hv' hv1 hσ.contMDiff
    hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  obtain ⟨hw, hw'⟩ := isMassiveWeight_sqrt (he := he) (u := u) (K := K)
    (Ω := Ω ∩ {p | ‖σ p.1 p.2‖ < d}) hσ.contMDiff hρ1
    (fun t y => (add_le_add (h4.norm_le t y) le_rfl).trans hK4)
    (fun t y i => (h4.norm_deriv_le t y (unit i)).trans (by rw [norm_unit, mul_one]; linarith))
    hK5 fun t y hp hr => (h5 ρ hρ3 t y hr).imp_left fun h => h.trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans hK5) (norm_nonneg _))
  have h8 := h7.smul he hφ.continuous hs.contMDiff.continuous hs₀ fun t y =>
    (Real.sqrt_le_sqrt (hμm t y)).trans (le_abs_self _)
  -- the weight is larger than the distance
  have h9 {V : ℝ → Y → SpinorPair} (hV : IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < d}) V) (i : Fin 4) :
      pathMean e (fun t y => ‖σ t y‖ • pathDeriv e V t y (unit i)) ≤
        pathMean e fun t y => √(‖σ t y‖ ^ 2 + (ρ ^ 2)⁻¹) • pathDeriv e V t y (unit i) := by
    have hVi := IsTestField.pathDeriv (he := he) hV (unit i)
    refine (IsCompactPath.pathMean_le_mul he (hVi.isCompactPath.of_eq_zero
      (hw.continuous.smul hVi.1.continuous) fun t y h => by rw [h, smul_zero]) zero_le_one
        fun t y => ?_).trans_eq (one_mul _)
    rw [one_mul, norm_smul, norm_smul, norm_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right
      (by positivity))) (norm_nonneg _)
  have h10 (w : ℝ → Y → ℝ) (V F : ℝ → Y → SpinorPair) : 0 ≤ pathMean e F +
      (∑ i, pathMean e fun t y => w t y • pathDeriv e V t y (unit i)) + pathMean e V :=
    add_nonneg (add_nonneg (pathMean_nonneg _) (Finset.sum_nonneg fun _ _ => pathMean_nonneg _))
      (pathMean_nonneg _)
  have h11 {V : ℝ → Y → SpinorPair} (hV : IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < d}) V) {C : ℝ}
      (hC : C ≤ K) (F : ℝ → Y → SpinorPair) := mul_le_mul hC (add_le_add (add_le_add
        (le_refl (pathMean e F)) (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h9 hV i))
          (le_refl (pathMean e V))) (h10 _ _ _) hK0
  exact ⟨hm.contMDiff, hA.add hQ.contMDiff, hs.contMDiff.smul hφ, hw,
    (h1' hρ1 hA hφ h6).mono subset_rfl hK1 hρ0.le, fun f hf => (h8 f
      ⟨hf.1, hf.2.1, hf.2.2.trans Set.inter_subset_left⟩).trans (mul_le_mul_of_nonneg_right hK6
        (by positivity)), hw', fun V k hV hs => (h3 V hV hs k).trans (h11 hV hK3 _),
    fun V hV hs => (h2 V hV hs).trans (mul_le_mul (h11 hV hK2 _) (le_add_of_nonneg_right
      (mul_nonneg hρ0.le (pathMean_nonneg _))) (pathMeanOne_nonneg _) (mul_nonneg hK0 (h10 _ _ _)))⟩

end Strength

include hu hu0 in
/-- **Near a regular curve** the vortex changes slowly along the curve. -/
theorem exists_isSlowRegion
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B) (hg : IsProfile κ g)
    (hκ : 0 < κ)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
    (hml : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e m l t y‖ ≤ C)
    (hd : IsRetraction e σ d foot R)
    (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
      ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
    (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
    (hm1 : ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → m t y ⬝ᵥ m t y = 1)
    (hm2 : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → ∀ w : ℍ[ℝ],
      imQ (v t y) * w = w * imQ (direction he u y) →
        ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
          C * ‖σ t y‖ * ‖w‖) : ∃ K ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ →
      IsSlowRegion he u v m (Ω ∩ {p | ‖σ p.1 p.2‖ < d}) K ρ (vortexForm he u v g ρ P σ)
        (vortexSpinor κ g ρ σ B) fun t y => √(‖σ t y‖ ^ 2 + (ρ ^ 2)⁻¹) := by
  have h := exists_isSlowRegion_of_strength hu hu0 ⟨hv, hvl⟩ hv1 hσ hg hκ (μ := fun _ _ => 1)
    (hasBoundedDerivs_const he contMDiff_const) one_pos (fun _ _ => le_rfl) ⟨hm, hml⟩ hm1 hm2
    hd hc hΩ
  simpa [strengthForm, pathGradient, pathDeriv_const] using h

end SeibergWitten.VortexSurface
