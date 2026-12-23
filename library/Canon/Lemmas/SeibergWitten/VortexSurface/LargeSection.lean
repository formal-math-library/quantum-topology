/-
Variations of the explicit field away from a holomorphic curve are small.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldSize
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldStrength
import Canon.Lemmas.SeibergWitten.VortexSurface.LargeSpinor
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexMass

/-!
# Variations where the normal section is large

The spinor of the vortex of width `ρ⁻¹` along a holomorphic curve is of size `ρ` away from the
curve. So the linearised equations at fields near it bound variations there, with the factor `ρ⁻¹`.
The same holds for a perturbation of variable length.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.exists_pathMean_smul_le`
* `SeibergWitten.VortexSurface.IsNormalSection.exists_pathMean_smul_le_of_strength`
-/

open MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {v : ℝ → Y → Fin 3 → ℝ} {κ : ℝ} {g : ℂ → ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}

include hu hu0

section Strength

variable (hv : HasBoundedDerivs e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hσ : IsNormalSection he u v Ω σ P B) (hg : IsProfile κ g) (hκ : 0 < κ)
  {μ : ℝ → Y → ℝ} (hμ : HasBoundedDerivs e μ) {m₀ : ℝ} (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)

include hv hv1 hσ hg hκ hμ hm hμm

omit [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Where the normal section is large the spinor is large, for a perturbation of any length, and its
derivatives are not larger. -/
private theorem exists_le_norm_of_strength {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, ∀ ρ, K ≤ ρ → ∀ t y,
    c ≤ ‖σ t y‖ → ρ ≤ K * ‖√(μ t y) • vortexSpinor κ g ρ σ B t y‖ ∧ ∀ i,
      ‖spinorDeriv he u (fun t y => vortexForm he u v g ρ P σ t y + strengthForm e v μ t y)
        (fun t y => √(μ t y) • vortexSpinor κ g ρ σ B t y) t y (unit i)‖ ≤ K * ρ := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨C, δ, hC⟩ := hg.exists_radialBounds hκ
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv.contMDiff hv.exists_norm_le
  obtain ⟨K₁, h1⟩ :=
    hσ.exists_le_norm_vortexSpinor hu hu0 hv.contMDiff hv.exists_norm_le hv1 hg hκ 2
  obtain ⟨K₂, h2⟩ := hσ.exists_norm_vortex_le hn hn1 hv.contMDiff hv.exists_norm_le hv1 hκ hg
  have hr := hμ.comp_of_pos (he := he) hm hμm (F := Real.sqrt)
    (contDiffOn_id.sqrt fun x hx => (Set.mem_Ioi.1 hx).ne')
  obtain ⟨M, hM⟩ := hr.exists_norm_le []
  choose D hD using fun i => hr.exists_norm_le [i]
  obtain ⟨Q, hQ⟩ := (hasBoundedDerivs_strengthForm (he := he) hv hμ hm hμm).exists_norm_le []
  obtain ⟨S, hS⟩ : ∃ S, S = (√(2 * κ) + √(κ / 2)) * (20 * C ^ 3 * K ^ 2) := ⟨_, rfl⟩
  have hδ := hC.pos
  have hm' : 0 < √m₀ := Real.sqrt_pos.2 hm
  have hS0 : 0 ≤ S := by
    have := hC.nonneg
    rw [hS]
    positivity
  obtain ⟨L, hL⟩ : ∃ L, ∀ x ∈ ({1, K₁, K₁ / c, K₁ / √m₀, |M| * (S * (1 / (δ * c) + 1)) +
      (∑ i, |D i|) * |K₂| + |Q| * (|M| * |K₂|)} : Finset ℝ), x ≤ L := Finset.exists_le _
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hL
  obtain ⟨a1, a2, a3, a4, a5⟩ := hL
  refine ⟨L, fun ρ hρ t y hc' => ?_⟩
  have hρ1 : 1 ≤ ρ := a1.trans hρ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  have h3 : K₁ ≤ ρ * ‖σ t y‖ := ((div_le_iff₀ hc).1 (a3.trans hρ)).trans
    (mul_le_mul_of_nonneg_left hc' hρ0.le)
  have hr0 : 0 ≤ √(μ t y) := Real.sqrt_nonneg _
  obtain ⟨hA', hφ'⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 hv.contMDiff hv1
    hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  refine ⟨?_, fun i => ?_⟩
  · have h4 := (h1 ρ (a2.trans hρ) t y h3).1
    have h5 : √m₀ ≤ √(μ t y) := Real.sqrt_le_sqrt (hμm t y)
    rw [norm_smul, Real.norm_of_nonneg hr0]
    rw [div_le_iff₀ hm'] at a4
    calc ρ ≤ K₁ * ‖vortexSpinor κ g ρ σ B t y‖ := h4
      _ ≤ L * √(μ t y) * ‖vortexSpinor κ g ρ σ B t y‖ := by
        gcongr
        exact a4.trans (by gcongr)
      _ = _ := by ring
  · have h4 := norm_spinorDeriv_vortexSpinor_le (κ := κ) hg hρ0 hn hn1 hv.contMDiff hv1
      hσ.contMDiff hσ.imQ_mul hσ.contMDiff_spinor hC hK hρ1 t y (unit i)
    rw [← hS, norm_unit, mul_one] at h4
    have h5 : spinorDeriv he u (fun t y => vortexForm he u v g ρ P σ t y + strengthForm e v μ t y)
        (fun t y => √(μ t y) • vortexSpinor κ g ρ σ B t y) t y (unit i) =
      √(μ t y) • spinorDeriv he u (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) t y
          (unit i) + pathDeriv e (fun t y => √(μ t y)) t y (unit i) • vortexSpinor κ g ρ σ B t y -
          (1 / 2 * ⟪strengthForm e v μ t y, unit i⟫) • √(μ t y) •
            (vortexSpinor κ g ρ σ B t y * imQ (direction he u y)) := by
      rw [spinorDeriv, spinorDeriv, pathDeriv_smul (hr.contMDiff.mdifferentiableAt (by simp))
        (hφ'.mdifferentiableAt (by simp)), inner_add_left, smul_mul_assoc]
      module
    have h6 : ρ ^ 2 * Real.exp (-(δ * (ρ * ‖σ t y‖))) ≤ 1 / (δ * c) * ρ := by
      have h7 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (δ * (ρ * ‖σ t y‖)))
        (Real.exp_pos (-(δ * (ρ * ‖σ t y‖)))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h7
      have h8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc'
        (by positivity : 0 ≤ δ * ρ)) (Real.exp_pos (-(δ * (ρ * ‖σ t y‖)))).le
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      have h9 : δ * ρ * c * Real.exp (-(δ * (ρ * ‖σ t y‖))) ≤ 1 := by
        linarith [Real.exp_pos (-(δ * (ρ * ‖σ t y‖)))]
      linarith [mul_le_mul_of_nonneg_left h9 hρ0.le]
    have h7 : ‖√(μ t y)‖ ≤ |M| := (hM t y).trans (le_abs_self M)
    have h8 : ‖pathDeriv e (fun t y => √(μ t y)) t y (unit i)‖ ≤ ∑ i, |D i| :=
      (hD i t y).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |D i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
    have h9 : ‖vortexSpinor κ g ρ σ B t y‖ ≤ |K₂| * ρ :=
      (h2 ρ hρ1 t y).2.trans (mul_le_mul_of_nonneg_right (le_abs_self K₂) hρ0.le)
    have h10 : ‖1 / 2 * ⟪strengthForm e v μ t y, unit i⟫‖ ≤ |Q| := by
      have h11 := norm_inner_le_norm (𝕜 := ℝ) (strengthForm e v μ t y) (unit i)
      have h12 : ‖strengthForm e v μ t y‖ ≤ |Q| := (hQ t y).trans (le_abs_self Q)
      rw [norm_unit, mul_one] at h11
      rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
      linarith [norm_nonneg ⟪strengthForm e v μ t y, unit i⟫]
    rw [h5]
    refine ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_smul, norm_mul _ (imQ _), norm_imQ (hn1 y), mul_one]
    calc _ ≤ |M| * (S * (1 / (δ * c) * ρ + ρ)) + (∑ i, |D i|) * (|K₂| * ρ) +
          |Q| * (|M| * (|K₂| * ρ)) := by
            gcongr
            exact h4.trans (by gcongr)
      _ = (|M| * (S * (1 / (δ * c) + 1)) + (∑ i, |D i|) * |K₂| + |Q| * (|M| * |K₂|)) * ρ := by ring
      _ ≤ L * ρ := by gcongr

/-- The estimate where the normal section is large, for functions with bounded first derivatives. -/
private theorem exists_pathMean_smul_le_of_abs_le {c K : ℝ} (hc : 0 < c) {χ : ℝ → Y → ℝ}
    (hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ p.1 p.2)
    (hχK : ∀ t y, |χ t y| ≤ K ∧ ∀ i, |pathDeriv e χ t y (unit i)| ≤ K)
    (hχσ : ∀ t y, χ t y ≠ 0 → c ≤ ‖σ t y‖) :
    ∃ C ρ₀ : ℝ, ∀ (s ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair), s = 1 ∨ s = -1 → ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ t y, χ t y ≠ 0 →
        ‖A t y - (vortexForm he u v g ρ P σ t y + strengthForm e v μ t y)‖ ≤ 1 ∧
          ‖φ t y - √(μ t y) • vortexSpinor κ g ρ σ B t y‖ ≤ 1) → IsTestField Set.univ U →
        ρ * pathMean e (fun t y => χ t y • U t y) ≤
          C * (pathMean e U + pathMean e (pathHessian he u s A φ U)) := by
  obtain ⟨L, hL⟩ := exists_le_norm_of_strength hu hu0 hv hv1 hσ hg hκ hμ hm hμm hc
  obtain ⟨C, ρ₀, h⟩ := exists_pathMean_smul_le_of_le_norm (he := he) hu hu0 (max K L)
  refine ⟨C, max (max 1 L) ρ₀, fun s ρ A φ U hs hρ hA hφ hd hU => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρL⟩, hρ₀⟩ := hρ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  obtain ⟨hA', hφ'⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0
    (contMDiff_direction he u hu hu0) (fun y => dotProduct_direction_self he u (hu0 y)) hv.contMDiff
    hv1 hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  refine h s ρ (fun t y => vortexForm he u v g ρ P σ t y + strengthForm e v μ t y)
    (fun t y => √(μ t y) • vortexSpinor κ g ρ σ B t y) A φ χ U hs hρ₀
    (hA'.add (hasBoundedDerivs_strengthForm (he := he) hv hμ hm hμm).contMDiff)
    ((hμ.comp_of_pos (he := he) hm hμm (F := Real.sqrt) (contDiffOn_id.sqrt
      fun x hx => (Set.mem_Ioi.1 hx).ne')).contMDiff.smul hφ') hA hφ hχ
    (fun t y => ⟨(hχK t y).1.trans (le_max_left _ _), fun i => ((hχK t y).2 i).trans
      (le_max_left _ _)⟩) (fun t y h0 => ?_) hU
  obtain ⟨h1, h2⟩ := hL ρ hρL t y (hχσ t y h0)
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)),
    fun i => (h2 i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hρ0.le), hd t y h0⟩

/-- **Where the normal section is large**, the linearised equations bound variations with the factor
`ρ⁻¹`, for a perturbation of any length. -/
theorem IsNormalSection.exists_pathMean_smul_le_of_strength {c : ℝ} (hc : 0 < c) {χ : ℝ → Y → ℝ}
    (hχ : HasBoundedDerivs e χ) (hχσ : ∀ t y, χ t y ≠ 0 → c ≤ ‖σ t y‖) :
    ∃ C ρ₀ : ℝ, ∀ (s ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair), s = 1 ∨ s = -1 → ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ t y, χ t y ≠ 0 →
        ‖A t y - (vortexForm he u v g ρ P σ t y + strengthForm e v μ t y)‖ ≤ 1 ∧
          ‖φ t y - √(μ t y) • vortexSpinor κ g ρ σ B t y‖ ≤ 1) → IsTestField Set.univ U →
        ρ * pathMean e (fun t y => χ t y • U t y) ≤
          C * (pathMean e U + pathMean e (pathHessian he u s A φ U)) := by
  obtain ⟨M, hM⟩ := hχ.exists_norm_le []
  choose D hD using fun i => hχ.exists_norm_le [i]
  exact exists_pathMean_smul_le_of_abs_le hu hu0 hv hv1 hσ hg hκ hμ hm hμm hc hχ.contMDiff
    (K := |M| + ∑ i, |D i|) (fun t y => ⟨(hM t y).trans ((le_abs_self M).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))), fun i =>
        (hD i t y).trans ((le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |D i|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
            (le_add_of_nonneg_left (abs_nonneg M))))⟩) hχσ

end Strength

/-- **Where the normal section is large**, the linearised equations bound variations with the factor
`ρ⁻¹`. -/
theorem IsNormalSection.exists_pathMean_smul_le
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {c K : ℝ} {χ : ℝ → Y → ℝ} (hg : IsProfile κ g) (hκ : 0 < κ)
    (hc : 0 < c) (hσ : IsNormalSection he u v Ω σ P B)
    (hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ p.1 p.2)
    (hχK : ∀ t y, |χ t y| ≤ K ∧ ∀ i, |pathDeriv e χ t y (unit i)| ≤ K)
    (hχσ : ∀ t y, χ t y ≠ 0 → c ≤ ‖σ t y‖) :
    ∃ C ρ₀ : ℝ, ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ t y, χ t y ≠ 0 → ‖A t y - vortexForm he u v g ρ P σ t y‖ ≤ 1 ∧
        ‖φ t y - vortexSpinor κ g ρ σ B t y‖ ≤ 1) → IsTestField Set.univ U →
        ρ * pathMean e (fun t y => χ t y • U t y) ≤
          C * (pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) := by
  have h1 (t : ℝ) (y : Y) : strengthForm e v (fun _ _ => 1) t y = 0 := by
    simp [strengthForm, pathGradient, pathDeriv_const]
  obtain ⟨C, ρ₀, h2⟩ := exists_pathMean_smul_le_of_abs_le hu hu0 ⟨hv, hvl⟩ hv1 hσ hg hκ
    (hasBoundedDerivs_const (he := he) contMDiff_const) one_pos (μ := fun _ _ => 1)
    (fun _ _ => le_rfl) hc hχ hχK hχσ
  simp only [h1, add_zero, Real.sqrt_one, one_smul] at h2
  exact ⟨C, ρ₀, fun ρ A φ U => h2 (-1) ρ A φ U (.inr rfl)⟩

end SeibergWitten.VortexSurface
