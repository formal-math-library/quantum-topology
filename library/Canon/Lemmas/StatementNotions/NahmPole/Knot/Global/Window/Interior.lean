/-
Windows of the conjugated linearisation round interior points.
-/
import Canon.Lemmas.Gauge.NahmPole.AdaptedAtlas
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Window.Test

/-!
# Windows round interior points

A relatively compact coordinate box of the interior is a window for every weight: all powers of
`y` are equivalent on it and the conjugated system has bounded coefficients and is of Dirac type.

## Main results

* `KapustinWitten.exists_window_interior`: such windows exist round every interior point.
-/

open Set MeasureTheory Filter Topology NahmPole
open scoped Manifold ContDiff Bundle RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {F : Fields P}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V} {ρ f : W → ℝ} {κ ν : ℝ}

/-- In a compact set of an open set above `y = 0` a system of Dirac type with continuous zero
order term has both bounds, in every weight. -/
theorem hasBounds_of_dirac {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {U B : Set Coord} (hU : IsOpen U) (hB : IsCompact B) (hBU : B ⊆ U)
    (hpos : ∀ z ∈ U, 0 < z 3) {a : Fin 4 → Coord → X →L[ℝ] X} {β : Coord → X →L[ℝ] X}
    (ha : ∀ μ, ContDiffOn ℝ ∞ (a μ) U) (hβ : ContinuousOn β U)
    {Γ : Fin 4 → Fin 4 → Coord → ℝ} (hΓ : ∀ i j, ContDiffOn ℝ ∞ (Γ i j) U)
    (haΓ : ∀ i j, ∀ z ∈ U, ∀ p q,
      ⟪a i z p, a j z q⟫ + ⟪a j z p, a i z q⟫ = 2 * Γ i j z * ⟪p, q⟫)
    (hΓpos : ∀ z ∈ U, ∀ p : Fin 4 → X, p ≠ 0 → 0 < ∑ i, ∑ j, Γ i j z * ⟪p i, p j⟫) (ν : ℝ)
    {O : Set Coord} (hO : O ⊆ B) : HasForwardBound O a β ν ∧ HasAdjointBound O a β ν := by
  have hBp : ∀ z ∈ B, 0 < z 3 := fun z hz => hpos z (hBU hz)
  constructor
  · obtain ⟨C₀, hC₀, hdir⟩ := DiracSystem.exists_sum_integral_sq_le_on
      (μ := (volume : Measure Coord)) hU hB hBU (fun i : Fin 4 => Pi.single i (1 : ℝ)) ha hΓ haΓ
      hΓpos
    obtain ⟨C₁, hC₁, h₁⟩ := integral_weight_sq_le (X := X) hB hBp (-ν) (1 - ν)
    obtain ⟨C₂, hC₂, h₂⟩ := integral_weight_sq_le (X := X) hB hBp (1 - ν) 0
    obtain ⟨C₃, hC₃, h₃⟩ := integral_weight_sq_le (X := X) hB hBp 0 (1 - ν)
    obtain ⟨Mβ, hMβ⟩ := hB.exists_bound_of_continuousOn (hβ.mono hBU)
    set Q := 2 * C₃ + (2 * Mβ ^ 2 + 1) * C₃
    refine ⟨C₁ + C₂ * (C₀ * Q), fun ψ hψ hψs hψO => ?_⟩
    have hψB : tsupport ψ ⊆ B := hψO.trans (inter_subset_left.trans hO)
    have hψ0 : ∀ z ∉ B, ψ z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => hz (hψB h)
    have hd : ∀ μ, Continuous fun z => fderiv ℝ ψ z (Pi.single μ 1) := fun μ =>
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hd0 : ∀ μ, ∀ z ∉ B, fderiv ℝ ψ z (Pi.single μ 1) = 0 := fun μ z hz => by
      simp [fderiv_of_notMem_tsupport ℝ fun h => hz (hψB h)]
    obtain ⟨hΦ, hΦ0⟩ := firstOrder_continuous hU (fun μ => (ha μ).continuousOn) hβ hψ
      (hψB.trans hBU)
    have hΦB : ∀ z ∉ B, firstOrder a β ψ z = 0 := fun z hz => hΦ0 z fun h => hz (hψB h)
    set I := ∫ z, (z 3 ^ (1 - ν) * ‖firstOrder a β ψ z‖) ^ 2
    set J := ∫ z, (z 3 ^ (1 - ν) * ‖ψ z‖) ^ 2
    have hI : 0 ≤ I := integral_nonneg fun z => sq_nonneg _
    have hJ : 0 ≤ J := integral_nonneg fun z => sq_nonneg _
    have e0 : ∀ {h : Coord → X}, (fun z : Coord => (z 3 ^ (0 : ℝ) * ‖h z‖) ^ 2) =
        fun z => ‖h z‖ ^ 2 := fun {h} => by simp
    have hI' : ∫ z, ‖firstOrder a β ψ z‖ ^ 2 ≤ C₃ * I := by
      simpa only [e0] using h₃ _ hΦ hΦB
    have hJ' : ∫ z, ‖ψ z‖ ^ 2 ≤ C₃ * J := by simpa only [e0] using h₃ _ hψ.continuous hψ0
    have i1 : Integrable fun z => ‖firstOrder a β ψ z‖ ^ 2 := by
      simpa only [e0] using integrable_weight_sq hB hBp hΦ hΦB 0
    have i2 : Integrable fun z => ‖ψ z‖ ^ 2 := by
      simpa only [e0] using integrable_weight_sq hB hBp hψ.continuous hψ0 0
    have hP : ∫ z, ‖∑ μ, a μ z (fderiv ℝ ψ z (Pi.single μ 1))‖ ^ 2 ≤
        2 * (C₃ * I) + 2 * Mβ ^ 2 * (C₃ * J) := by
      refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hI' zero_le_two)
        (mul_le_mul_of_nonneg_left hJ' (by positivity)))
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (i1.const_mul 2) (i2.const_mul (2 * Mβ ^ 2))]
      refine integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
        ((i1.const_mul _).add (i2.const_mul _)) (Eventually.of_forall fun z => ?_)
      have e : ∑ μ, a μ z (fderiv ℝ ψ z (Pi.single μ 1)) = firstOrder a β ψ z - β z (ψ z) :=
        (add_sub_cancel_right _ _).symm
      have hb : ‖β z (ψ z)‖ ≤ |Mβ| * ‖ψ z‖ := by
        by_cases hz : z ∈ B
        · exact ((β z).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right ((hMβ z hz).trans (le_abs_self _)) (norm_nonneg _))
        · simp [hψ0 z hz]
      simp only [e]
      refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add le_rfl hb)) 2).trans ?_
      nlinarith [sq_nonneg (‖firstOrder a β ψ z‖ - |Mβ| * ‖ψ z‖), sq_abs Mβ]
    have hD : ∑ μ, ∫ z, ‖fderiv ℝ ψ z (Pi.single μ 1)‖ ^ 2 ≤ C₀ * (Q * (I + J)) := by
      refine (hdir ψ (hψ.of_le (WithTop.coe_le_coe.2 le_top)) hψB).trans
        (mul_le_mul_of_nonneg_left ?_ hC₀)
      nlinarith [mul_nonneg hC₃ hI, mul_nonneg hC₃ hJ,
        mul_nonneg (mul_nonneg hC₃ hI) (sq_nonneg Mβ)]
    have hW : ∑ μ, ∫ z, (z 3 ^ (1 - ν) * ‖fderiv ℝ ψ z (Pi.single μ 1)‖) ^ 2 ≤
        C₂ * ∑ μ, ∫ z, ‖fderiv ℝ ψ z (Pi.single μ 1)‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun μ _ => by simpa only [e0] using h₂ _ (hd μ) (hd0 μ)
    have hV := h₁ ψ hψ.continuous hψ0
    nlinarith [mul_le_mul_of_nonneg_left hD hC₂, mul_nonneg hC₁ hI]
  · obtain ⟨C, hC, h⟩ := integral_weight_sq_le (X := X) hB hBp (ν - 1) ν
    refine ⟨C, fun ψ hψ hψs hψO => (h ψ hψ.continuous fun z hz => ?_).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (integral_nonneg fun z => sq_nonneg _)) hC)⟩
    exact image_eq_zero_of_notMem_tsupport fun h' => hz (hO (hψO h').1)

/-- **Windows round interior points.** -/
theorem exists_window_interior (hf : IsLogWeight ρ κ f) {x : W}
    (hx : (𝓡∂ 4).IsInteriorPoint x) :
    ∃ φ i O, IsWindow g o F f inc proj ν φ i O ∧ x ∈ φ.source ∧ coords φ x ∈ O := by
  obtain ⟨φ, i, B, hφ, hi, hint, hxφ, hB, hxB, hBd⟩ := exists_interior_box o P hx
  have hpos := domain_subset_pos hφ.1 hint
  obtain ⟨e, he⟩ := exists_isGaugedCoframe (G := G) g hφ
  have hU : domain φ ∩ {z | 0 < z 3} = domain φ := inter_eq_left.2 hpos
  have hUo : IsOpen (domain φ) := hU ▸ isOpen_domain_inter_pos φ
  have hβ : ContinuousOn (shiftedZero g F f φ i e 1 1 inc proj) (domain φ) :=
    (hU ▸ contDiffOn_shiftedZero hf.isInteriorSmooth hφ hi he).continuousOn
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn
    (((continuous_apply (A := fun _ : Fin 4 => ℝ) 3).continuousOn.mul hβ.norm).mono hBd)
  obtain ⟨hfwd, hadj⟩ := hasBounds_of_dirac hUo hB hBd (fun z hz => hpos hz)
    (fun μ => he.contDiffOn_frameSymbol (V := V) μ) hβ
    (Γ := fun μ ν z => (gram g φ z)⁻¹ μ ν) (fun μ ν => contDiffOn_gram_inv g hφ μ ν)
    (fun μ ν z hz p q => he.inner_frameSymbol_add hz μ ν p q)
    (fun z hz p hp => he.sum_gram_inv_pos hz hp) ν interior_subset
  exact ⟨φ, i, interior B, ⟨⟨hφ, hi, isOpen_interior⟩, B, hB, interior_subset,
    inter_subset_left.trans hBd, e, 1, 1, he,
    ⟨M, fun z hz _ => (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      (hM z (interior_subset hz)))⟩, hfwd, hadj⟩, hxφ, hxB⟩

end KapustinWitten

end
