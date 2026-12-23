/-
Estimates for slow and fast parts from those on a cover by regions with slow directions.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowEstimates
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowGauge
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowMono

/-!
# Covers by regions with slow directions

Suppose that a field changes slowly along planes on each set of a finite cover, up to a change of
gauge and bounded terms. If the planes fit together then there are estimates for the slow and fast
parts of variations on the whole product.

## Main definition

* `SeibergWitten.VortexSurface.IsSlowPiece`: cut-off functions with slow directions.

## Main results

* `SeibergWitten.VortexSurface.hasSlowCover_of_isSlowPiece`: such functions give a cover.
* `SeibergWitten.VortexSurface.exists_hasSlowEstimates_of_isSlowPiece`: the estimates.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The gradient of the inverse change of gauge. -/
theorem pathGradient_neg {θ : ℝ → Y → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2) (t : ℝ) (y : Y) :
    pathGradient e (fun t y => -θ t y) t y = -pathGradient e θ t y := by
  rw [pathGradient_eq_smul (f := fun t y => -θ t y) (g := θ) (c := -1) fun w => ?_, neg_one_smul]
  simpa using pathDeriv_comp (g := fun x : ℝ => -x) (hθ.mdifferentiable (by simp) _) (by fun_prop) w

variable [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Near the support of the function `χ` the field differs by at most `K` from a field that changes
slowly along planes, up to a change of gauge. Where the weight is small these planes are close to
`n`. -/
def IsSlowPiece (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v n : ℝ → Y → Fin 3 → ℝ) (K ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ])
    (χ : ℝ → Y → ℝ) : Prop :=
  ∃ (θ w : ℝ → Y → ℝ) (Ω : Set (ℝ × Y)) (m : ℝ → Y → Fin 3 → ℝ) (A' φ' : ℝ → Y → ℍ[ℝ]),
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => χ p.1 p.2) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => θ p.1 p.2) ∧
    tsupport (fun p : ℝ × Y => χ p.1 p.2) ⊆ Ω ∧
    (∀ t y j, |pathDeriv e χ t y (unit j)| ≤ K) ∧ IsSlowRegion he u v m Ω K ρ A' φ' w ∧
    ∀ t y, (t, y) ∈ Ω → ‖A t y - 2 * pathGradient e θ t y - A' t y‖ ≤ K ∧
      ‖spinorSMul (direction he u y) (exp (θ t y * I)) (φ t y) - φ' t y‖ ≤ K ∧
      ‖n t y - m t y‖ ≤ K * (|w t y| + ρ⁻¹)

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}

/-- A larger constant. -/
theorem IsSlowPiece.mono {n : ℝ → Y → Fin 3 → ℝ} {K K' ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
    {χ : ℝ → Y → ℝ} (h : IsSlowPiece he u v n K ρ A φ χ) (hK : K ≤ K') (hρ : 0 ≤ ρ) :
    IsSlowPiece he u v n K' ρ A φ χ := by
  obtain ⟨θ, w, Ω, m, A', φ', h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨θ, w, Ω, m, A', φ', h1, h2, h3, fun t y j => (h4 t y j).trans hK, h5.mono le_rfl hK hρ,
    fun t y hp => (h6 t y hp).imp hK.trans' (And.imp hK.trans' fun h => h.trans
      (mul_le_mul_of_nonneg_right hK (add_nonneg (abs_nonneg _) (inv_nonneg.2 hρ))))⟩

/-- Functions with support where the field is near a field that changes slowly. -/
theorem isSlowPiece_of_near {n m : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)} {K ρ : ℝ}
    {A φ A' φ' : ℝ → Y → ℍ[ℝ]} {χ w : ℝ → Y → ℝ} (h : IsSlowRegion he u v m Ω K ρ A' φ' w)
    (hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ p.1 p.2)
    (hχΩ : tsupport (fun p : ℝ × Y => χ p.1 p.2) ⊆ Ω)
    (hχK : ∀ t y j, |pathDeriv e χ t y (unit j)| ≤ K)
    (h' : ∀ t y, (t, y) ∈ Ω → ‖A t y - A' t y‖ ≤ K ∧ ‖φ t y - φ' t y‖ ≤ K ∧
      ‖n t y - m t y‖ ≤ K * (|w t y| + ρ⁻¹)) : IsSlowPiece he u v n K ρ A φ χ := by
  refine ⟨fun _ _ => 0, w, Ω, m, A', φ', hχ, contMDiff_const, hχΩ, hχK, h, fun t y hy => ?_⟩
  have h1 : pathGradient e (fun (_ : ℝ) (_ : Y) => (0 : ℝ)) t y = 0 := by
    rw [pathGradient_eq_smul (f := fun _ _ => 0) (g := fun _ _ => 0) (c := 0) (by
      simp [pathDeriv, frameDeriv_fun_const]), zero_smul]
  simpa [h1, spinorSMul] using h' t y hy

/-- Cut-off functions with slow directions give a cover. -/
theorem hasSlowCover_of_isSlowPiece {ι : Type*} [Fintype ι] {n : ℝ → Y → Fin 3 → ℝ} {K ρ : ℝ}
    {A φ : ℝ → Y → ℍ[ℝ]} {χ : ι → ℝ → Y → ℝ} (hι : Fintype.card ι ≤ K)
    (hχ : ∀ t y, ∑ i, χ i t y ^ 2 = 1) (h : ∀ i, IsSlowPiece he u v n K ρ A φ (χ i)) :
    HasSlowCover he u v K ρ A φ := by
  choose θ w Ω m A' φ' h using h
  have f := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i => χ (f i), fun i => θ (f i), fun i => w (f i), fun i => Ω (f i),
    fun i => m (f i), fun i => A' (f i), fun i => φ' (f i), hι, fun t y => ?_, fun i => ?_⟩
  · rw [← hχ t y]
    exact Fintype.sum_equiv f _ _ fun i => rfl
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h (f i)
    exact ⟨h1, h2, h3, h4, h5, fun t y hp => ⟨(h6 t y hp).1, (h6 t y hp).2.1⟩⟩

variable [CompactSpace Y] [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hu hu0 hv hvl hv1

/-- Estimates for one cut-off function. -/
theorem exists_hasSlowEstimates_of_piece : ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧
    ∀ (n : ℝ → Y → Fin 3 → ℝ) (K ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (χ : ℝ → Y → ℝ), 1 ≤ K → 1 ≤ ρ →
      Continuous (fun p : ℝ × Y => n p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      IsSlowPiece he u v n K ρ A φ χ →
        HasSlowEstimates he u v n (tsupport fun p : ℝ × Y => χ p.1 p.2) (C * K ^ N) ρ A φ := by
  obtain ⟨C₁, N₁, h1⟩ := IsSlowRegion.exists_hasSlowEstimates (he := he) hu hu0 hv hvl hv1
  obtain ⟨C₂, N₂, h2⟩ := HasSlowEstimates.exists_of_near (he := he) hu hu0 hv.continuous hv1
  refine ⟨(1 + |C₂|) * (1 + |C₁|) ^ N₂, (N₁ + 1) * N₂, ?_, fun n K ρ A φ χ hK hρ hn hA hφ h => ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by simp))
  obtain ⟨θ, w, Ω, m, A', φ', -, hθ, hχ, -, hm, h3⟩ := h
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  have h4 : K ≤ K ^ (N₁ + 1) := le_self_pow₀ hK N₁.succ_ne_zero
  have h5 : K ^ N₁ ≤ K ^ (N₁ + 1) := pow_le_pow_right₀ hK N₁.le_succ
  have h6 : 0 ≤ K ^ N₁ := pow_nonneg hK0 N₁
  set K' := (1 + |C₁|) * K ^ (N₁ + 1) with hK'
  have h7 : K ≤ K' := h4.trans (le_mul_of_one_le_left (h6.trans h5) (by simp))
  have h8 : C₁ * K ^ N₁ ≤ K' := mul_le_mul ((le_abs_self C₁).trans (by simp)) h5 h6 (by positivity)
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = fun t y => A t y - 2 * pathGradient e θ t y := ⟨_, rfl⟩
  obtain ⟨φ₁, hφ₁⟩ : ∃ φ₁, φ₁ = fun t y =>
    spinorSMul (direction he u y) (exp (θ t y * I)) (φ t y) := ⟨_, rfl⟩
  have hA1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A₁ p.1 p.2 := by
    rw [hA₁]
    exact hA.sub ((contDiff_const.mul contDiff_id).comp_contMDiff (contMDiff_pathGradient he hθ))
  have hφ1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ₁ p.1 p.2 := by
    have h9 : ContDiff ℝ ∞ fun t : ℝ => exp (t * I) :=
      (ofRealCLM.contDiff.mul contDiff_const).cexp
    rw [hφ₁]
    exact contDiff_spinorSMul.comp_contMDiff (((contMDiff_direction he u hu hu0).comp
      contMDiff_snd).prodMk_space ((h9.comp_contMDiff hθ).prodMk_space hφ))
  have h9 := h2 K' ρ Ω m n A' φ' A₁ φ₁ w (hK.trans h7) hρ hm.contMDiff_plane.continuous hn
    hm.contMDiff_form hm.contMDiff_spinor hA1 hφ1 hm.contMDiff_weight (fun t y hp => ?_)
    (hm.isMassiveWeight.mono le_rfl h7) ((h1 K ρ Ω m A' φ' w hK hρ hm).mono h8 hρ0)
  · have h0 {V : ℝ → Y → SpinorPair} (hV : IsTestField (tsupport fun p : ℝ × Y => χ p.1 p.2) V) :
        IsTestField Ω V := ⟨hV.1, hV.2.1, hV.2.2.trans hχ⟩
    have h10 : (fun t y => A₁ t y - 2 * pathGradient e (fun t y => -θ t y) t y) = A := by
      funext t y
      rw [hA₁, pathGradient_neg hθ]
      simp
    have h11 : (fun t y =>
        spinorSMul (direction he u y) (exp ((-θ t y : ℝ) * I)) (φ₁ t y)) = φ := by
      funext t y
      rw [hφ₁, spinorSMul_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)), ← exp_add]
      simp [spinorSMul]
    have h12 := h9.gauge (θ := fun t y => -θ t y) hu hu0 hθ.neg
    rw [h10, h11] at h12
    have h13 := h12.mono (K' := (1 + |C₂|) * (1 + |C₁|) ^ N₂ * K ^ ((N₁ + 1) * N₂)) ?_ hρ0
    · exact ⟨fun V hV => h13.pathFour_sq_le V (h0 hV), fun V hV => h13.pathFour_fast_le V (h0 hV),
        fun V hV => h13.pathMean_fast_le V (h0 hV)⟩
    · rw [hK', mul_pow, ← pow_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_abs_self C₂).trans (by simp)) (by positivity)
  · obtain ⟨h10, h11⟩ := hm.isSlowAlong.norm_le t y hp
    obtain ⟨h12, h13, h14⟩ := h3 t y hp
    have h15 := mul_le_mul_of_nonneg_right h7 hρ0
    rw [hA₁, hφ₁]
    exact ⟨h10.trans h15, h11.trans h15, h12.trans h7, h13.trans h7, h14.trans
      (mul_le_mul_of_nonneg_right h7 (add_nonneg (abs_nonneg _) (inv_nonneg.2 hρ0)))⟩

/-- **Estimates from a cover** by regions with slow directions. -/
theorem exists_hasSlowEstimates_of_isSlowPiece : ∃ (C : ℝ) (N : ℕ), ∀ {ι : Type*} [Fintype ι]
    (n : ℝ → Y → Fin 3 → ℝ) (K ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (χ : ι → ℝ → Y → ℝ), 1 ≤ K → 1 ≤ ρ →
      Continuous (fun p : ℝ × Y => n p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      Fintype.card ι ≤ K → (∀ t y, ∑ i, χ i t y ^ 2 = 1) →
      (∀ i, IsSlowPiece he u v n K ρ A φ (χ i)) →
        HasSlowEstimates he u v n Set.univ (C * K ^ N) ρ A φ := by
  obtain ⟨C, N, hC, h1⟩ := exists_hasSlowEstimates_of_piece (he := he) hu hu0 hv hvl hv1
  refine ⟨37 * (2 * C) ^ 3, 2 + (N + 1) * 3,
    fun {ι} _ n K ρ A φ χ hK hρ hn hA hφ hι hχ h => ?_⟩
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have h2 : K ≤ K ^ (N + 1) := le_self_pow₀ hK N.succ_ne_zero
  have h3 : K ^ N ≤ K ^ (N + 1) := pow_le_pow_right₀ hK N.le_succ
  set K' := 2 * C * K ^ (N + 1) with hK'
  have h4 : 2 * K ≤ K' := by nlinarith
  have h5 (i : ι) : HasSlowEstimates he u v n (tsupport fun p : ℝ × Y => χ i p.1 p.2) K' ρ A φ :=
    (h1 n K ρ A φ (χ i) hK hρ hn hA hφ (h i)).mono (by nlinarith [pow_nonneg hK0 N])
      (zero_le_one.trans hρ)
  have h6 (i : ι) (t : ℝ) (y : Y) : |χ i t y| ≤ 1 := by
    refine abs_le_one_iff_mul_self_le_one.2 ?_
    rw [← sq, ← hχ t y]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (χ i t y)) (Finset.mem_univ i)
  have hχs (i : ι) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ i p.1 p.2 := by
    obtain ⟨-, -, -, -, -, -, h7, -⟩ := h i
    exact h7
  have hχd (i : ι) (t : ℝ) (y : Y) (j : Fin 4) : |pathDeriv e (χ i) t y (unit j)| ≤ K := by
    obtain ⟨-, -, -, -, -, -, -, -, -, h7, -⟩ := h i
    exact h7 t y j
  refine (HasSlowEstimates.of_cover (he := he) hu hu0 hv.continuous hn hA hφ h5 (by linarith) hρ
    (χ := fun i t y => χ i t y ^ 2) (fun i => ⟨(contDiff_id.pow 2).comp_contMDiff (hχs i), ?_,
      fun t y j => ⟨?_, ?_⟩⟩) hχ).mono ?_ (zero_le_one.trans hρ)
  · exact Set.inter_subset_left.trans (closure_mono fun p hp => by simpa using hp)
  · rw [abs_pow]
    exact (pow_le_one₀ (abs_nonneg _) (h6 i t y)).trans (by linarith)
  · rw [pathDeriv_comp (g := fun x => x ^ 2) ((hχs i).mdifferentiable (by simp) _) (by fun_prop)]
    have h7 : fderiv ℝ (fun x : ℝ => x ^ 2) (χ i t y) (pathDeriv e (χ i) t y (unit j)) =
        2 * (χ i t y * pathDeriv e (χ i) t y (unit j)) := by
      simp
      ring
    rw [h7, abs_mul, abs_two, abs_mul]
    nlinarith [h6 i t y, hχd i t y j, abs_nonneg (χ i t y),
      abs_nonneg (pathDeriv e (χ i) t y (unit j))]
  · have h7 : (Fintype.card ι : ℝ) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hι 2
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 (by norm_num))
      (by positivity)).trans_eq ?_
    rw [hK', mul_pow, ← pow_mul, pow_add]
    ring

end SeibergWitten.VortexSurface
