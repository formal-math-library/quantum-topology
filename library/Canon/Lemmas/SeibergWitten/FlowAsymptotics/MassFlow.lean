/-
The spectral flow from a bounded term to a term with a large mass on a closed three-manifold.
-/
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.MassCount
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Pieces

/-!
# The flow to an operator with a large mass

The spectral flow of operators of Dirac type on a closed three-manifold from a bounded term to a
large mass is bounded.  If the last term is only close to a mass, then the square of the difference
bounds the flow.

## Main result

* `SeibergWitten.FlowAsymptotics.exists_abs_boundedFlow_le_integral`
-/

open Set MeasureTheory Manifold Module AffineMap
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace
open FarTopology.InstantonClosed SpectralFlow SpectralFlow.CompactResolvent

noncomputable section

namespace SeibergWitten.FlowAsymptotics

/-- The flow along a line on which the small eigenvalues are few, with real bounds. -/
theorem abs_boundedFlow_le_mul_real {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace X] [CompleteSpace 𝓗]
    {j T : X →L[ℝ] 𝓗} (hT : CompactResolvent j T) {K K' : 𝓗 →L[ℝ] 𝓗}
    (hK : K ∈ symmOps 𝓗) (hK' : K' ∈ symmOps 𝓗) {m c N : ℝ} (hm : 0 < m)
    (h : ∀ t ∈ Icc (0 : ℝ) 1,
      (eigenCount (toPMap j (perturbed j T (lineMap K K' t))) (Icc (-m) m) : ℝ) ≤ N)
    (hc : ∀ v, ‖K' v - K v‖ ≤ c * m * ‖v‖) : |(boundedFlow j T K K' : ℝ)| ≤ ⌈c⌉₊ * N := by
  have hN : 0 ≤ N := (Nat.cast_nonneg _).trans (h 0 ⟨le_rfl, zero_le_one⟩)
  have h1 := abs_boundedFlow_le_mul hT hK hK' hm (k := ⌈c⌉₊) (N := ⌊N⌋₊)
    (fun t ht => Nat.le_floor (h t ht)) fun v => (hc v).trans (by gcongr; exact Nat.le_ceil c)
  calc |(boundedFlow j T K K' : ℝ)| ≤ ⌈c⌉₊ * ⌊N⌋₊ := by exact_mod_cast h1
    _ ≤ ⌈c⌉₊ * N := mul_le_mul_of_nonneg_left (Nat.floor_le hN) (Nat.cast_nonneg _)

section Mass

variable {X F : Type*} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {B : F →L[ℝ] F} {S S' : Lp F 2 ν →L[ℝ] Lp F 2 ν} {μ μ' : ℝ} {ρ : X → ℝ}
  {v : Lp F 2 ν} (h : ∀ᵐ y ∂ν, ‖(S v : X → F) y - μ • B (v y)‖ ≤ ρ y * ‖v y‖)
  (h' : ∀ᵐ y ∂ν, ‖(S' v : X → F) y - μ' • B (v y)‖ ≤ ρ y * ‖v y‖)
include h h'

/-- The terms close to a mass are convex. -/
private theorem ae_norm_lineMap_sub_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ y ∂ν, ‖(lineMap S S' t v : X → F) y - lineMap μ μ' t • B (v y)‖ ≤ ρ y * ‖v y‖ := by
  filter_upwards [h, h', Lp.coeFn_add ((1 - t) • S v) (t • S' v),
    Lp.coeFn_smul (1 - t) (S v), Lp.coeFn_smul t (S' v)] with y h1 h2 h3 h4 h5
  have h6 : (lineMap S S' t v : X → F) y - lineMap μ μ' t • B (v y) =
      (1 - t) • ((S v : X → F) y - μ • B (v y)) + t • ((S' v : X → F) y - μ' • B (v y)) := by
    rw [lineMap_apply_module, lineMap_apply_module, _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    module
  rw [h6]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith [ht.2] : 0 ≤ 1 - t),
    mul_le_mul_of_nonneg_left h2 ht.1]

/-- Terms close to masses are close to each other. -/
private theorem norm_sub_le_of_ae (hB1 : ∀ v, ‖B v‖ = ‖v‖) {c r : ℝ} (hρ : ∀ y, ρ y ≤ c)
    (hμ : |μ' - μ| ≤ r) : ‖S' v - S v‖ ≤ (2 * c + r) * ‖v‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [h, h', Lp.coeFn_sub (S' v) (S v)] with y h1 h2 h3
  have h6 : (S' v : X → F) y - (S v : X → F) y = ((S' v : X → F) y - μ' • B (v y)) -
      ((S v : X → F) y - μ • B (v y)) + (μ' - μ) • B (v y) := by module
  have h8 := mul_le_mul_of_nonneg_right (hρ y) (norm_nonneg (v y))
  have h9 := mul_le_mul_of_nonneg_right hμ (norm_nonneg (v y))
  rw [h3, Pi.sub_apply, h6]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_smul _ _).le).trans ?_)
  rw [hB1, Real.norm_eq_abs]
  linarith

end Mass

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {σ : Fin 3 → F →L[ℝ] F} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The number of small eigenvalues of a term close to a constant mass. -/
private theorem exists_eigenCount_le_integral_sq (hσ : IsCliffordSystem σ) {B : F →L[ℝ] F}
    (hB : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫) (hB' : ∀ k v, B (σ k v) = -σ k (B v))
    (hB1 : ∀ v, ‖B v‖ = ‖v‖) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (K : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ), IsComparable he he' K →
      ∀ m μ r, C ≤ m → m ≤ μ → μ ≤ r → ∀ ρ : Y → ℝ, Continuous ρ → (∀ y, 0 ≤ ρ y ∧ ρ y ≤ K * r) →
        ∀ S ∈ symmOps (Lp F 2 (frameVolume e')),
          (∀ v, ∀ᵐ y ∂frameVolume e', ‖(S v : Y → F) y - μ • B (v y)‖ ≤ ρ y * ‖v y‖) →
          (eigenCount (toPMap (SeibergWitten.jetValue he' F) (perturbed
            (SeibergWitten.jetValue he' F) (diracL he' σ _ isFrameChange_one) S))
              (Icc (-(m / 4)) (m / 4)) : ℝ) ≤
                C * (r ^ 3 * ∫ y, (ρ y / m) ^ 2 ∂frameVolume e') := by
  obtain ⟨C₀, hC₀⟩ := exists_isCellCover he K
  obtain ⟨C₁, hC₁⟩ := exists_eigenCount_le_integral (Y := Y) hσ hB hB' hB1 C₀ K
  refine ⟨max 1 C₁, le_max_left _ _, fun {e'} he' hh m μ r hm hμ hμr ρ hρ hρ0 S hS hSρ => ?_⟩
  have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
  have h1 := hC₁ he' (hC₀ he' hh) (fun y i j k => hh.structureFunction_le y i j k) m
    ((le_max_right _ _).trans hm) r (fun _ => μ) contMDiff_const (fun _ => ⟨hμ, hμr⟩)
    (fun k y => by
      rw [frameDeriv_fun_const, abs_zero]
      positivity) (fun _ => 0) contMDiff_const (fun _ => le_rfl)
    (fun k y => by
      rw [frameDeriv_fun_const, abs_zero]
      exact (hρ0 y).1.trans (hρ0 y).2) (fun y => (ρ y / m) ^ 2) ((hρ.div_const _).pow 2)
    (fun y => sq_nonneg _) S hS fun v => by
      filter_upwards [hSρ v] with y hy
      refine ⟨hy.trans (mul_le_mul_of_nonneg_right (hρ0 y).2 (norm_nonneg _)), fun _ => ?_⟩
      refine (pow_le_pow_left₀ (norm_nonneg _) hy 2).trans ?_
      rw [mul_pow, ← mul_pow μ]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hρ0 y).1 ?_ 2) (sq_nonneg _)
      rw [← mul_div_assoc, le_div_iff₀ (by linarith), mul_comm]
      exact mul_le_mul_of_nonneg_right hμ (hρ0 y).1
  simp only [zero_add] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (pow_nonneg ?_ 3)
    (integral_nonneg fun y => sq_nonneg _)))
  linarith

/-- The flow between terms close to constant masses. -/
private theorem exists_abs_boundedFlow_le_integral_sq (hσ : IsCliffordSystem σ) {B : F →L[ℝ] F}
    (hB : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫) (hB' : ∀ k v, B (σ k v) = -σ k (B v))
    (hB1 : ∀ v, ‖B v‖ = ‖v‖) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (K : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ), IsComparable he he' K →
      ∀ m r, C ≤ m → ∀ ρ : Y → ℝ, Continuous ρ → (∀ y, 0 ≤ ρ y ∧ ρ y ≤ K * r) →
        ∀ μ ∈ Icc m r, ∀ μ' ∈ Icc m r, ∀ S ∈ symmOps (Lp F 2 (frameVolume e')),
          ∀ S' ∈ symmOps (Lp F 2 (frameVolume e')),
          (∀ v, ∀ᵐ y ∂frameVolume e', ‖(S v : Y → F) y - μ • B (v y)‖ ≤ ρ y * ‖v y‖) →
          (∀ v, ∀ᵐ y ∂frameVolume e', ‖(S' v : Y → F) y - μ' • B (v y)‖ ≤ ρ y * ‖v y‖) →
          |(boundedFlow (SeibergWitten.jetValue he' F)
            (diracL he' σ _ isFrameChange_one) S S' : ℝ)| ≤
            ⌈C * (r / m)⌉₊ * (C * (r ^ 3 * ∫ y, (ρ y / m) ^ 2 ∂frameVolume e')) := by
  obtain ⟨C, hC1, hC⟩ := exists_eigenCount_le_integral_sq (Y := Y) hσ hB hB' hB1 he K
  refine ⟨max C (4 * (2 * K + 1)), hC1.trans (le_max_left _ _), fun {e'} he' hh m r hm ρ hρ hρ0 μ hμ
    μ' hμ' S hS S' hS' h h' => ?_⟩
  have := completeSpace_frameSobolevJets (V := F) he'
  have hCm : C ≤ m := (le_max_left _ _).trans hm
  have hm0 : 0 < m := by linarith
  have hr0 : 0 < r := hm0.trans_le (hμ.1.trans hμ.2)
  have hI : 0 ≤ r ^ 3 * ∫ y, (ρ y / m) ^ 2 ∂frameVolume e' :=
    mul_nonneg (pow_nonneg hr0.le 3) (integral_nonneg fun y => sq_nonneg _)
  have h10 : 4 * (2 * K + 1) * (r / m) * (m / 4) = 2 * (K * r) + r := by
    field_simp
  refine (abs_boundedFlow_le_mul_real (compactResolvent_diracL hσ he' isFrameChange_one) hS hS'
    (m := m / 4) (by positivity) (c := 4 * (2 * K + 1) * (r / m)) (fun t ht => ?_)
      fun v => ?_).trans ?_ (b := ⌈4 * (2 * K + 1) * (r / m)⌉₊ *
        (C * (r ^ 3 * ∫ y, (ρ y / m) ^ 2 ∂frameVolume e')))
  · have h1 := (convex_Icc m r).lineMap_mem hμ hμ' ht
    refine hC he' hh m _ r hCm h1.1 h1.2 ρ hρ hρ0 _ ?_ fun v =>
      ae_norm_lineMap_sub_le (h v) (h' v) ht
    rw [lineMap_apply_module]
    exact add_mem_symmOps (smul_mem_symmOps hS _) (smul_mem_symmOps hS' _)
  · rw [h10]
    exact norm_sub_le_of_ae (h v) (h' v) hB1 (fun y => (hρ0 y).2)
      (abs_sub_le_iff.2 ⟨by linarith [hμ.1, hμ'.2], by linarith [hμ.2, hμ'.1]⟩)
  · refine mul_le_mul (Nat.cast_le.2 (Nat.ceil_mono ?_)) (mul_le_mul_of_nonneg_right
      (le_max_left _ _) hI) (mul_nonneg (by linarith) hI) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

omit [T2Space Y] in
/-- A constant mass as a bounded operator. -/
theorem exists_mass {B : F →L[ℝ] F} (hB : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (r : ℝ) :
    ∃ T ∈ symmOps (Lp F 2 (frameVolume e)),
      ∀ v, ∀ᵐ y ∂frameVolume e, (T v : Y → F) y = r • B (v y) := by
  have := isFiniteMeasure_frameVolume he
  have := secondCountableTopology_of_compact he
  have h (v) := coeFn_fieldOp (frameVolume e) (.const Y (r • B)) v
  refine ⟨fieldOp (frameVolume e) (.const Y (r • B)), fun v w => ?_, h⟩
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h v, h w] with y h1 h2
  rw [h1, h2]
  simp [real_inner_smul_left, real_inner_smul_right, hB]

/-- The flow from a bounded term to a constant mass. -/
private theorem exists_abs_boundedFlow_mass_le (hσ : IsCliffordSystem σ) {B : F →L[ℝ] F}
    (hB : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫) (hB' : ∀ k v, B (σ k v) = -σ k (B v))
    (hB1 : ∀ v, ‖B v‖ = ‖v‖) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (K : ℝ) :
    ∃ C : ℝ, ∀ {e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ), IsComparable he he' K →
      ∀ r ≥ C, ∀ Z ∈ symmOps (Lp F 2 (frameVolume e')),
        (∀ v, ∀ᵐ y ∂frameVolume e', ‖(Z v : Y → F) y‖ ≤ K * ‖v y‖) →
        ∀ S ∈ symmOps (Lp F 2 (frameVolume e')),
          (∀ v, ∀ᵐ y ∂frameVolume e', (S v : Y → F) y = r • B (v y)) →
          |(boundedFlow (SeibergWitten.jetValue he' F)
            (diracL he' σ _ isFrameChange_one) Z S : ℝ)| ≤ C := by
  set L := |K| + 1
  have hL : 1 ≤ L := le_add_of_nonneg_left (abs_nonneg K)
  have hKL : K ≤ L := (le_abs_self K).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨C, hC1, hC⟩ := exists_abs_boundedFlow_le_integral_sq (Y := Y) hσ hB hB' hB1 he L
  have hC0 : 0 < C := by linarith
  set V := (Fintype.card (Fin 3)).factorial • L ^ Fintype.card (Fin 3) * (frameVolume e).real univ
  have hV : 0 ≤ V := by positivity
  set A := ⌈C * (C / C)⌉₊ * (C * (C ^ 3 * (V * L ^ 2)))
  have hA : 0 ≤ A := by positivity
  refine ⟨A + C, fun {e'} he' hh r hr Z hZ hZ1 S hS hS1 => ?_⟩
  have := isFiniteMeasure_frameVolume he
  have := isFiniteMeasure_frameVolume he'
  have := completeSpace_frameSobolevJets (V := F) he'
  have hcr := compactResolvent_diracL hσ he' (isFrameChange_one (I := 𝓡 3) (M := Y))
  have hh' := hh.mono hKL
  have hCr : C ≤ r := by linarith
  obtain ⟨T, hT, hT1⟩ := exists_mass hB he' C
  have h1 := hC he' hh' C C le_rfl (fun _ => L * C) continuous_const (fun _ => ⟨by positivity,
    le_rfl⟩) C ⟨le_rfl, le_rfl⟩ C ⟨le_rfl, le_rfl⟩ Z hZ T hT
    (fun v => by
      filter_upwards [hZ1 v] with y h1
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, hB1, Real.norm_of_nonneg hC0.le]
      have h2 : K + C ≤ L * C := by nlinarith [abs_nonneg K, le_abs_self K]
      linarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (v y))])
    fun v => by
      filter_upwards [hT1 v] with y h1
      rw [h1, sub_self, norm_zero]
      positivity
  have h2 := hC he' hh' C r le_rfl (fun _ => 0) continuous_const
    (fun _ => ⟨le_rfl, mul_nonneg (by linarith) (by linarith)⟩)
    C ⟨le_rfl, hCr⟩ r ⟨hCr, le_rfl⟩ T hT S hS
    (fun v => (hT1 v).mono fun y h1 => by simp [h1])
    fun v => (hS1 v).mono fun y h1 => by simp [h1]
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero,
    mul_zero] at h2
  have h3 : (frameVolume e').real univ ≤ V :=
    frameVolume_real_univ_le he' he (by linarith) hh'.matrix_symm_le
  have h4 : ∫ _ : Y, (L * C / C) ^ 2 ∂frameVolume e' ≤ V * L ^ 2 := by
    rw [integral_const, mul_div_cancel_right₀ _ hC0.ne', smul_eq_mul]
    exact mul_le_mul_of_nonneg_right h3 (sq_nonneg L)
  rw [← boundedFlow_add hcr hZ hT hS, Int.cast_add]
  refine (abs_add_le _ _).trans ?_
  have h5 := h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h4 (by positivity)) hC0.le) (Nat.cast_nonneg _))
  linarith

/-- The flow from a constant mass to a term close to it. -/
private theorem exists_abs_boundedFlow_le_mul_integral (hσ : IsCliffordSystem σ) {B : F →L[ℝ] F}
    (hB : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫) (hB' : ∀ k v, B (σ k v) = -σ k (B v))
    (hB1 : ∀ v, ‖B v‖ = ‖v‖) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ), IsComparable he he' K →
      ∀ r ≥ C, ∀ g : Y → ℝ, Continuous g → (∀ y, 0 ≤ g y ∧ g y ≤ K * r) →
        ∀ Z ∈ symmOps (Lp F 2 (frameVolume e')),
          (∀ v, ∀ᵐ y ∂frameVolume e', (Z v : Y → F) y = r • B (v y)) →
        ∀ S ∈ symmOps (Lp F 2 (frameVolume e')),
          (∀ v, ∀ᵐ y ∂frameVolume e', ‖(S v : Y → F) y - r • B (v y)‖ ≤ g y * ‖v y‖) →
        ∀ T ∈ symmOps (Lp F 2 (frameVolume e')), ‖T - S‖ ≤ K →
          |(boundedFlow (SeibergWitten.jetValue he' F)
            (diracL he' σ _ isFrameChange_one) Z T : ℝ)| ≤
              C * (r * ∫ y, g y ^ 2 ∂frameVolume e') := by
  obtain ⟨C₁, hC₁1, hC₁⟩ := exists_abs_boundedFlow_le_integral_sq (Y := Y) hσ hB hB' hB1 he K
  obtain ⟨C₂, hC₂1, hC₂⟩ := exists_eigenCount_le_integral_sq (Y := Y) hσ hB hB' hB1 he K
  refine ⟨⌈C₁⌉₊ * C₁ + C₁ + C₂ + 4 * |K|, by positivity, fun {e'} he' hh r hr g hg hg0 Z hZ hZ1 S hS
    hS1 T hT hTS => ?_⟩
  have := completeSpace_frameSobolevJets (V := F) he'
  have hcr := compactResolvent_diracL hσ he' (isFrameChange_one (I := 𝓡 3) (M := Y))
  have hA : 0 ≤ ⌈C₁⌉₊ * C₁ := by positivity
  have hr1 : C₁ ≤ r := by linarith [abs_nonneg K]
  have hr2 : C₂ ≤ r := by linarith [abs_nonneg K]
  have hr3 : K ≤ r / 4 := by linarith [le_abs_self K]
  have hr0 : 0 < r := by linarith
  have hI : r ^ 3 * ∫ y, (g y / r) ^ 2 ∂frameVolume e' = r * ∫ y, g y ^ 2 ∂frameVolume e' := by
    simp only [div_pow]
    rw [integral_div]
    field_simp
  have h2 := hC₁ he' hh r r hr1 g hg hg0 r ⟨le_rfl, le_rfl⟩ r ⟨le_rfl, le_rfl⟩ Z hZ S hS
    (fun v => (hZ1 v).mono fun y h1 => by
      rw [h1, sub_self, norm_zero]
      exact mul_nonneg (hg0 y).1 (norm_nonneg _)) hS1
  have h3 := hC₂ he' hh r r r hr2 le_rfl le_rfl g hg hg0 S hS hS1
  have h4 := abs_boundedFlow_le hcr hS hT (m := r / 4) (by positivity) fun v =>
    (T - S).le_of_opNorm_le (hTS.trans hr3) v
  rw [hI, div_self hr0.ne', mul_one] at h2
  rw [hI] at h3
  have hI0 : 0 ≤ r * ∫ y, g y ^ 2 ∂frameVolume e' :=
    mul_nonneg hr0.le (integral_nonneg fun y => sq_nonneg _)
  generalize r * ∫ y, g y ^ 2 ∂frameVolume e' = I at h2 h3 hI0 ⊢
  rw [← boundedFlow_add hcr hZ hS hT, Int.cast_add]
  refine (abs_add_le _ _).trans ((add_le_add h2 (le_trans (mod_cast h4) h3)).trans ?_)
  linarith [mul_nonneg (by positivity : 0 ≤ C₁ + 4 * |K|) hI0]

/-- **The flow from a bounded term to a term close to a large mass.** -/
theorem exists_abs_boundedFlow_le_integral (hσ : IsCliffordSystem σ) {B : F →L[ℝ] F}
    (hB : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫) (hB' : ∀ k v, B (σ k v) = -σ k (B v))
    (hB1 : ∀ v, ‖B v‖ = ‖v‖) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (K : ℝ) :
    ∃ C : ℝ, ∀ {e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ), IsComparable he he' K →
      ∀ r ≥ C, ∀ g : Y → ℝ, Continuous g → (∀ y, 0 ≤ g y ∧ g y ≤ K * r) →
        ∀ Z ∈ symmOps (Lp F 2 (frameVolume e')),
          (∀ v, ∀ᵐ y ∂frameVolume e', ‖(Z v : Y → F) y‖ ≤ K * ‖v y‖) →
        ∀ S ∈ symmOps (Lp F 2 (frameVolume e')),
          (∀ v, ∀ᵐ y ∂frameVolume e', ‖(S v : Y → F) y - r • B (v y)‖ ≤ g y * ‖v y‖) →
        ∀ T ∈ symmOps (Lp F 2 (frameVolume e')), ‖T - S‖ ≤ K →
          |(boundedFlow (SeibergWitten.jetValue he' F)
            (diracL he' σ _ isFrameChange_one) Z T : ℝ)| ≤
              C * (1 + r * ∫ y, g y ^ 2 ∂frameVolume e') := by
  obtain ⟨C, hC⟩ := exists_abs_boundedFlow_mass_le (Y := Y) hσ hB hB' hB1 he K
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_abs_boundedFlow_le_mul_integral (Y := Y) hσ hB hB' hB1 he K
  refine ⟨|C| + C₁, fun {e'} he' hh r hr g hg hg0 Z hZ hZ1 S hS hS1 T hT hTS => ?_⟩
  have := completeSpace_frameSobolevJets (V := F) he'
  obtain ⟨T₀, hT₀, hT₀1⟩ := exists_mass hB he' r
  have hr0 : 0 ≤ r := by linarith [abs_nonneg C]
  have h1 := hC he' hh r (by linarith [le_abs_self C]) Z hZ hZ1 T₀ hT₀ hT₀1
  have h2 := hC₁ he' hh r (by linarith [abs_nonneg C]) g hg hg0 T₀ hT₀ hT₀1 S hS hS1 T hT hTS
  have hI0 : 0 ≤ r * ∫ y, g y ^ 2 ∂frameVolume e' :=
    mul_nonneg hr0 (integral_nonneg fun y => sq_nonneg _)
  rw [← boundedFlow_add (compactResolvent_diracL hσ he' isFrameChange_one) hZ hT₀ hT, Int.cast_add]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  linarith [le_abs_self C, mul_nonneg (abs_nonneg C) hI0]

end SeibergWitten.FlowAsymptotics
