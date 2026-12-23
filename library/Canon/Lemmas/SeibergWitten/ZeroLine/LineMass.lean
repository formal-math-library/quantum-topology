/-
The spinor near a zero of the perturbation bounds the mass of functions.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatInverse
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDerivs
import Canon.Lemmas.SeibergWitten.VortexSurface.ScaleMass
import Canon.Lemmas.SeibergWitten.ZeroLine.MassiveBound
import Canon.Lemmas.SeibergWitten.ZeroLine.Region
import Canon.Lemmas.SeibergWitten.ZeroLine.VacuumPair

/-!
# The mass of functions near a line of zeros

Near a zero of the perturbation the spinor is comparable with the root of the perturbation, except
close to the line where its part `α` vanishes. So functions are not concentrated where the spinor is
small.

## Main results

* `SeibergWitten.ZeroLine.exists_fieldSize_le_add`: a lower bound for the solutions on the planes.
* `SeibergWitten.ZeroLine.IsNearSlices.norm_sections_le`: spinors near these solutions.
* `SeibergWitten.ZeroLine.exists_pathMean_mul_sq_le_of_isNearSlices`: the mass of functions.
-/

open Complex Function Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.ZeroLine

/-- **The spinor is large** far from the zeros of its part `α`. -/
theorem exists_fieldSize_le_add {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧
    ∀ {c : ℝ} {m : ℂ} {g : ℂ → ℝ}, m ≠ 0 → IsPotential κ c m g → ∀ z,
      δ ≤ ‖z‖ * √(fieldSize c m z) →
        fieldSize c m z ≤ C * (‖profileSection g z‖ ^ 2 + ‖betaSection m g z‖ ^ 2) := by
  obtain ⟨C, hC, h1⟩ := exists_fieldSize_le hκ 1
  obtain ⟨L, hL⟩ : ∃ L, L = 4 * (8 / (κ * δ ^ 2) + 1) := ⟨_, rfl⟩
  have hL0 : 0 < L := hL ▸ by positivity
  refine ⟨C + L, by positivity, fun {c m g} hm hg z hz => ?_⟩
  have hα := sq_nonneg ‖profileSection g z‖
  have hβ := sq_nonneg ‖betaSection m g z‖
  rcases le_or_gt c (1 * (‖m‖ * ‖z‖ + ‖m‖ ^ (2 / 3 : ℝ))) with h2 | h2
  · have h3 := mul_nonneg hC.le hα
    have h4 := mul_nonneg hL0.le (add_nonneg hα hβ)
    linarith [h1 hm hg z h2]
  · have h3 : 0 ≤ ‖m‖ * ‖z‖ + ‖m‖ ^ (2 / 3 : ℝ) := by positivity
    have hc : 0 < c := by linarith
    have h4 : fieldSize c m z ≤ 2 * c := by
      rw [fieldSize, abs_of_pos hc]
      linarith
    have h5 : δ ^ 2 ≤ ‖z‖ ^ 2 * (2 * c) := by
      refine (pow_le_pow_left₀ hδ.le hz 2).trans ?_
      rw [mul_pow, Real.sq_sqrt (by unfold fieldSize; positivity)]
      exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    have hz0 : 0 < ‖z‖ ^ 2 := by
      by_contra h6
      rw [le_antisymm (not_lt.1 h6) (sq_nonneg _), zero_mul] at h5
      exact h5.not_gt (by positivity)
    have h6 := hg.le_exp hκ hm hc z
    have h7 : 4 / (κ * c) + ‖z‖ ^ 2 ≤ L / 4 * ‖z‖ ^ 2 := by
      have h8 : 4 / (κ * c) ≤ 8 / (κ * δ ^ 2) * ‖z‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h9 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 4 * κ)
        linarith
      rw [hL]
      linarith
    have h8 : fieldSize c m z ≤ L * ‖profileSection g z‖ ^ 2 := by
      rw [(norm_sections_sq m g z).1]
      refine h4.trans ?_
      have h9 : c / (2 * (L / 4 * ‖z‖ ^ 2)) ≤ Real.exp (2 * g z) := le_trans
        (div_le_div₀ (hc.le.trans (le_growth c m z)) (le_growth c m z) (by positivity)
          (mul_le_mul_of_nonneg_left h7 zero_le_two)) h6
      rw [div_le_iff₀ (by positivity)] at h9
      linarith
    have h9 := mul_nonneg hC.le (add_nonneg hα hβ)
    have h10 := mul_nonneg hL0.le hβ
    linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {v m : Fin 3 → ℝ}
  {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} {κ : ℝ}

/-- The size of a spinor near the solutions on the planes. -/
theorem IsNearSlices.norm_sections_le
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {n : Fin 3 → ℝ} {w : ℍ[ℝ]} {ε : ℝ} {μ : ℂ} {c : ℝ → ℝ}
    {g : ℝ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} (h : IsNearSlices he u v m n w D f κ ε μ c g A φ)
    (hε : 4 * ε ≤ √(2 * κ)) (t : ℝ) {p : ℝ × ℂ} (hp : p ∈ D) :
    √(2 * κ) * ‖profileSection (g p.1) p.2‖ ≤ 2 * ‖φ t (f p)‖ ∧
      √(2 * κ) * ‖betaSection μ (g p.1) p.2‖ ≤ 2 * ‖φ t (f p)‖ := by
  obtain ⟨x, y, h1, h2, h3⟩ := h.exists_pair t p hp
  obtain ⟨α, hα⟩ : ∃ α, α = profileSection (g p.1) p.2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = betaSection μ (g p.1) p.2 := ⟨_, rfl⟩
  rw [← hα, ← hβ] at h2 ⊢
  rw [← hβ] at h3
  have h4 : φ t (f p) = partsSpinor m n w (x 1) (y 1) := by
    have h5 := congrArg WithLp.snd h1
    simpa [flatPair, partsSpinor] using h5
  have h5 := norm_partsSpinor_sq h.isFlatFrame (x 1) (y 1)
  rw [← h4] at h5
  have h6 : ‖x 1‖ ≤ ‖φ t (f p)‖ := le_of_sq_le_sq (by linarith [sq_nonneg ‖y 1‖]) (norm_nonneg _)
  have h7 : ‖y 1‖ ≤ ‖φ t (f p)‖ := le_of_sq_le_sq (by linarith [sq_nonneg ‖x 1‖]) (norm_nonneg _)
  have h8 : ‖x 1 - √(2 * κ) * α‖ ≤ ε * ‖β‖ := (PiLp.norm_apply_le _ 1).trans h2
  have h9 : ‖y 1 - √(2 * κ) * β‖ ≤ ε * ‖β‖ := (PiLp.norm_apply_le _ 1).trans h3
  have h10 (z : ℂ) : ‖√(2 * κ) * z‖ = √(2 * κ) * ‖z‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h11 := norm_le_norm_add_norm_sub (x 1) (√(2 * κ) * α)
  have h12 := norm_le_norm_add_norm_sub (y 1) (√(2 * κ) * β)
  have h13 := mul_le_mul_of_nonneg_right hε (norm_nonneg β)
  have h14 := norm_nonneg (φ t (f p))
  rw [h10] at h11 h12
  exact ⟨by linarith, by linarith⟩

variable [T2Space Y] [CompactSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

/-- The coordinate across the line, cut off outside of a closed set. -/
private theorem exists_eq_snd (hf : IsFlatRegion e v m D f) (hi : InjOn f D) {S : Set Y}
    (hS : IsClosed S) (hSD : S ⊆ f '' D) : ∃ σ : Y → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ σ ∧
      ∀ p ∈ D, f p ∈ S → ∀ᶠ q in 𝓝 p, σ (f q) = q.2 := by
  have hD := hf.isOpen_image he hf.isOpen subset_rfl
  obtain ⟨η, hη0, hη1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    hD.isClosed_compl hS (disjoint_left.2 fun y hy hyS => hy (hSD hyS))
  refine ⟨fun y => η y • (invFunOn f D y).2, fun y => ?_, fun p hp hpS => ?_⟩
  · by_cases hy : y ∈ f '' D
    · obtain ⟨p, hp, rfl⟩ := hy
      exact (η.contMDiff _).smul (ContDiffAt.comp_contMDiffAt (g := Prod.snd) contDiffAt_snd
        (hf.contMDiffAt_invFunOn he hi hp))
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hη0.filter_mono (nhds_le_nhdsSet (mem_compl hy))] with z hz
      rw [hz, zero_smul]
  · filter_upwards [(hf.contMDiffAt hp).continuousAt.eventually
      (hη1.filter_mono (nhds_le_nhdsSet hpS)), hf.isOpen.mem_nhds hp] with q hq hqD
    rw [hq, one_smul, hi.leftInvOn_invFunOn hqD]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **Functions are not concentrated near a zero** of the perturbation. -/
theorem exists_pathMean_mul_sq_le_of_isNearSlices (hf : IsFlatRegion e v m D f) (hi : InjOn f D)
    {S : Set Y} (hS : IsClosed S) (hSD : S ⊆ f '' D) (hκ : 0 < κ) (K : ℝ) : ∃ C : ℝ,
    ∀ {u : (y : Y) → TangentSpace (𝓡 3) y} {n : Fin 3 → ℝ} {w : ℍ[ℝ]} {ε : ℝ} {μ : ℂ} {c : ℝ → ℝ}
      {g : ℝ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {Λ : ℝ → Y → ℝ}, 4 * ε ≤ √(2 * κ) →
      IsNearSlices he u v m n w D f κ ε μ c g A φ → Continuous (fun p : ℝ × Y => φ p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => Λ p.1 p.2) →
      (∀ t y, C ≤ Λ t y ∧ ∀ i, |VortexSurface.pathDeriv e Λ t y (unit i)| ≤ K * Λ t y ^ 2) →
      (∀ t, ∀ p ∈ D, Λ t (f p) ≤ K * √(fieldSize (c p.1) μ p.2)) →
      ∀ b : ℝ → Y → ℝ, IsTestField {q | q.2 ∈ S} b → pathMean e (fun t y => Λ t y * b t y) ^ 2 ≤
        C * ((∑ i, pathMean e (fun t y => VortexSurface.pathDeriv e b t y (unit i)) ^ 2) +
          pathMean e (fun t y => ‖φ t y‖ * b t y) ^ 2) := by
  obtain ⟨σ, hσ, hσS⟩ := exists_eq_snd he hf hi hS hSD
  choose B hB using exists_norm_pathDerivs_const_le he hσ
  obtain ⟨K₁, hK₁⟩ := Finite.exists_le fun i : Fin 4 => B [i]
  obtain ⟨K₂, hK₂⟩ := Finite.exists_le fun i : Fin 4 => B [i, i]
  obtain ⟨L, hL⟩ := Finset.exists_le ({1, K, K₁, K₂} : Finset ℝ)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hL
  obtain ⟨hL1, hL2, hL3, hL4⟩ := hL
  obtain ⟨ε₁, hε₁, h1⟩ := exists_pathMean_mul_sq_le_of_zeros he ℂ hL1
  have hL0 : 0 < L := by linarith
  obtain ⟨C₁, hC₁, h2⟩ := exists_fieldSize_le_add hκ (div_pos hε₁ hL0)
  obtain ⟨C, h3⟩ := h1 (L * √(C₁ * (4 / κ)))
  refine ⟨max 1 C, fun {u n w ε μ c g A φ Λ} hε h hφ hΛ hΛ1 hΛ2 b hb => ?_⟩
  refine (h3 _ Λ (fun t y => ‖φ t y‖) (fun _ => σ) hΛ (hσ.comp contMDiff_snd) (fun t y hy => ?_) b
    hb).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨p, hp, rfl⟩ := hSD hy
  obtain ⟨h4, h5⟩ := max_le_iff.1 (hΛ1 t (f p)).1
  have h6 := hσS p hp hy
  refine ⟨hφ.norm.continuousAt, h5, fun i => ⟨((hΛ1 t _).2 i).trans (by gcongr),
    (hB [i] t _).trans ((hK₁ i).trans hL3), (hB [i, i] t _).trans ((hK₂ i).trans (hL4.trans
      (le_mul_of_one_le_right hL0.le h4)))⟩, fun _ => ?_, fun h7 => ?_⟩
  · have h7 (k : Fin 3) : ‖frameDeriv e k σ (f p)‖ ^ 2 = 1 - v k * v k := by
      have h8 := hf.sum_mul_eq k k
      rw [if_pos rfl] at h8
      rw [hf.frameDeriv_apply hp ((hσ _).mdifferentiableAt (by simp)),
        Filter.EventuallyEq.fderiv_eq h6, fderiv_snd]
      change ‖(⟨m k, (v ⨯₃ m) k⟩ : ℂ)‖ ^ 2 = _
      rw [Complex.sq_norm, Complex.normSq_mk]
      linarith
    have h8 := hf.dotProduct_line
    simp only [dotProduct, Fin.sum_univ_three] at h8
    simp only [Fin.sum_univ_succ, pathDeriv_unit_zero, pathDeriv_unit_succ, h7]
    simp
    nlinarith
  · rw [h6.self_of_nhds] at h7
    rw [abs_norm]
    set s := √(fieldSize (c p.1) μ p.2)
    have h8 : Λ t (f p) ≤ L * s := (hΛ2 t p hp).trans (by gcongr)
    have h9 : ε₁ / L ≤ ‖p.2‖ * s := by
      rw [div_le_iff₀ hL0]
      refine h7.trans ((mul_le_mul_of_nonneg_right h8 (norm_nonneg _)).trans_eq (by ring))
    have h10 := h2 h.rate_ne_zero (h.isPotential p.1) p.2 h9
    obtain ⟨h11, h12⟩ := h.norm_sections_le hε t hp
    rw [mul_assoc]
    refine h8.trans (mul_le_mul_of_nonneg_left ?_ hL0.le)
    rw [← Real.sqrt_sq (norm_nonneg (φ t (f p))), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt (h10.trans ?_)
    have h13 := pow_le_pow_left₀ (by positivity) h11 2
    have h14 := pow_le_pow_left₀ (by positivity) h12 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h13 h14
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₁.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
    linarith

end SeibergWitten.ZeroLine
