/-
The estimates at approximate solutions near currents, all at once.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.StartAdjoint
import Canon.Lemmas.SeibergWitten.VortexEnd.StartSlow
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantStart
import Canon.Lemmas.SeibergWitten.VortexSurface.PieceMass
import Canon.Lemmas.SeibergWitten.VortexSurface.QuadraticTerm

/-!
# Small variations at the start

The Seiberg-Witten equations are linearised at an approximate solution near a current. If the
linearised equation of the current can be solved then there are planes for which the linearised
equations are uniformly onto and the quadratic term of small variations is small.

## Main result

* `SeibergWitten.VortexEnd.exists_hasSmallSquares_of_isStart`
-/

open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {ι : Type*} [Finite ι]
  {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {κ S₀ : ℝ} {f : ℂ → ℝ}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hκ : 0 < κ) (hf : IsProfile κ f) (hT : ∀ i, (T i).IsAdapted he u v b₀)
  (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hk : ∀ i, 1 < k i → 1 < m i ∧ 1 < m' i)
  (hν : ∀ i, 1 < m i ∨ 1 < m' i → Irrational (ν i * (T i).period / (2 * Real.pi)) ∧
    ∀ t, (T i).rotation t = ν i ∧ (T i).shear t = 0)
  (ha : ∀ i, 1 < m i → IsSheets (T i).period (-ν i * (T i).period) S₀ (a i))
  (ha' : ∀ i, 1 < m' i → IsSheets (T i).period (ν i * (T i).period) S₀ (a' i))

include hu hu0 hv hv1 hκ hf hT hTd hk hν ha ha'

/-- **The estimates at the start of a current.** The constant `K'` does not depend on the
perturbation. -/
theorem exists_hasSmallSquares_of_isStart (K : ℝ) : ∃ l₀ S₁ ε : ℝ, 0 < ε ∧
    ∀ {S l r d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
      {x x' : Y → ℍ[ℝ]}, S₁ ≤ S → l₀ ≤ l →
      IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R →
      HasEnd e x (fun s => σ (-s)) → HasEnd e x' σ →
      IsSolvable he u (fun _ => v) σ P B d foot
        (curveRegion σ d foot (simpleRegion T k m m' (S + l) r (1 / 2)))
        (curveRegion σ d foot (simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2))) K (1 / 4) →
      ∀ M : ℝ, ∃ δ K' : ℝ, 0 < δ ∧ ∀ τ : ℝ, 0 < τ → ∃ ρ₀ : ℝ, ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]),
        ρ₀ ≤ ρ → IsStart he u v T k m m' ν κ ρ S (2 * l) r δ ε M f σ P B a a' A φ →
          HasMass Set.univ K' ρ φ e ∧ (∃ n : ℝ → Y → Fin 3 → ℝ,
            IsUniformlyOnto he u (fun _ => v) n τ ρ (fun _ _ => 1) A φ ∧
            HasSmallSquares he u (fun _ => v) n K' τ ρ (fun _ _ => 1) (fun _ _ => ρ) A φ) ∧
          ∀ U : ℝ → Y → SpinorPair, IsTestField Set.univ U →
            pathMean e U ≤ K' * pathMean e (pathHessian he u (-1) A φ U) := by
  have := Fintype.ofFinite ι
  have hv' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.2 :=
    hv.comp contMDiff_snd
  have hvl := exists_norm_pathDerivs_const_le he hv
  obtain ⟨K₁, l₀, S₁, ε₁, hε₁, h1⟩ := exists_pathMean_le_of_isStart (he := he) hu hu0 hv hv1 hκ hf
    hT hTd hk hν ha ha' K
  obtain ⟨S₂, ε₂, hε₂, h2⟩ := exists_isSlowPiece_of_isStart (he := he) hu hu0 hv hv1 hκ hf hT hTd hk
    (fun i hi => (hν i hi).2) ha ha'
  obtain ⟨C₁, N₁, h3⟩ := exists_hasSlowEstimates_of_isSlowPiece (he := he) hu hu0 hv' hvl
    fun _ => hv1
  obtain ⟨C₂, N₂, -, h4⟩ := exists_hasSmallSquares (he := he) hu hu0 hv' hvl fun _ => hv1
  refine ⟨max l₀ 2, max S₁ S₂, min ε₁ ε₂, lt_min hε₁ hε₂, fun {S l r d σ P B foot R x x'} hS hl hN
    hx hx' hs M => ?_⟩
  obtain ⟨δ, ρ₁, hδ, h1⟩ := h1 ((le_max_left _ _).trans hS) ((le_max_left _ _).trans hl) hN hs M
  obtain ⟨K₂, hK₂, h2⟩ := h2 ((le_max_right _ _).trans hS) ((le_max_right _ _).trans hl) hN hx hx' M
  obtain ⟨K₃, hK₃, hι⟩ := exists_ge_ge K₂ (Fintype.card (Option (Option (ι × Fin 3))) : ℝ)
  obtain ⟨C₃, h5⟩ := exists_hasMass_of_isSlowPiece (he := he) hu0 (Option (Option (ι × Fin 3))) K₃
  obtain ⟨K', hK'⟩ := Finset.exists_le ({1, K₁, C₁ * K₃ ^ N₁, C₂ * K₃ ^ N₂, C₃} : Finset ℝ)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hK'
  obtain ⟨hK0, hK1, hK2, hK3, hK4⟩ := hK'
  refine ⟨min δ 1, K', lt_min hδ one_pos, fun τ hτ => ?_⟩
  obtain ⟨ρ₂, h2⟩ := h2 τ hτ
  obtain ⟨ρ₃, h6⟩ := ((tendsto_rpow_atTop hτ).eventually_ge_atTop
    (max (2 * K' ^ 2) (C₂ * K₃ ^ N₂))).exists_forall_of_atTop
  obtain ⟨ρ₀, hρ₀⟩ := Finset.exists_le ({1, ρ₁, ρ₂, ρ₃, C₃} : Finset ℝ)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hρ₀
  obtain ⟨hρ0, hρ1, hρ2, hρ3, hρ4⟩ := hρ₀
  refine ⟨ρ₀, fun ρ A φ hρ h => ?_⟩
  obtain ⟨h7, h8⟩ := max_le_iff.1 (h6 ρ (hρ3.trans hρ))
  obtain ⟨n, hn, hn1, -, h9⟩ := h2 ρ (hρ2.trans hρ)
  obtain ⟨χ, hχ, h9⟩ := h9 A φ (h.mono (min_le_right _ _) (min_le_right _ _))
  have hρ' : 0 ≤ ρ := zero_le_one.trans (hρ0.trans hρ)
  have h10 (j) := (h9 j).mono hK₃ hρ'
  have hA := h.contMDiff_form
  have hφ := h.contMDiff_spinor
  have hU (U : ℝ → Y → SpinorPair) (hU : IsTestField Set.univ U) :
      pathMean e U ≤ K' * pathMean e (pathHessian he u (-1) A φ U) :=
    (h1 ρ A φ (hρ1.trans hρ) (h.mono (min_le_left _ _) (min_le_left _ _)) U hU).trans
      (mul_le_mul_of_nonneg_right hK1 (pathMean_nonneg _))
  refine ⟨fun g hg => (h5 _ n ρ A φ χ (hρ4.trans hρ) hφ hχ h10 g hg).trans
    (mul_le_mul_of_nonneg_right hK4 (by positivity)), ⟨n, ?_, ?_⟩, hU⟩
  · exact ((h3 n K₃ ρ A φ χ (hK₂.trans hK₃) (hρ0.trans hρ) hn hA hφ hι hχ h10).mono hK2
      hρ').isUniformlyOnto hu hu0 hv'.continuous hn hK0 (hρ0.trans hρ) h7 hn1 hU
  · exact (h4 n K₃ τ ρ A φ χ (hK₂.trans hK₃) (hρ0.trans hρ) h8 hn hA hφ hι hχ h10).of_le hK3

end SeibergWitten.VortexEnd
