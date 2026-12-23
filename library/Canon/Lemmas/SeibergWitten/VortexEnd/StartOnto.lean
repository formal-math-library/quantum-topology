/-
The linearised equations at approximate solutions near currents are uniformly onto.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowChange
import Canon.Lemmas.SeibergWitten.VortexEnd.StartAdjoint
import Canon.Lemmas.SeibergWitten.VortexEnd.StartSlow
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowStability

/-!
# Uniform estimates at the start

The Seiberg-Witten equations are linearised at an approximate solution near a current. If the
linearised equation of the current can be solved then they are onto, with uniform bounds.

## Main result

* `SeibergWitten.VortexEnd.exists_isUniformlyOnto_of_isStart`
-/

open Complex Manifold MeasureTheory MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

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

/-- **The linearised equations are uniformly onto** at the start of a current, if the linearised
equation of the current can be solved. -/
theorem exists_isUniformlyOnto_of_isStart (K : ℝ) : ∃ l₀ S₁ ε : ℝ, 0 < ε ∧
    ∀ {S l r d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
      {x x' : Y → ℍ[ℝ]}, S₁ ≤ S → l₀ ≤ l →
      IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R →
      HasEnd e x (fun s => σ (-s)) → HasEnd e x' σ →
      IsSolvable he u (fun _ => v) σ P B d foot
        (curveRegion σ d foot (simpleRegion T k m m' (S + l) r (1 / 2)))
        (curveRegion σ d foot (simpleRegion T k m m' (S + 2 * l - 1) r (1 / 2))) K (1 / 4) →
      ∀ M τ : ℝ, 0 < τ → ∃ δ ρ₀ : ℝ, 0 < δ ∧ ∀ ρ, ρ₀ ≤ ρ → ∃ n : ℝ → Y → Fin 3 → ℝ,
        (∀ s ∈ ({-1, 1} : Set ℝ), ∀ t, ρ ^ τ ≤ t → ∀ y, n (s * t) y = n (s * ρ ^ τ) y) ∧
        ∀ A φ : ℝ → Y → ℍ[ℝ],
          IsStart he u v T k m m' ν κ ρ S (2 * l) r δ ε M f σ P B a a' A φ →
            IsUniformlyOnto he u (fun _ => v) n τ ρ (fun _ _ => 1) A φ := by
  obtain ⟨K₁, l₀, S₁, ε₁, hε₁, h1⟩ := exists_pathMean_le_of_isStart (he := he) hu hu0 hv hv1 hκ hf
    hT hTd hk hν ha ha' K
  obtain ⟨S₂, ε₂, hε₂, h2⟩ := exists_hasSlowEstimates_of_isStart (he := he) hu hu0 hv hv1 hκ hf hT
    hTd hk (fun i hi => (hν i hi).2) ha ha'
  refine ⟨max l₀ 2, max S₁ S₂, min ε₁ ε₂, lt_min hε₁ hε₂, fun {S l r d σ P B foot R x x'} hS hl hN
    hx hx' hs M τ hτ => ?_⟩
  obtain ⟨δ, ρ₁, hδ, h3⟩ := h1 ((le_max_left _ _).trans hS) ((le_max_left _ _).trans hl) hN hs M
  obtain ⟨K₂, h4⟩ := h2 ((le_max_right _ _).trans hS) ((le_max_right _ _).trans hl) hN hx hx' M
  obtain ⟨ρ₂, h5⟩ := h4 τ hτ
  obtain ⟨ρ₃, h6⟩ := ((tendsto_rpow_atTop hτ).eventually_ge_atTop
    (2 * (max 1 (max K₁ K₂)) ^ 2)).exists_forall_of_atTop
  refine ⟨min δ 1, max (max ρ₁ ρ₂) (max ρ₃ 1), lt_min hδ one_pos, fun ρ hρ => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨n, hn, hn1, hn2, h7⟩ := h5 ρ hρ.1.2
  refine ⟨n, hn2, fun A φ h => ?_⟩
  have h8 := (h7 A φ (h.mono (min_le_right _ _) (min_le_right _ _))).mono
    ((le_max_right K₁ K₂).trans (le_max_right 1 _)) (zero_le_one.trans hρ.2.2)
  refine h8.isUniformlyOnto hu hu0 (hv.continuous.comp continuous_snd) hn (le_max_left _ _) hρ.2.2
    (h6 ρ hρ.2.1) hn1 fun U hU => (h3 ρ A φ hρ.1.1 (h.mono (min_le_left _ _) (min_le_left _ _)) U
      hU).trans (mul_le_mul_of_nonneg_right ((le_max_left K₁ K₂).trans (le_max_right 1 _))
        (pathMean_nonneg _))

end SeibergWitten.VortexEnd
