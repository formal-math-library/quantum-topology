/-
Static ends of coupled equations at nearby pairs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SmallEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallVariations

/-!
# Static ends at nearby pairs

Let the linearised Seiberg-Witten equations at a static pair with vortices be coupled to static
equations over a strip, and let the coupled equations have bounded inverses, also while they become
complex linear.  Then the same equations are invertible at all pairs on the segment to a pair that
differs by a slowly small variation, for instance to a monopole.

## Main result

* `SeibergWitten.VortexSurface.exists_isLinearEnd_of_isSlowlySmall`: **ends at nearby pairs.**
-/

open FloerAnalysis (fibreMul)
open Manifold MeasureTheory FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot Set
open ContinuousLinearMap (adjoint)
open scoped BoundedContinuousFunction ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

universe w₁ w₂

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **Static ends at nearby pairs** are invertible and become complex linear. -/
theorem exists_isLinearEnd_of_isSlowlySmall
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {K τ : ℝ} (hK : 1 ≤ K)
    (hτ : 0 ≤ τ) (hτ' : 64 * τ ≤ 1) : ∃ ρ₀ : ℝ,
    ∀ {ρ : ℝ} {v m : Y → Fin 3 → ℝ} {χ : Y → ℝ} {A φ : Y → ℍ[ℝ]} {V : Y → SpinorPair}
      {H₁ H₂ : Type w₁} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
      [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {H' : Type w₂}
      [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H₂} {R₁ : PathOperator H₁} {R₂ : PathOperator H₂}
      {R' : PathOperator H'} {κ : ℝ}
      {J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')}
      {s : CoupledEnd H₁ H₂} {β' : H' →L[ℝ] H'} {δ : H₂ →L[ℝ] H₂}, ρ₀ ≤ ρ →
      Continuous v → (∀ y, v y ⬝ᵥ v y = 1) → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ → ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V →
      IsUniformlyOnto he u (fun _ => v) (fun _ => m) τ ρ (fun _ => χ) (fun _ => A) (fun _ => φ) →
      IsSlowlySmall he u (fun _ => v) (fun _ => m) τ ρ (fun _ => χ) (fun _ => V) →
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R₂ (.const ℝ s.β₂) (fun _ => A) (fun _ => φ) →
      IsPairOperator he u ι R₂ (.const ℝ (s.β₂ + δ)) (fun _ y => A y - 2 * star (V y).fst)
        (fun _ y => φ y + (V y).snd) →
      IsComplexFor (greenSum (greenSum R₁ (adjoint R₂)) R') J C → ‖J‖ ≤ K → 0 < κ →
      (greenOperator R' (.const ℝ β')).IsInvertible → IsBoundedEnd K R₁ R₂ R' J C κ s β' →
      ∀ θ ∈ Icc (0 : ℝ) 1, (greenOperator R₂ (.const ℝ (s.β₂ + θ • δ))).IsInvertible ∧
        IsLinearEnd R₁ R₂ R' J C κ { s with β₂ := s.β₂ + θ • δ } β' := by
  obtain ⟨ε, hε, h1⟩ := exists_isLinearEnd_of_isSmallTerm.{w₁, w₂} hK
  obtain ⟨ρ₀, h2⟩ := exists_isSmallTerm (he := he) hu hu0 hτ hτ' hε
  refine ⟨ρ₀, ?_⟩
  intro ρ v m χ A φ V H₁ H₂ _ _ _ _ _ _ H' _ _ _ ι R₁ R₂ R' κ J C s β' δ hρ hv hv1 hA hφ hV h hVs hι
    hs hsδ hJ hJK hκ hi hb
  refine h1 hJ hJK hκ hi hb ⟨8 * (ρ ^ τ) ^ 3 / min ε 1, ?_⟩
  have h3 := h2 hρ (hv.comp continuous_snd) (fun _ => hv1) (hA.comp contMDiff_snd)
    (hφ.comp contMDiff_snd) (hV.comp contMDiff_snd) h hVs hι hs (c := .const ℝ δ) hsδ
  rwa [show fibreMul volume 2 (.const ℝ s.β₂) = s.β₂.compLpL 2 volume from
    ContinuousLinearMap.ext fun f => fibreMul_const s.β₂ f,
    show fibreMul volume 2 (.const ℝ δ) = δ.compLpL 2 volume from
      ContinuousLinearMap.ext fun f => fibreMul_const δ f] at h3

end SeibergWitten.VortexSurface
