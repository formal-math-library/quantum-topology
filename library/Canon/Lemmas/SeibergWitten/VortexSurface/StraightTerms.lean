/-
The linearised Seiberg-Witten equations between an explicit static pair and a nearby one.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.NearInverses
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbySegment
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallVariations

/-!
# From explicit static pairs to nearby ones

A static pair with narrow vortices may be given explicitly up to a small variation. The terms of the
linearised Seiberg-Witten equations at both pairs then differ by a small term. If the equations are
invertible at the explicit pair, then they are so on the whole segment between both terms.

## Main result

* `SeibergWitten.VortexSurface.exists_isSmallTerm_lineMap`: **the segment and the small term.**
-/

open FloerAnalysis (fibreMul)
open Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot Set
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

open private apply_smul_add_smul from Canon.Lemmas.SeibergWitten.VortexSurface.NearInverses
open private IsSlowlySmall.smul from Canon.Lemmas.SeibergWitten.VortexSurface.NearbySegment

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- **The segment between the terms** at an explicit static pair `(A, φ)` and at the static pair `x`
near it. -/
theorem exists_isSmallTerm_lineMap {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {τ ε : ℝ} (hτ : 0 < τ)
    (hτ' : 64 * τ ≤ 1) (hε : 0 < ε) : ∃ ρ₀ : ℝ,
    ∀ {ρ : ℝ} {v m : Y → Fin 3 → ℝ} {A φ : Y → ℍ[ℝ]} {V : Y → SpinorPair}
      {x : MonopoleFloer.Field Y} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
      {β γ : H →L[ℝ] H}, ρ₀ ≤ ρ → Continuous v → (∀ y, v y ⬝ᵥ v y = 1) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      IsUniformlyOnto he u (fun _ => v) (fun _ => m) τ ρ (fun _ _ => 1) (fun _ => A) (fun _ => φ) →
      IsSlowlySmall he u (fun _ => v) (fun _ => m) τ ρ (fun _ _ => 1) (fun _ => V) →
      IsNearbyEnd e τ ρ A φ V x →
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R (.const ℝ β) (fun _ => A) (fun _ => φ) →
      IsPairOperator he u ι R (.const ℝ γ) (fun _ y => imQ (x.1 y)) (fun _ => x.2) →
      IsSmallTerm ε R (β.compLpL 2 volume) ((γ - β).compLpL 2 volume) ∧
        ((greenOperator R (.const ℝ β)).IsInvertible → ∀ r ∈ Icc (0 : ℝ) 1,
          (greenOperator R (.const ℝ (AffineMap.lineMap β γ r))).IsInvertible) := by
  obtain ⟨ρ₀, h1⟩ := exists_isInvertible_of_isSlowlySmall (he := he) hu hu0 hτ hτ'
  obtain ⟨ρ₁, h2⟩ := exists_isSmallTerm (he := he) hu hu0 hτ.le hτ' hε
  refine ⟨max ρ₀ ρ₁, ?_⟩
  intro ρ v m A φ V x H _ _ _ ι R β γ hρ hv hv1 hA hφ hU hV hx hι hβ hγ
  obtain ⟨hρ₀, hρ₁⟩ := max_le_iff.1 hρ
  have hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.2 :=
    hA.comp contMDiff_snd
  have hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.2 :=
    hφ.comp contMDiff_snd
  have hV' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.2 :=
    hx.contMDiff.comp contMDiff_snd
  have hγ' : IsPairOperator he u ι R (.const ℝ γ) (fun _ y => A y - 2 * star (V y).fst)
      fun _ y => φ y + (V y).snd := by
    simpa only [hx.form_eq, hx.spinor_eq] using hγ
  refine ⟨⟨8 * (ρ ^ τ) ^ 3 / min ε 1, ?_⟩, fun hi r hr => ?_⟩
  · have h3 := h2 (b := .const ℝ β) (c := .const ℝ (γ - β)) hρ₁ (hv.comp continuous_snd)
      (fun _ => hv1) hA' hφ' hV' hU hV hι hβ (by
        convert hγ' using 1
        exact BoundedContinuousFunction.ext fun _ => add_sub_cancel β γ)
    rwa [show fibreMul volume 2 (.const ℝ β) = β.compLpL 2 volume from
      ContinuousLinearMap.ext fun f => fibreMul_const β f,
      show fibreMul volume 2 (.const ℝ (γ - β)) = (γ - β).compLpL 2 volume from
        ContinuousLinearMap.ext fun f => fibreMul_const (γ - β) f] at h3
  · have h3 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) := IsSlowlySmall.smul hV
      (contMDiff_direction he u hu hu0).continuous (hv.comp continuous_snd) hU.continuous_plane
      hU.continuous_cutoff hV'.continuous hs
    have h4 (s : ℝ) : IsPairOperator he u ι R (.const ℝ (AffineMap.lineMap β γ s))
        (fun _ y => A y - 2 * star (s • V y).fst) fun _ y => φ y + (s • V y).snd := by
      convert hβ.add_smul_sub hγ' hu hu0 hA' hφ'
        (contMDiff_sub_two_mul_star_fst (A := fun _ => A) (V := fun _ => V) hA' hV')
        (contMDiff_add_snd (φ := fun _ => φ) (V := fun _ => V) hφ' hV')
        (fun V V' hV hV' => by simpa using apply_smul_add_smul (he := he) hι hV hV' 1 1)
        (fun c V hV => by simpa using apply_smul_add_smul (he := he) hι hV hV c 0) s using 1
      · refine BoundedContinuousFunction.ext fun _ => ?_
        change AffineMap.lineMap β γ s = β + s • (γ - β)
        rw [AffineMap.lineMap_apply_module', add_comm]
      · refine funext₂ fun _ y => ?_
        change A y - 2 * star (s • (V y).fst) = _
        rw [Quaternion.star_smul, mul_smul_comm]
        module
      · refine funext₂ fun _ y => ?_
        change φ y + s • (V y).snd = _
        rw [add_sub_cancel_left]
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuous.continuousOn
    obtain ⟨B', hB'⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuous.continuousOn
    refine h1 hρ₀ (hv.comp continuous_snd) (fun _ => hv1) hA' hφ'
      ⟨max B B', fun _ y => ⟨(hB y trivial).trans (le_max_left _ _),
        (hB' y trivial).trans (le_max_right _ _)⟩⟩
      ((contDiff_const_smul (0 : ℝ)).contMDiff.comp hV')
      ((contDiff_const_smul r).contMDiff.comp hV') hU (h3 0 (by simp)) (h3 r hr) hι (h4 0) (h4 r) ?_
    rwa [AffineMap.lineMap_apply_zero]

end SeibergWitten.VortexSurface
