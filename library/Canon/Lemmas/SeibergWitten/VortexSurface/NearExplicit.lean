/-
Static solutions of the Seiberg-Witten equations near explicit pairs.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyLine
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallVariations
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformRules

/-!
# Static solutions near explicit pairs

A static pair with narrow vortices may be given explicitly up to a small variation, in the same
gauge.  Then the linearised Seiberg-Witten equations at this pair differ from those at the explicit
pair by a small term.

## Main definition

* `SeibergWitten.VortexSurface.IsNearExplicit`: such families of pairs.

## Main result

* `SeibergWitten.VortexSurface.IsNearExplicit.eventually_isSmallTerm`: **the small term.**
-/

open FloerAnalysis (fibreMul)
open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot Set
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- For large `ρ` the static pair `x ρ` is the explicit pair `(A ρ, φ ρ)` and a small variation, in
the same gauge.  The explicit pairs almost solve the Seiberg-Witten equations perturbed by `ρ²`
times the one-form `w`. -/
def IsNearExplicit (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (w : Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ])
    (x : ℝ → MonopoleFloer.Field Y) : Prop :=
  ∃ K τ₀ τ : ℝ, 0 < τ₀ ∧ τ₀ ≤ τ ∧ τ ≤ 1 / 2048 ∧ ∀ᶠ ρ in atTop,
    ∃ (v m : Y → Fin 3 → ℝ) (V : Y → SpinorPair),
      IsMovingStart he u (fun _ => ρ ^ 2 • w) (fun _ => v) (fun _ => m) K τ₀ ρ (fun _ _ => 1) ![]
        (fun _ => A ρ) (fun _ => φ ρ) ∧
      IsSlowlySmall he u (fun _ => v) (fun _ => m) τ ρ (fun _ _ => 1) (fun _ => V) ∧
      IsNearbyEnd e τ ρ (A ρ) (φ ρ) V (x ρ)

/-- **From the explicit pairs to the pairs near them** the linearised equations change by small
terms. -/
theorem IsNearExplicit.eventually_isSmallTerm
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {w : Y → Fin 3 → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
    {x : ℝ → MonopoleFloer.Field Y} (h : IsNearExplicit he u w A φ x)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in atTop, ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {β γ : H →L[ℝ] H},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R (.const ℝ β) (fun _ => A ρ) (fun _ => φ ρ) →
      IsPairOperator he u ι R (.const ℝ γ) (fun _ y => imQ ((x ρ).1 y)) (fun _ => (x ρ).2) →
      IsSmallTermWith ε (8 * (ρ ^ (1 / 64 : ℝ)) ^ 3 / min ε 1) R (β.compLpL 2 volume)
        ((γ - β).compLpL 2 volume) := by
  obtain ⟨K, τ₀, τ, -, hτ₀, hτ, h⟩ := h
  replace hτ : τ ≤ 1 / 64 := hτ.trans (by norm_num)
  obtain ⟨ρ₀, h1⟩ := exists_isSmallTerm (he := he) (τ := 1 / 64) hu hu0 (by norm_num) (by norm_num)
    hε
  filter_upwards [h, eventually_ge_atTop 1, eventually_ge_atTop ρ₀] with ρ h hρ1 hρ
  obtain ⟨v, m, V, hS, hV, hx⟩ := h
  intro H _ _ _ ι R β γ hι hβ hγ
  have h2 : (fun (_ : ℝ) y => imQ ((x ρ).1 y)) = fun _ y => A ρ y - 2 * star (V y).fst :=
    funext₂ fun _ y => (hx.form_eq y).symm
  have h3 : (fun _ : ℝ => (x ρ).2) = fun _ y => φ ρ y + (V y).snd :=
    funext₂ fun _ y => (hx.spinor_eq y).symm
  rw [h2, h3] at hγ
  have h4 := h1 (b := .const ℝ β) (c := .const ℝ (γ - β)) hρ hS.contMDiff_unit.continuous
    hS.dotProduct_unit hS.contMDiff_form hS.contMDiff_spinor (hx.contMDiff.comp contMDiff_snd)
    (hS.isUniformlyOnto.mono (hτ₀.trans hτ) hρ1) (hV.mono hτ hρ1) hι hβ (by
      convert hγ using 1
      exact BoundedContinuousFunction.ext fun _ => add_sub_cancel β γ)
  rwa [show fibreMul volume 2 (.const ℝ β) = β.compLpL 2 volume from
    ContinuousLinearMap.ext fun f => fibreMul_const β f,
    show fibreMul volume 2 (.const ℝ (γ - β)) = (γ - β).compLpL 2 volume from
      ContinuousLinearMap.ext fun f => fibreMul_const (γ - β) f] at h4

end SeibergWitten.VortexSurface
