/-
Bounded inverses of coupled operators at pairs near explicit pairs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BoundedPartners
import Canon.Lemmas.SeibergWitten.VortexSurface.NearExplicit
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyOver

/-!
# Bounded inverses near explicit pairs

Two copies of the linearised equations at explicit pairs with narrow vortices are coupled with
operators on strips.  If they become complex linear beside each other, and if all inverses are
bounded, then this is also so at all pairs near the explicit ones.

## Main definition

* `SeibergWitten.VortexSurface.IsNearStart`: static pairs near an explicit pair.

## Main results

* `SeibergWitten.VortexSurface.exists_isSmallTerm_of_isNearStart`: the equations at pairs near an
  explicit pair differ by small terms.
* `SeibergWitten.VortexSurface.exists_areBoundedEnds_of_isNearStart`: **bounded inverses** at pairs
  near explicit pairs.
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis (fibreMul)
open Manifold MeasureTheory FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot Set
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The static pair `x` is the explicit pair `(A, φ)` and a slowly small variation. The vortices of
the explicit pair have the width `ρ⁻¹`. -/
def IsNearStart (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (ρ : ℝ) (A φ : Y → ℍ[ℝ]) (x : MonopoleFloer.Field Y) :
    Prop :=
  ∃ (K τ : ℝ) (w v m : Y → Fin 3 → ℝ) (V : Y → SpinorPair), τ ≤ 1 / 64 ∧
    IsMovingStart he u (fun _ => w) (fun _ => v) (fun _ => m) K τ ρ (fun _ _ => 1) ![]
      (fun _ => A) (fun _ => φ) ∧ IsNearbyOver he u v m (1 / 64) ρ A φ univ V x

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **From an explicit pair to the pairs near it** the linearised equations change by small
terms. -/
theorem exists_isSmallTerm_of_isNearStart {ε : ℝ} (hε : 0 < ε) : ∃ ρ₀ : ℝ,
    ∀ {ρ : ℝ} {A φ : Y → ℍ[ℝ]} {x : MonopoleFloer.Field Y}, ρ₀ ≤ ρ → IsNearStart he u ρ A φ x →
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {β γ : H →L[ℝ] H},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R (.const ℝ β) (fun _ => A) (fun _ => φ) →
      IsPairOperator he u ι R (.const ℝ γ) (fun _ y => imQ (x.1 y)) (fun _ => x.2) →
      IsSmallTermWith ε (8 * (ρ ^ (1 / 64 : ℝ)) ^ 3 / min ε 1) R (β.compLpL 2 volume)
        ((γ - β).compLpL 2 volume) := by
  obtain ⟨ρ₀, h1⟩ := VortexSurface.exists_isSmallTerm (he := he) (τ := 1 / 64) hu hu0 (by norm_num)
    (by norm_num) hε
  refine ⟨max 1 ρ₀, ?_⟩
  rintro ρ A φ x hρ ⟨K, τ, w, v, m, V, hτ, hS, hV⟩ H _ _ _ ι R β γ hι hβ hγ
  obtain ⟨hρ1, hρ⟩ := max_le_iff.1 hρ
  have h2 : (fun (_ : ℝ) y => imQ (x.1 y)) = fun _ y => A y - 2 * star (V y).fst :=
    funext₂ fun _ y => (hV.form_eq y (mem_univ y)).symm
  have h3 : (fun _ : ℝ => x.2) = fun _ y => φ y + (V y).snd :=
    funext₂ fun _ y => (hV.spinor_eq y (mem_univ y)).symm
  rw [h2, h3] at hγ
  have h4 := h1 (b := .const ℝ β) (c := .const ℝ (γ - β)) hρ hS.contMDiff_unit.continuous
    hS.dotProduct_unit hS.contMDiff_form hS.contMDiff_spinor (hV.contMDiff.comp contMDiff_snd)
    (hS.isUniformlyOnto.mono hτ hρ1) hV.isSlowlySmall hι hβ (by
      convert hγ using 1
      exact BoundedContinuousFunction.ext fun _ => add_sub_cancel β γ)
  rwa [show fibreMul volume 2 (.const ℝ β) = β.compLpL 2 volume from
    ContinuousLinearMap.ext fun f => fibreMul_const β f,
    show fibreMul volume 2 (.const ℝ (γ - β)) = (γ - β).compLpL 2 volume from
      ContinuousLinearMap.ext fun f => fibreMul_const (γ - β) f] at h4

/-- **Bounded inverses at pairs near explicit pairs**, in two copies. The ends `s` and `s'` have the
terms `β` and `β'` at the explicit pairs. -/
theorem exists_areBoundedEnds_of_isNearStart {e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
    {u' : (y : Y) → TangentSpace (𝓡 3) y}
    (hu' : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) Y))) (hu0' : ∀ x, u' x ≠ 0) {K : ℝ} (hK : 1 ≤ K) :
    ∃ ρ₀ : ℝ, ∀ {ρ : ℝ} {A φ A' φ' : Y → ℍ[ℝ]} {x x' : MonopoleFloer.Field Y}, ρ₀ ≤ ρ →
      IsNearStart he u ρ A φ x → IsNearStart he' u' ρ A' φ' x' →
    ∀ {S S' H H' : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
      [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] [CompleteSpace S'] [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
      [CompleteSpace H'] {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {G : PathOperator S}
      {R : PathOperator H} {β : H →L[ℝ] H} {s : CoupledEnd S H}
      {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {G' : PathOperator S'} {R' : PathOperator H'}
      {β' : H' →L[ℝ] H'} {s' : CoupledEnd S' H'} {J C κ},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι' V, ι' V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e'))) →
      IsPairOperator he u ι R (.const ℝ β) (fun _ => A) (fun _ => φ) →
      IsPairOperator he u ι R (.const ℝ s.β₂) (fun _ y => imQ (x.1 y)) (fun _ => x.2) →
      IsPairOperator he' u' ι' R' (.const ℝ β') (fun _ => A') (fun _ => φ') →
      IsPairOperator he' u' ι' R' (.const ℝ s'.β₂) (fun _ y => imQ (x'.1 y)) (fun _ => x'.2) →
      IsComplexFor (copiesGreen G (adjoint R) G' (adjoint R')) J C → ‖J‖ ≤ K → 0 ≤ κ →
      (greenOperator G' (.const ℝ s'.β₁)).IsInvertible →
      (greenOperator R' (.const ℝ β')).IsInvertible → κ * (‖s'.n‖ + ‖s'.n'‖) ≤ K →
      IsBoundedEnd K G R (greenSum G' (adjoint R')) J C κ { s with β₂ := β }
        (CoupledEnd.path { s' with β₂ := β' } κ 1) →
      AreBoundedEnds K G (adjoint R) G' (adjoint R') J C κ { s with β₂ := β }
        { s' with β₂ := β' } →
        AreBoundedEnds (2 * K + 1) G (adjoint R) G' (adjoint R') J C κ s s' := by
  obtain ⟨ε, hε, h1⟩ := AreBoundedEnds.exists_of_isSmallTerm.{0} hK
  obtain ⟨ρ₁, h2⟩ := exists_isSmallTerm_of_isNearStart (he := he) hu hu0 hε
  obtain ⟨ρ₂, h3⟩ := exists_isSmallTerm_of_isNearStart (he := he') hu' hu0' hε
  refine ⟨max ρ₁ ρ₂, ?_⟩
  intro ρ A φ A' φ' x x' hρ hx hx' S S' H H' _ _ _ _ _ _ _ _ _ _ _ _ ι G R β s ι' G' R' β' s' J C κ
    hι hι' hβ hs hβ' hs' hJ hJK hκ i₁ i₂ hn hb ha
  obtain ⟨hρ₁, hρ₂⟩ := max_le_iff.1 hρ
  have h4 := h1 (s := { s with β₂ := β }) (s' := { s' with β₂ := β' }) hJ hJK hκ hb.isInvertible_fst
    hb.isInvertible_snd i₁ i₂ hb.norm_coupling_le hn hb.isNearlyLinear ha (h2 hρ₁ hx hι hβ hs)
      (h3 hρ₂ hx' hι' hβ' hs')
  simpa using h4

end SeibergWitten.VortexSurface
