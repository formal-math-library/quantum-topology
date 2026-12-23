/-
Static ends at exact monopoles in any gauge.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.AffineTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.OppositeCouplings

/-!
# Static ends at gauge transforms

Let a holomorphic curve and its wide strip not move. A static term of the linearised equations at a
static pair belongs to each gauge transform of this pair, too, if the variations are read in the
other gauge. There it is coupled to the functions on the strip, without errors.

## Main results

* `SeibergWitten.VortexSurface.IsPairOperator.of_gauged`: the equations at a gauge transform.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_isStaticEnd_of_gaugeField`: **static ends.**
-/

open FloerAnalysis Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set UniformSpace
open scoped BoundedContinuousFunction ContDiff Quaternion
open private oppositePath_mul from Canon.Lemmas.SeibergWitten.VortexSurface.ExplicitPath

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- **The equations at a static pair**, if they are known at its gauge transform by `γ`. -/
theorem IsPairOperator.of_gauged {D : SliceDatum}
    {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : D.Slice) → TangentSpace (𝓡 3) y} (ho : AreOpposite e D.frame u D.field 0 0)
    {R : PathOperator (Completion (SmoothSection D.pairs))} {b : ℝ →ᵇ D.ZeroTerm} {γ : D.Slice → ℂ}
    (hγ : γ ∈ gaugeGroup D.Slice) {v w : D.Slice → Fin 3 → ℝ} {r : ℝ}
    {x : MonopoleFloer.Field D.Slice}
    (h : IsPairOperator he u (fun V => D.oppositePath 1 (turnBack (fun _ => v) w r V)) R b
      (fun _ y => imQ ((gaugeField he u γ x).1 y)) fun _ => (gaugeField he u γ x).2) :
    IsPairOperator he u (fun V => D.oppositePath γ (turnBack (fun _ => v) w r V)) R b
      (fun _ y => imQ (x.1 y)) fun _ => x.2 := by
  obtain ⟨hu, hu0⟩ := SliceDatum.contMDiff_of_areOpposite ho
  have h0 (y : D.Slice) : 1 = (γ y)⁻¹ * γ y :=
    (inv_mul_cancel₀ (norm_ne_zero_iff.1 (by simp [hγ.2 y]))).symm
  have h1 := h.gauged (ι' := fun V => D.oppositePath γ (turnBack (fun _ => v) w r V)) hu hu0
    (inv_mem_gaugeGroup hγ) (x := gaugeField he u γ x) fun V =>
      (congrArg (D.oppositePath · _) (funext h0)).trans
        (oppositePath_mul (he := he) ho γ (fun y => (γ y)⁻¹) (turnBack (fun _ => v) w r V))
  rwa [gaugeField_inv_gaugeField hu0 hγ] at h1

namespace WideCurve

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ} {X : WideCurve Y g}

/-- **Static ends in any gauge**: the term `b` of the gauge transform of the static pair `x` by `γ`
is coupled to the strip of a curve that does not move, at all late scales. The variations of `x` are
read in the gauge `γ`. -/
theorem IsWide.exists_isStaticEnd_of_gaugeField {Z : StripSize g}
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hs : X.IsStatic Z.c)
    (hXZ : X.Z = ∅) (hS : ∀ t, X.stripTerm Z t = X.stripTerm Z 0) (hf : IsProfile (1 / 2) f)
    (hη : IsEdgeCutoff Z.p₁ Z.q η) :
    ∃ ρ₀ : ℝ, ∀ {ρ : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)
      (a : V), let D := P.datum a
      ∀ {β b : D.ZeroTerm} {γ : Y → ℂ} {v w : Y → Fin 3 → ℝ} {c : ℝ} {x : MonopoleFloer.Field Y},
        ρ₀ ≤ ρ → (D.line (.const ℝ β)).IsInvertible → AreOpposite e D.frame u D.field 0 0 →
        γ ∈ gaugeGroup Y → ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v →
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w → 0 < c → (∀ y, c ≤ 1 + w y ⬝ᵥ v y) →
        IsSmoothField x →
        IsPairOperator he u (fun V => D.oppositePath 1 (turnBack (fun _ => v) w 1 V))
          (oppositeOperator (D.green β)) (.const ℝ b) (fun _ y => imQ ((gaugeField he u γ x).1 y))
            (fun _ => (gaugeField he u γ x).2) →
        ∃ s : CoupledEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs)),
          s.β₂ = b ∧ X.IsStaticEnd he u Z f η ρ (fun y => imQ (x.1 y)) x.2
            (fun V => D.oppositePath γ (turnBack (fun _ => v) w 1 V))
            (oppositeOperator (D.green β)) s := by
  obtain ⟨ρ₀, h1⟩ := hX.exists_isStaticEnd_oppositeOperator hs hXZ hS hf hη
  refine ⟨ρ₀, fun {ρ V _ _} P a => ?_⟩
  intro D β b γ v w c x hρ hβ ho hγ hv hw hc hvw hx h
  obtain ⟨s, h2⟩ := h1 P a hρ hβ ho hγ hv hw hc hvw (imQCLM.contMDiff.comp hx.1) hx.2
  exact ⟨s, DFunLike.congr_fun (h2.isPairOperator.eq (.of_gauged (D := D) ho hγ h)
    (denseRange_oppositeOperator (SliceDatum.denseRange_green hβ))) 0, h2⟩

end WideCurve

end SeibergWitten.VortexSurface
