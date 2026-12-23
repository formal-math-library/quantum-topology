/-
Linearised Seiberg-Witten equations at gauge transforms of a static pair.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ExplicitPath
import Canon.Lemmas.SeibergWitten.VortexSurface.GaugedEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.GaugedPaths

/-!
# Gauge transforms of static pairs

A gauge transformation of a slice carries the linearised Seiberg-Witten equations at a static pair
to those at its gauge transform, if the variations are read in the gauge that is left over.

## Main results

* `SeibergWitten.VortexSurface.IsPairOperator.gauged`: variations in another gauge.
* `SeibergWitten.VortexSurface.IsPairOperator.carried`: **the equations at a gauge transform.**
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot Set
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace
open private oppositePath_mul from Canon.Lemmas.SeibergWitten.VortexSurface.ExplicitPath
open private isTestField_turnBack from Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEquations

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {ι ι' : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
  {b : ℝ →ᵇ H →L[ℝ] H}

/-- **Pair operators at gauge transforms** of a static pair. -/
theorem IsPairOperator.gauged (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {w : Y → ℂ}
    (hw : w ∈ gaugeGroup Y) {x : MonopoleFloer.Field Y}
    (hι : ∀ V, ι V = ι' fun t y => gaugePair (direction he u y) (w y) (V t y))
    (h : IsPairOperator he u ι R b (fun _ y => imQ (x.1 y)) fun _ => x.2) :
    IsPairOperator he u ι' R b (fun _ y => imQ ((gaugeField he u w x).1 y))
      fun _ => (gaugeField he u w x).2 := by
  have h0 (y : Y) : (w y)⁻¹ * w y = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.1 (by simp [hw.2 y]))
  have h1 := h.of_gaugeField (ι' := ι') (θ := 0) (A := fun _ y => imQ ((gaugeField he u w x).1 y))
    (φ := fun _ => (gaugeField he u w x).2) hu hu0 contMDiff_const (by simp [imQ])
    (inv_mem_gaugeGroup hw) (z := fun _ => x) (fun _ => ?_) fun V => ?_
  · have h2 (t : ℝ) (y : Y) : pathGradient e (0 : ℝ → Y → ℝ) t y = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [show pathDeriv e (0 : ℝ → Y → ℝ) t y (unit i) = 0 from pathDeriv_const 0 _, zero_smul]
    simpa [h2, spinorSMul] using h1
  · exact (gaugeField_inv_gaugeField hu0 hw x).symm.trans
      (congrArg _ (gaugeField_imPart_imQ _).symm)
  · rw [hι]
    refine congrArg ι' (funext₂ fun t y => ?_)
    rw [gaugePair_gaugePair hu0, h0]
    exact WithLp.ofLp_injective 2 (Prod.ext rfl (by simp [gaugePair, spinorSMul]))

variable {D : SliceDatum} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : D.Slice) → TangentSpace (𝓡 3) y} (ho : AreOpposite e D.frame u D.field 0 0)
  {β b b' : D.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible)
include ho hβ

/-- **Static pair operators and changes of gauge.** The gauge transformation `γ w` carries the term
`b` to `b'`. If `b` belongs to a pair, then `b'` belongs to its gauge transform by `w`, in the
gauge `γ`. -/
theorem IsPairOperator.carried {k : D.turns} (hb : SliceDatum.CarriesOpposite β k b b')
    {γ w : D.Slice → ℂ} (hw : w ∈ gaugeGroup D.Slice)
    (hk : ∀ y, γ y * w y = (k.1 y : ℂ)) {v m : D.Slice → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    {c : ℝ} (hc : 0 < c) (hvm : ∀ y, c ≤ 1 + m y ⬝ᵥ v y) {r : unitInterval}
    {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    (h : IsPairOperator he u (fun V => D.oppositePath 1 (turnBack (fun _ => v) m r V))
      (oppositeOperator (D.green β)) (.const ℝ b) (fun _ y => imQ (x.1 y)) fun _ => x.2) :
    IsPairOperator he u (fun V => D.oppositePath γ (turnBack (fun _ => v) m r V))
      (oppositeOperator (D.green β)) (.const ℝ b') (fun _ y => imQ ((gaugeField he u w x).1 y))
      fun _ => (gaugeField he u w x).2 := by
  obtain ⟨hu, hu0⟩ := SliceDatum.contMDiff_of_areOpposite ho
  have h1 (V : ℝ → D.Slice → SpinorPair) (hV : IsTestField univ V) :
      D.oppositePath (fun y => w y * γ y) (turnBack (fun _ => v) m r V) =
        (SliceDatum.turnValues k).compLpL 2 volume
          (D.oppositePath 1 (turnBack (fun _ => v) m r V)) := by
    refine Eq.trans ?_ (SliceDatum.turnValues_oppositePath k (g := 1)
      ⟨contMDiff_const, fun _ => norm_one⟩ (isTestField_turnBack hm hc
        (.const D.isLocalFrameOn hv) (fun _ => hvm) r hV).1).symm
    exact congrArg (D.oppositePath · _) (funext fun y => by simp [← hk y, mul_comm])
  have h2 := h.of_carriesOpposite hβ hu hu0 (imQCLM.contMDiff.comp hx.1) hx.2 h1 hb
  exact IsPairOperator.gauged (x := x) hu hu0 hw (fun V => oppositePath_mul (he := he) ho γ w
    (turnBack (fun _ => v) m r V)) h2

end SeibergWitten.VortexSurface
