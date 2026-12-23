/-
Non-degenerate critical points of the blow-up on the Sobolev completions of half-integral order.
-/
import Canon.Lemmas.RefinedNotions.Monopole.Halfway
import Canon.Lemmas.RefinedNotions.Monopole.SobolevSpectrum

/-!
# Sobolev completions of half-integral order

The Sobolev completion `T_(k+1/2)` of the tangent space of the quotient by gauge is the space
halfway between `T_(k+1)` and `T_k`.  A critical point is non-degenerate exactly if zero is not in
the spectrum of the derivative of the vector field from `T_(k+3/2)` to `T_(k+1/2)`.

## Main results

* `RefinedNotions.Monopole.isNondegenerate_iff_halfOrder`: non-degenerate critical points.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace RefinedNotions.Monopole

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {c : BlownUp Y}

variable (he u) in
/-- The Sobolev completion `T_(k+1/2)` of the tangent space of the quotient by gauge. -/
abbrev HalfTangent (hc : IsConfiguration e c) (k : ℕ) : Type _ :=
  Halfway (sobolevInclusion he u hc k)

variable (he u) in
/-- The inclusion of `T_(k+3/2)` in `T_(k+1/2)`. -/
def halfInclusion (hc : IsConfiguration e c) (k : ℕ) :
    HalfTangent he u hc (k + 1) →L[ℝ] HalfTangent he u hc k :=
  Halfway.map (A := sobolevInclusion he u hc (k + 1)) (B := sobolevInclusion he u hc k) fun _ => rfl

variable [ConnectedSpace Y] (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hc : IsCriticalPoint he u q c)

/-- The derivative commutes with the inclusions. -/
theorem sobolevInclusion_sobolevDerivative {k : ℕ} (v : SobolevTangent he u hc.1 (k + 1 + 1)) :
    sobolevInclusion he u hc.1 k (sobolevDerivative hu hu0 hq hc (k + 1) v) =
      sobolevDerivative hu hu0 hq hc k (sobolevInclusion he u hc.1 (k + 1) v) := by
  refine denseRange_toSobolev.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun v => ?_
  rw [sobolevDerivative_toSobolev, sobolevInclusion_toSobolev, sobolevInclusion_toSobolev,
    sobolevDerivative_toSobolev]

/-- The derivative of the vector field on the quotient by gauge, from `T_(k+3/2)` to
`T_(k+1/2)`. -/
def halfDerivative (k : ℕ) : HalfTangent he u hc.1 (k + 1) →L[ℝ] HalfTangent he u hc.1 k :=
  Halfway.map (sobolevInclusion_sobolevDerivative hu hu0 hq hc)

/-- **Non-degenerate critical points**: zero is not in the spectrum of the derivative of the vector
field from `T_(k+3/2)` to `T_(k+1/2)`. -/
theorem isNondegenerate_iff_halfOrder (k : ℕ) : IsNondegenerate he u q c ↔
    0 ∉ complexSpectrum (halfDerivative hu hu0 hq hc k) (halfInclusion he u hc.1 k) := by
  rw [zero_notMem_complexSpectrum]
  refine ⟨fun h => ?_, fun h => ⟨hc, fun v hv h1 => ?_⟩⟩
  · have h1 (k : ℕ) := zero_notMem_complexSpectrum.1 ((isNondegenerate_iff hu hu0 hq hc k).1 h)
    exact Halfway.map_bijective (sobolevInclusion_sobolevDerivative hu hu0 hq hc) (h1 _) (h1 _)
  · have h2 := (sobolevDerivative_toSobolev hu hu0 hq hc (k := k + 1) ⟨v, hv⟩).trans
      (toSobolev_eq_zero h1)
    have h3 := Halfway.map_mk (sobolevInclusion_sobolevDerivative hu hu0 hq hc)
      (toSobolev he u hc.1 (k + 1 + 1) ⟨v, hv⟩)
    rw [h2, map_zero] at h3
    have h4 := Halfway.apply_eq_zero ((injective_iff_map_eq_zero _).1 h.1 _ h3)
    rw [sobolevInclusion_toSobolev] at h4
    exact (toSobolev_eq_zero_iff hu hu0 hq hc).1 h4

end RefinedNotions.Monopole
