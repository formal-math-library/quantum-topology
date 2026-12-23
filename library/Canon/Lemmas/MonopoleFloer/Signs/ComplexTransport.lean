/-
The signs of isomorphisms between continuations which have complex signs.
-/
import Canon.Lemmas.MonopoleFloer.Signs.SlightTurns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Transport
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Stretch

/-!
# Isomorphisms of continuations and complex signs

An isomorphism of four-manifolds with cylindrical ends which is flat far out carries the monopoles
of one continuation to those of the other, with a common sign.  If it turns the frames slightly or
not at all, then it keeps complex signs.  So this common sign is the product of the complex signs of
the two continuations.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.hasSign_of_isComplexSign`
-/

open scoped Manifold ContDiff
open Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The identity turns the frames slightly. -/
theorem SpinTurn.isSlight_one {M : Type*} [TopologicalSpace M] : (1 : SpinTurn M).IsSlight := by
  obtain ⟨O, hO, h⟩ := SpinTurn.exists_isSlight
  exact h fun _ => mem_of_mem_nhds hO

namespace SpincBundle.Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [MeasurableSpace M'] [BorelSpace M'] [BoundarylessManifold I' M']
  [T2Space M'] [SigmaCompactSpace M'] {T' : MetricFrame I' M' 4} {S' : SpincBundle T'}
  {F : S'.Transport S} {N N' : CountedDatum} {W : S.Continuation N N'} {W' : S'.Continuation N N'}
  {η : ∀ k, (Continuation.slices N N' k).Slice → Circle}

/-- **The sign of an isomorphism** is the product of the signs of the continuations. -/
theorem IsFlat.hasSign_of_isComplexSign (h : F.IsFlat W' W η) (hF : F.rotation.IsSlight)
    (hI : ∀ u, S.pairs.IsSmooth u → S.pairs.IsSmooth fun x => pairI (u x))
    (hI' : ∀ u, S'.pairs.IsSmooth u → S'.pairs.IsSmooth fun x => pairI (u x)) {e e' : ℤˣ}
    (he : W.IsComplexSign e) (he' : W'.IsComplexSign e') : F.HasSign W' W (e * e') := by
  obtain ⟨ρ, o, σ, hσ, c⟩ := he
  obtain ⟨ρ', o', σ', hσ', c'⟩ := he'
  obtain ⟨ε, hε, a, b, ha, hb, h1⟩ := h.exists_hasSign_isMultiple hσ hσ'
  obtain ⟨A, hA⟩ := W.exists_isPairI hI h.otherMetric
  obtain ⟨A', hA'⟩ := W'.exists_isPairI hI' 1
  let x (k) : (Continuation.slices N N' k).ComplexTerm := Classical.arbitrary _
  have h𝒟 := (σ.areCoherent.orientsMoving fun k => .inr (x k)).isOperatorClass h.otherMetric
  obtain ⟨p, q, K, hK, i⟩ := h𝒟.exists_isInvertible
  have h2 := h.isMultiple_complexSigns hb hF ha rfl hA hA' hI hI' h𝒟 K hK i
  have h3 := h.comp_comp_mem_operators ha hb rfl hK
  rw [← corner_carried] at h3
  have h4 : (fun k => h.turn k • (.inr (x k) : (Continuation.slices N N' k).Label)) =
    fun k => .inr (h.turn k • x k) := rfl
  have h5 := c' (fun k => h.turn k • x k) 1 A' hA' (carried a b K) (h4 ▸ h3)
    (isInvertible_carried i)
  have h6 := h1 _ K hK i
  have h7 := c x _ A hA K hK i
  have h8 := ((σ.areCoherent.orientsMoving fun k => .inr (x k)).orients h.otherMetric).mul_self hK i
  rw [h4] at h6
  have h9 := h6.symm.trans (h5.trans (congrArg ((e' : ℤ) * ·) (h2.trans (one_mul _))))
  rw [h7] at h8 h9
  set s : ℤ := complexSigns A (pairI.compLpL 2 T.volume) K
  have h10 : ε = e * e' := by
    refine Units.ext ?_
    push_cast
    have h11 : (e : ℤ) * e = 1 := Int.units_coe_mul_self e
    linear_combination (e * s) * h9 - (ε - e * e') * h8 - e * e' * s ^ 2 * h11
  exact h10 ▸ hε

end SpincBundle.Transport

end FurtherProofs.MonopoleKnot
