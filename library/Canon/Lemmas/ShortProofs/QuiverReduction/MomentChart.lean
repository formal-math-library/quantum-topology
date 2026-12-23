/-
The chart of the open locus of a quiver that respects the moment maps.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.ChartMoment
import Canon.Lemmas.ShortProofs.QuiverReduction.LoopDeterminant

/-!
# The chart that respects the moment maps

The chart `momentChart` of `O(M_fr(Q, d)°)` is the localisation at the product `δ` of the
determinants of the loops.

## Main results

* `ShortProofs.QuiverReduction.isMomentChart_momentChart`: the chart has these properties.
* `ShortProofs.QuiverReduction.loopDeterminant_mem`: `δ` is invariant.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver QuiverFrobenius ReductiveDatum

namespace ShortProofs.QuiverReduction

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} [DecidableEq Q.I₀] [Fintype Q.I₁]

/-- The chart on a twisted function. -/
theorem momentChart_locusTwist (z : FramedLocusRing ℂ Q d) :
    momentChart Q d (locusTwist z) = locusChart z := by
  rw [momentChart, AlgHom.comp_apply, locusTwist_locusTwist]

/-- The chart on the product of the determinants of the loops. -/
theorem momentChart_loopDeterminant :
    momentChart Q d (loopDeterminant Q d) = locusChart (loopDeterminant Q d) := by
  rw [momentChart, AlgHom.comp_apply, locusTwist_loopDeterminant]

/-- The chart respects stability. -/
theorem isStablePoint_comp_momentChart [Fintype Q.I₀] (θ : Q.I₀ → ℤ)
    (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) :
    FramedCoordinateRing.IsStablePoint θ x ↔
      FramedLocusRing.IsStablePoint θ (x.comp (momentChart Q d)) := by
  have e : x.comp (momentChart Q d) = (x.comp locusChart).comp locusTwist := AlgHom.ext fun z => by
    simp only [AlgHom.comp_apply, momentChart]
  have e' : ((x.comp locusChart).comp locusTwist).comp locusTwist = x.comp locusChart :=
    AlgHom.ext fun z => by simp only [AlgHom.comp_apply, locusTwist_locusTwist]
  rw [isStablePoint_comp_locusChart, e]
  refine ⟨isStablePoint_comp_locusTwist, fun h => ?_⟩
  have h' := isStablePoint_comp_locusTwist h
  rwa [e'] at h'

/-- A homomorphism from `O(M_fr(Q, d)°)` that respects the actions, the moment maps and stability
and is the localisation at the product `δ` of the determinants of the loops. -/
structure IsMomentChart [Fintype Q.I₀] [LinearOrder Q.I₁]
    (χ : FramedLocusRing ℂ Q d →ₐ[ℂ] FramedCoordinateRing ℂ Q d) : Prop where
  injective : Function.Injective χ
  equivariant : ∀ w h z, χ (((FramedLocusRing.action Q d).atVertex w).act h z) =
    ((FramedCoordinateRing.action Q d).atVertex w).act h (χ z)
  momentMap : ∀ v, (FramedLocusRing.momentMap ℂ Q d v).map χ =
    FramedCoordinateRing.momentMap ℂ Q d v
  isUnit : IsUnit (χ (loopDeterminant Q d))
  surj : ∀ z, ∃ w n, χ (loopDeterminant Q d) ^ n * z = χ w
  gen_mem : ∀ a, Q.doubledSource a ≠ Q.doubledTarget a → ∀ i j,
    FramedCoordinateRing.gen ℂ Q d a i j ∈ χ.range
  stable : ∀ (θ : Q.I₀ → ℤ) (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ),
    FramedCoordinateRing.IsStablePoint θ x ↔ FramedLocusRing.IsStablePoint θ (x.comp χ)

/-- **The chart respects the moment maps and inverts `δ`.** -/
theorem isMomentChart_momentChart [Fintype Q.I₀] [LinearOrder Q.I₁] :
    IsMomentChart (momentChart Q d) := by
  refine ⟨momentChart_injective, fun w h z => ?_, map_momentMap, ?_, fun z => ?_,
    fun a ha i j => ?_, isStablePoint_comp_momentChart⟩
  · rw [momentChart, AlgHom.comp_apply, AlgHom.comp_apply, locusTwist_equivariant]
    exact locusChart_equivariant w h _
  · rw [momentChart_loopDeterminant]
    exact isUnit_locusChart_loopDeterminant
  · obtain ⟨w, n, h⟩ := exists_locusChart_eq z
    exact ⟨locusTwist w, n, by rw [momentChart_loopDeterminant, momentChart_locusTwist, h]⟩
  · obtain ⟨w, h⟩ := gen_mem_range_locusChart ha i j
    exact ⟨locusTwist w, (momentChart_locusTwist w).trans h⟩

/-- **There is a chart that respects the moment maps.** -/
theorem exists_isMomentChart [Fintype Q.I₀] [LinearOrder Q.I₁] :
    ∃ χ : FramedLocusRing ℂ Q d →ₐ[ℂ] FramedCoordinateRing ℂ Q d, IsMomentChart χ :=
  ⟨_, isMomentChart_momentChart⟩

end ShortProofs.QuiverReduction

end
