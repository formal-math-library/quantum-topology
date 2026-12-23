/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CrossCapPicture
import Canon.Lemmas.Skein.Wall.RibbonBox

/-!
# The standard cap is isotopic to the cap of the crossing

A stated tangle which is the standard cap `Skein.endCap` in the half-ball of a chart at the
boundary of a surface is isotopic to the stated tangle which has the cap `Skein.crossCap` of the
crossing of two strands in its place.  The isotopy is one move of the ribbon of the cap
(`Skein.isRibbonMove_capMove`) in the chart `Skein.twistBox` of the crossing, in which both caps
are graphs over the same coordinate.

## Main statements

* `Skein.StatedTangle.exists_isotopicB_crossCap`: the isotopy, with the states carried along.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.StatedTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {L : Type*}

/-- **The standard cap is isotopic to the cap of the crossing.**  Let the stated tangle `C` be
the standard cap in the half-ball of a chart `ψ × f` at the boundary of a surface.  Then `C` is
isotopic to a stated tangle with the same states which is the cap of the crossing in the
half-ball and coincides with `C` outside it. -/
theorem exists_isotopicB_crossCap [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {C : StatedTangle I (I.boundary S) L}
    (hC : C.1.1 ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endCap ∩ standardHalfBall)) :
    ∃ CX : StatedTangle I (I.boundary S) L, C.IsotopicB CX ∧
      CX.1.1 = C.1.1 \ Prod.map ψ f '' standardHalfBall ∪
        Prod.map ψ f '' (crossCap ∩ standardHalfBall) ∧ CX.1.2 = C.1.2 := by
  have hloc : ∀ z ∈ capMoveRegion, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
      (I.prod 𝓘(ℝ, ℝ)) ∞ (twistBox ψ f) z := fun z hz =>
    hψ.isLocalDiffeomorphAt_twistBox hf (by linarith [hz.2.1])
  have hsub : capMoveRegion ⊆ {z : EuclideanSpace ℝ (Fin 2) × ℝ | -26 ≤ z.1 0 ∧ z.1 0 ≤ 22} :=
    fun z hz => ⟨hz.1.le, by linarith [hz.2.1]⟩
  have hinj : InjOn (twistBox ψ f) capMoveRegion := (hψ.injOn_twistBox hf).mono hsub
  obtain ⟨CX, hiso, hset, hends⟩ := StatedTangle.exists_isotopicB_of_isRibbonMove hloc hinj
    isRibbonMove_capMove C (hψ.inter_image_twistBox hf hC)
  exact ⟨CX, hiso, hset.trans (hψ.diff_union_image_capMove hf hC), hends⟩

end Skein.StatedTangle
