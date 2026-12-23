/-
The image of a vertical arc under an embedding of marked surfaces.
-/
import Canon.Skein.VerticalArc
import Canon.Lemmas.Skein.MullerEmbedding

/-!
# The image of a vertical arc under an embedding of marked surfaces

An embedding of marked surfaces `j : S → S'` acts on the thickened surfaces by
`(x, t) ↦ (j x, t)`: it keeps the heights and sends vertical segments to vertical segments.  So
the image of a vertical arc is a vertical arc, between the images of the two end points, with
the same heights and the same labels.

## Main statements

* `Skein.StatedTangle.IsVerticalArc.mapEmbedding`: the image of a vertical arc is a vertical
  arc.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.StatedTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {P : Set S} {P' : Set S'}
  {j : S → S'} {L : Type*}

/-- **The image of a vertical arc under an embedding of marked surfaces is a vertical arc**: it
runs from the point over the image of the first end point to the point over the image of the
second one, at the same heights and with the same labels. -/
theorem IsVerticalArc.mapEmbedding (h : IsMarkedEmbedding o o' P P' j) {T : StatedTangle I P L}
    {p₁ p₂ : S × ℝ} {ε₁ ε₂ : L} (hT : T.IsVerticalArc p₁ p₂ ε₁ ε₂) :
    (T.mapEmbedding h).IsVerticalArc (j p₁.1, p₁.2) (j p₂.1, p₂.2) ε₁ ε₂ := by
  obtain ⟨a, ha, hT1, hvert, hmono, hinj, rfl, rfl⟩ := hT
  have hc : (fun i : Fin 0 => Prod.map j (id : ℝ → ℝ) ∘ (i.elim0 : ℝ × ℝ → S × ℝ)) =
      fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S' × ℝ) := funext fun i => i.elim0
  have ha' := h.isTangleParam ha
  have hT1' := mapEmbedding_eq_of_eq h hT1
  rw [hc] at ha' hT1'
  refine ⟨Prod.map j (id : ℝ → ℝ) ∘ a, ha', hT1', fun t ht s hs => ?_, fun t ht => hmono t ht,
    fun t ht t' ht' e => hinj ht ht' (h.injective e), rfl, rfl⟩
  exact congrArg j (hvert t ht s hs)

end Skein.StatedTangle
