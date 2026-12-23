/-
Balls and caps under injective maps.
-/
import Canon.Lemmas.Riemannian.Elliptisation.NecksCaps.Cap

/-!
# Balls and caps under injective maps

* `NecksCaps.IsBallWith.image`, `NecksCaps.IsPuncturedWith.image`: balls and caps in a space go to
  balls and caps under maps into a Hausdorff space that are continuous and injective on them.
-/

open Set Topology

noncomputable section

namespace NecksCaps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {K A : Set X}
  {f : X → Y}

/-- A ball goes to a ball under a continuous map which is injective on it. -/
theorem IsBallWith.image {F : Type*} [NormedAddCommGroup F] [ProperSpace F]
    (h : IsBallWith F K A) (hf : ContinuousOn f K) (hinj : InjOn f K) :
    IsBallWith F (f '' K) (f '' A) := by
  obtain ⟨b, hb, rfl, rfl⟩ := h
  have : CompactSpace (Metric.closedBall (0 : F) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨f ∘ b, ((hf.comp_continuous hb.continuous fun q => mem_range_self q).isClosedEmbedding
    fun p q hpq => hb.injective (hinj (mem_range_self p) (mem_range_self q) hpq)).isEmbedding,
    range_comp f b, range_comp f _⟩

/-- A cap goes to a cap under a continuous map which is injective on it. -/
theorem IsPuncturedWith.image {F Q : Type*} [NormedAddCommGroup F] [TopologicalSpace Q]
    [CompactSpace Q] (h : IsPuncturedWith Q F K A) (hf : ContinuousOn f K) (hinj : InjOn f K) :
    IsPuncturedWith Q F (f '' K) (f '' A) := by
  obtain ⟨i, e, hi, he, rfl, rfl⟩ := h
  have : CompactSpace ((i '' Metric.ball 0 1)ᶜ : Set Q) :=
    isCompact_iff_compactSpace.1 (hi.isOpenMap _ Metric.isOpen_ball).isClosed_compl.isCompact
  refine ⟨i, f ∘ e, hi, ((hf.comp_continuous he.continuous fun q => mem_range_self q)
    |>.isClosedEmbedding fun p q hpq =>
      he.injective (hinj (mem_range_self p) (mem_range_self q) hpq)).isEmbedding,
    range_comp f e, image_comp f e _⟩

end NecksCaps
