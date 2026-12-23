import Canon.MarkedSurface.BandGraph.Loop

/-!
# Parametrisations of essential loops

A parametrisation of an essential loop is a simple loop that does not contract off the marked
points, so it is neither a contractible loop nor has a kink.

## Main results

* `MarkedSurface.EssentialLoop.IsParametrisation.not_nullhomotopic`
-/

open Set
open scoped Manifold

namespace MarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [T2Space S]
  {M : Finset S}

/-- A parametrisation of an essential loop does not contract off the marked points: it differs
from the parametrisation that shows its image essential by a change of parameter. -/
theorem EssentialLoop.IsParametrisation.not_nullhomotopic {ℓ : EssentialLoop I M}
    {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})} (h : ℓ.IsParametrisation ζ) :
    ¬ ζ.Nullhomotopic := by
  obtain ⟨hinj, ⟨f, hf, hfr, hoff, hess⟩, -⟩ := h
  have hζ : Function.Injective fun z => (ζ z).1 := Subtype.val_injective.comp hinj
  have hmem : ∀ z, ∃ w, (ζ w).1 = f z := fun z => hfr.subset ⟨z, rfl⟩
  choose e he using hmem
  have hcont : Continuous e :=
    (((continuous_subtype_val.comp ζ.continuous).isClosedEmbedding hζ).isEmbedding.isInducing
      ).continuous_iff.2 (f.continuous.congr fun z => (he z).symm)
  intro hnull
  exact hess ⟨fun z => ⟨f z, (hoff z).1⟩, f.continuous.subtype_mk _⟩ (fun _ => rfl)
    (by
      have := hnull.comp_left (⟨e, hcont⟩ : C(Circle, Circle))
      have heq : (⟨fun z => ⟨f z, (hoff z).1⟩, f.continuous.subtype_mk _⟩ :
          C(Circle, {x : S // x ∉ (↑M : Set S)})) = ζ.comp ⟨e, hcont⟩ :=
        ContinuousMap.ext fun z => Subtype.ext (he z).symm
      exact heq.symm ▸ this)

end MarkedSurface
