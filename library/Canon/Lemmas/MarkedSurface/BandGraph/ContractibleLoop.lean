/-
Essential loops of a surface whose marked points lie on the boundary.
-/
import Canon.Lemmas.MarkedSurface.BandGraph.EssentialLoopCurve
import Canon.Lemmas.TopManifold.CollarInterior

/-!
# Essential loops of a surface without punctures

When all marked points lie on the boundary of a compact surface, a loop in the interior is
contractible in their complement if and only if it is contractible in the surface: a contraction
is pushed off the boundary along a collar.

## Main results

* `MarkedSurface.isEssentialLoopCurve_iff_of_subset_boundary`.
-/

open Set TopManifold
open scoped Manifold

namespace MarkedSurface

/-- Without punctures the essential loops are the simple closed curves in the interior that are not
contractible in the surface. -/
theorem isEssentialLoopCurve_iff_of_subset_boundary {n : ℕ} [NeZero n] {S : Type*}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace n) S] [CompactSpace S] [T2Space S]
    {M : Finset S} (hM : (↑M : Set S) ⊆ (𝓡∂ n).boundary S) {L : Set S} :
    IsEssentialLoopCurve (𝓡∂ n) M L ↔ ∃ f : C(Circle, S), Function.Injective f ∧ range f = L ∧
      (∀ z, f z ∉ (𝓡∂ n).boundary S) ∧ ¬ f.Nullhomotopic := by
  constructor
  · rintro ⟨f, hf, hL, hoff, hnull⟩
    refine ⟨f, hf, hL, fun z => (hoff z).2, fun h => ?_⟩
    obtain ⟨G, hG0, hG1, hG⟩ := exists_push_off_boundary
      (isTopologicalManifold_of_compactSpace (n := n) (X := S) fun x =>
        ⟨chartAt (EuclideanHalfSpace n) x, mem_chart_source _ x⟩)
    rw [boundary_eq_modelBoundary] at hG1 hG
    let r : C(S, ↥((↑M : Set S)ᶜ)) := ⟨fun x => ⟨G (x, 1), fun h => hG1 x (hM h)⟩, by fun_prop⟩
    let g : C(Circle, ↥((↑M : Set S)ᶜ)) := ⟨fun z => ⟨f z, (hoff z).1⟩, by fun_prop⟩
    have hg : g.Homotopic (r.comp f) := ⟨
      { toFun := fun p => ⟨G (f p.2, p.1), fun h => hG _ (hoff p.2).2 p.1 (hM h)⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun z => Subtype.ext (hG0 _)
        map_one_left := fun z => rfl }⟩
    obtain ⟨y, hy⟩ := h.comp_right r
    exact hnull g (fun z => rfl) ⟨y, hg.trans hy⟩
  · rintro ⟨f, hf, rfl, hoff, h⟩
    exact .of_not_nullhomotopic f hf (fun z => ⟨fun hz => hoff z (hM hz), hoff z⟩) h

end MarkedSurface
