import Canon.Lemmas.Links3.Proofs.Seifert.MarkedPresentation
import Canon.Manifold3.SeifertInvariants.Proofs.MarkedPresentation.Exists

/-!
# Marked generators exist

Every closed Seifert fibration with invariants has official marked generators at some regular fibre.

## Main results

* `exists_isMarkedPresentation`: the existence.
-/

open Manifold3 NormalSurfaces Published3.Seifert
open scoped Manifold

namespace Published3.Links.MarkedPresentation

/-- **Every closed Seifert fibration with invariants has official marked generators.** -/
theorem exists_isMarkedPresentation {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {S : SeifertFibration M} {o : Manifold.Orientation (𝓡 3) M} {q : SeifertSymbol}
    (h : S.HasInvariants o q) :
    ∃ (r : ℕ) (p : Fin r → ℕ × ℤ) (m : Marks S q.orientableBase q.genus r),
      q.pairs = Finset.univ.val.map p ∧ IsMarkedPresentation o m.1 q.b p m.2 :=
  let ⟨r, α, β, h1, ⟨D⟩⟩ := SeifertClass.exists_markedPresentation h
  ⟨r, fun i => (α i, β i), marks D, h1, isMarkedPresentation_marks (h1 ▸ h) D⟩

end Published3.Links.MarkedPresentation
