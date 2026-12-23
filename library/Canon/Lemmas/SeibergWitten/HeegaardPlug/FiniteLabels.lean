/-
Bounded labels of all generators of a diagram.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FiniteLifts

/-!
# Finitely many labels

A diagram has finitely many generators, and each of them has finitely many labels of a given size.

## Main result

* `SeibergWitten.HeegaardPlug.finite_setOf_isEndLabel`
-/

open FloerAnalysis HeegaardFloer Manifold Set
open scoped ContDiff Manifold

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}
  {E : AnalyticDiagram o}
  {c : OpenPartialHomeomorph E.Surface ℂ} {thin : ℕ → Set (E.Surface × ℝ)} {T L w : ℝ}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **There are finitely many labels** of a given size. -/
theorem finite_setOf_isEndLabel (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) (n₀ : ℕ) :
    {l : E.Generator × EndLabel (E.genus + 1 - 1) | IsEndLabel P n₀ l.1 l.2}.Finite := by
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  exact (finite_univ.biUnion fun (x : E.Generator) _ => (finite_singleton x).prod
    ((finite_lifts hA.isCollar hw hA.pos x.1 n₀).prod (finite_Iic n₀))).subset
      fun l hl => mem_biUnion (mem_univ l.1) ⟨rfl, hl⟩

end SeibergWitten.HeegaardPlug
