/-
The static fields of a plug for all bounded lifts of the generators.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFieldsExist
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FiniteLifts
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic

/-!
# The static fields of all bounded lifts

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.holds_isStill_stillField`
-/

open FloerAnalysis HeegaardFloer Set SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}
  {E : AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L w : ℝ}
  {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} {A : ℕ → Set Y}
  {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **All bounded lifts of the generators have static fields** in all fine fields. -/
theorem IsAligning.holds_isStill_stillField (hA : IsAligning F w A P ν ε δ δ₀)
    (hD : IsPlugDiagram E.upper E.lower c T) (hw : 0 < w) (n₀ : ℕ) :
    HoldsForFineFields F w A P ν ε δ fun η N => ∀ (x : E.Generator) u, IsEndLabel P n₀ x u →
      N.IsStill η u.1 (N.stillField η u.1) := by
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  let J : Set (E.Generator × (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)) :=
    {l | ∀ j, P j (l.2 j) ∈ points l.1.1 ∧ |l.2 j| ≤ n₀}
  have : Finite J := ((finite_univ.biUnion fun (x : E.Generator) _ => (finite_singleton x).prod
    (finite_lifts hA.isCollar hw hA.pos x.1 n₀)).subset fun l hl => mem_biUnion (mem_univ l.1)
      ⟨rfl, hl⟩).to_subtype
  refine (hA.holds_isStill hD hw (x := fun l : J => l.1.1.1) (x' := fun l => l.1.2)
    (fun l => ⟨l.1.1.2.2, l.1.1.2.1⟩) fun l j => (l.2 j).1).mono fun η N _ ⟨G, hG⟩ x u hu => ?_
  exact Classical.epsilon_spec (p := N.IsStill η u.1) ⟨_, hG ⟨(x, u.1), hu.1⟩⟩

end SeibergWitten.HeegaardPlug
