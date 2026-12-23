import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SpectrumPoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StackMap

/-!
# The map that a point defines

A point of a quotient stack with values in an algebra is a map from the spectrum of the algebra.
Every chart is the image of a chart of the spectrum of its algebra of functions.

## Main definitions

* `WebsterWilliamson.QuotientStack.Map.ofPoint`: the map of a point.

## Main results

* `WebsterWilliamson.QuotientStack.exists_chartMap_ofPoint`: charts are images.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k L : Type} [Field k] [CommRing L] [Algebra k L] {S : QuotientStack k}

/-- The map from the spectrum of an algebra that a point with values in the algebra defines. -/
def Map.ofPoint (x : S.Points L) : Map (spectrum k L) S where
  onGroup _ _ _ := 1
  onPoints (f : L →ₐ[k] _) := mapPoint f x
  onGroup_mapGroup _ _ := (map_one _).symm
  onPoints_mapPoint f (g : L →ₐ[k] _) := mapPoint_comp f g x
  onPoints_smul _ _ := (one_smul _ _).symm

theorem IsSmooth.ofPoint {x : S.Points L} (hx : IsSmooth x) : (Map.ofPoint x).IsSmooth := by
  intro A _ _ (u : L →ₐ[k] A) hu B _ _ I hI y f g h
  obtain ⟨f₀, g', h₁, h₂, h₃⟩ := hx B I hI y (f.comp u) g (by rwa [mapPoint_comp])
  obtain ⟨f', _, h₄, _, h₅⟩ := hu B I hI f₀ f 1 h₁.symm
  replace h₅ : f'.comp u = f₀ := h₅
  refine ⟨f', g', h₄, h₂, ?_⟩
  rw [← h₃, ← h₅, mapPoint_comp]
  rfl

variable [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]

/-- A chart is the image of a chart of the spectrum of its algebra of functions. -/
theorem exists_chartMap_ofPoint (p : Chart S F) :
    ∃ p₀ : Chart (spectrum k p.ring) F, (chartMap p.isSmooth.ofPoint).obj p₀ = p := by
  have h {x : S.Points p.ring} (hx : IsSmooth x) (e : x = p.point) :
      Chart.mk p.ring x hx p.level = p := by
    subst e
    rfl
  exact ⟨Chart.mk p.ring (S := spectrum k p.ring) (AlgHom.id k p.ring) isSmooth_spectrum p.level,
    h (p.isSmooth.ofPoint isSmooth_spectrum) (mapPoint_id p.point)⟩

end WebsterWilliamson.QuotientStack
