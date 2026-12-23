/-
Generic properties of the paths of two families, as properties for all pairs of families.
-/
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleChoice.Basic
import Canon.Lemmas.FloerAnalysis.TRI.Assembly.Core

/-!
# Generic properties of one pair of families

A generic property of the paths of two families of a multi-diagram is one of the paths of all pairs
of families that says nothing of the others.  So finitely many generic properties of different pairs
can be asked of all paths at once.

## Main result

* `RefinedNotions.holdsForGenericPath_imp`: the property for all pairs.
-/

open HeegaardFloer FloerAnalysis

namespace RefinedNotions

/-- A property of generic paths of two of the families, for all pairs of families. -/
theorem holdsForGenericPath_imp {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
    {i₀ j₀ : Fin N} {h₀ : i₀ ≠ j₀} {P : D.PathOn → Prop}
    (hP : (Δ.pairData i₀ j₀ h₀).HoldsForGenericPath P) (i j : Fin N) (hij : i ≠ j) :
    (Δ.pairData i j hij).HoldsForGenericPath fun J => i = i₀ → j = j₀ → P J := by
  by_cases h : i = i₀ ∧ j = j₀
  · obtain ⟨rfl, rfl⟩ := h
    obtain ⟨G, hG, hd, hGP⟩ := hP
    exact ⟨G, hG, hd, fun J hJ _ _ => hGP J hJ⟩
  · exact HS.holdsForGenericPath_of_forall _ fun J h₁ h₂ => absurd ⟨h₁, h₂⟩ h

end RefinedNotions
