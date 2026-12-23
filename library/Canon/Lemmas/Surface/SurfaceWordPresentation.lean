import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.FiniteCover

/-!
# The relator of a closed surface

The word `∏ᵢ aᵢ bᵢ aᵢ⁻¹ bᵢ⁻¹` is the only relator of the fundamental group of a closed oriented
surface of genus `g`.

## Main results

* `FlatConnection.nonempty_fundamentalGroup_mulEquiv`
-/

namespace FlatConnection

/-- **The fundamental group of a closed oriented surface** of genus `g` has the generators `aᵢ`,
`bᵢ` and the one relator `surfaceWord g`. -/
theorem nonempty_fundamentalGroup_mulEquiv {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (x : S) :
    Nonempty (FundamentalGroup S x ≃* PresentedGroup {FreeGroup.mk (surfaceWord g)}) := by
  obtain ⟨e⟩ := GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x
  obtain ⟨f⟩ := FurtherTheory.Faithful.nonempty_surfaceGroup_mulEquiv g
  exact ⟨e.trans f⟩

end FlatConnection
