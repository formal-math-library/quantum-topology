import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.Corners
import Canon.Lemmas.Surface.IdealRealization.ExchangeUnique
import Canon.Published3.Surface.Flip

/-!
# Proper exchanges

The computation of the Donaldson–Thomas transformation of a surface runs through ideal
triangulations without self-folded triangles, each obtained from the one before by an exchange with
a straight new diagonal.  These exchanges are the flips between such triangulations, up to isotopy.

## Main results

* `Published3.Links.ProperExchange.isFlip`: proper exchanges are flips.
* `Published3.Links.ProperExchange.exists_isProperExchange`: flips are isotopic to proper exchanges.
-/

open Surface GarsideBaxter.DonaldsonThomas

namespace Published3.Links.ProperExchange

variable {K F E : Type*} [TopologicalSpace K] {P : Finset K} [DecidableEq F]
  {T T' : IdealTriangulation ↥((P : Set K)ᶜ) F E}

/-- **Proper exchanges** are flips to triangulations without self-folded triangles. -/
theorem isFlip (h : IsProperExchange T T') : IsFlip T T' ∧ ∀ f, Function.Injective (T'.side f) := by
  obtain ⟨f₁, f₂, k₁, k₂, hf, hd, rfl, h⟩ := h
  exact ⟨⟨f₁, k₁, f₂, k₂, hf, T.isDiagonalExchange_diagonalExchange hf hd⟩, h⟩

/-- **Flips** to triangulations without self-folded triangles are isotopic to proper exchanges. -/
theorem exists_isProperExchange (h : IsFlip T T') (h' : ∀ f, Function.Injective (T'.side f)) :
    ∃ T'', IsProperExchange T T'' ∧ T''.side = T'.side ∧ T''.IsIsotopic T' (Equiv.refl E) := by
  obtain ⟨f₁, k₁, f₂, k₂, hf, hT⟩ := h
  have hside : (T.diagonalExchange hf hT.2.1).side = T'.side := hT.2.2.1.symm
  exact ⟨_, ⟨f₁, f₂, k₁, k₂, hf, hT.2.1, rfl, fun f => by rw [hside]; exact h' f⟩, hside,
    (T.isDiagonalExchange_diagonalExchange hf hT.2.1).isIsotopic hT⟩

end Published3.Links.ProperExchange
