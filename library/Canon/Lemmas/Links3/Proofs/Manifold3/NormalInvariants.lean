/-
Normalised invariants of closed Seifert spaces, in the proofs and officially.
-/
import Canon.Lemmas.Links3.Proofs.Manifold3.SeifertSymbol
import Canon.Published3.Seifert.OrbifoldEulerCharacteristic

/-!
# Normalised invariants

The classification of the groups of closed Seifert spaces calls invariants normal when
`0 < β_i < α_i` and the base is a closed orbifold that is not spherical. It does not ask the pairs
to be coprime, as they are for every Seifert space. With coprime pairs this is the official
condition on the symbol together with an Euler characteristic of the base that is not positive.

## Main results

* `Published3.Links.SeifertSymbol.isNormal_iff`
-/

open LowDimensionalTopology.ClosedFibred

namespace Published3.Links.SeifertSymbol

/-- **Normalised invariants** with coprime pairs. The condition on the genus says that a base that
is not orientable has a crosscap. -/
theorem isNormal_iff (I : Invariants) (h : ∀ i, IsCoprime (I.mult i : ℤ) (I.twist i)) :
    I.IsNormal ↔ (toSymbol I).IsNormalised ∧ (I.orientable = false → I.genus ≠ 0) ∧
      Seifert.orbifoldEulerChar I.orientable I.genus 0 I.mult ≤ 0 := by
  have h1 : (toSymbol I).IsNormalised ↔ ∀ i, 0 < I.twist i ∧ I.twist i < I.mult i := by
    simp [Manifold3.SeifertSymbol.IsNormalised, toSymbol, h]
  have h2 : Seifert.orbifoldEulerChar I.orientable I.genus 0 I.mult ≤ 0 ↔
      ∑ i, (I.mult i : ℚ)⁻¹ + 2 ≤
        NormalSurfaces.SeifertClass.genCount I.orientable I.genus I.card := by
    have e : ∑ i, ((I.mult i : ℚ)⁻¹ - 1) = ∑ i, (I.mult i : ℚ)⁻¹ - I.card := by simp
    rw [Seifert.orbifoldEulerChar, e]
    cases I.orientable <;> simp <;> constructor <;> intro h <;> linarith
  rw [h1, h2]
  exact ⟨fun h => ⟨h.range, h.crosscap, h.char_le⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

end Published3.Links.SeifertSymbol
