/-
Seifert invariants over an aspherical base.
-/
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Descent
import Canon.Lemmas.Links3.Proofs.Manifold3.SeifertSymbol
import Canon.Published3.Seifert.BaseCharacteristic

/-!
# Seifert invariants over an aspherical base

The proofs on the groups of closed Seifert spaces ask of the invariants that the pairs be normalised
and that the characteristic of the base be not positive, `LowDimensionalTopology.ClosedFibred.IsAdmissible`.
They do not ask that the numbers of a pair be coprime.  For coprime pairs this is the official
notion `Published3.Seifert.HasAsphericalBase`.

## Main result

* `Published3.Links.AsphericalBase.hasAsphericalBase_iff`
-/

open LowDimensionalTopology.ClosedFibred

namespace Published3.Links.AsphericalBase

/-- **Invariants over an aspherical base** are the admissible ones with coprime pairs. -/
theorem hasAsphericalBase_iff (I : Invariants) :
    Seifert.HasAsphericalBase (SeifertSymbol.toSymbol I) ↔
      IsAdmissible I.orientable I.genus I.mult I.twist ∧
        ∀ i, IsCoprime (I.mult i : ℤ) (I.twist i) := by
  have hn : (SeifertSymbol.toSymbol I).IsNormalised ↔
      ∀ i, 0 < I.twist i ∧ I.twist i < I.mult i ∧ IsCoprime (I.mult i : ℤ) (I.twist i) := by
    simp [Manifold3.SeifertSymbol.IsNormalised, SeifertSymbol.toSymbol]
  have hc : Seifert.baseCharacteristic (SeifertSymbol.toSymbol I) ≤ 0 ↔
      ∑ i, (I.mult i : ℚ)⁻¹ + 2 ≤
        NormalSurfaces.SeifertClass.genCount I.orientable I.genus I.card := by
    have hs : ∑ i, ((((SeifertSymbol.toSymbol I).pairs.toList.get i).1 : ℚ)⁻¹ - 1) =
        ∑ i, (I.mult i : ℚ)⁻¹ - I.card := by
      refine (Fin.sum_univ_fun_getElem _ fun p : ℕ × ℤ => (p.1 : ℚ)⁻¹ - 1).trans ?_
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList, SeifertSymbol.toSymbol,
        Multiset.map_map]
      exact (Finset.sum_sub_distrib ..).trans (by simp)
    have hg : ((NormalSurfaces.SeifertClass.genCount I.orientable I.genus I.card : ℕ) : ℚ) =
        I.card + (if I.orientable then 2 else 1) * I.genus := by
      cases I.orientable <;> simp [mul_comm]
    rw [Seifert.baseCharacteristic, Seifert.orbifoldEulerChar, hs, hg]
    change 2 - ((if I.orientable then 2 * I.genus else I.genus : ℕ) : ℚ) - ((0 : ℕ) : ℚ) + _ ≤ 0 ↔ _
    cases I.orientable <;> simp <;> constructor <;> intro h <;> linarith
  rw [Seifert.HasAsphericalBase, hn, hc]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨fun i => ⟨(h₁ i).1, (h₁ i).2.1⟩, h₂, h₃⟩, fun i => (h₁ i).2.2⟩
  · rintro ⟨h, h'⟩
    exact ⟨fun i => ⟨(h.range i).1, (h.range i).2, h' i⟩, h.crosscap, h.char_le⟩

end Published3.Links.AsphericalBase
