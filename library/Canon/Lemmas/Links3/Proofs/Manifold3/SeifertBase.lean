/-
The orbifold characteristic of the base of a Seifert symbol.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.BaseTypes
import Canon.Published3.Seifert.NonDihedralTriples
import Canon.Published3.Seifert.OrbifoldEulerCharacteristic

/-!
# The base orbifold of a Seifert symbol

The classification of the exceptional Seifert symbols computes the characteristic of the base from
the pairs of a symbol.  It is the official Euler characteristic of the orbifold whose cone points
have the multiplicities of the pairs as orders.  The six triples of multiplicities in this
classification are the official ones.
-/

open NormalSurfaces.SeifertClass Manifold3

namespace Published3.Links.SeifertBase

/-- **The characteristic of the base** of a Seifert symbol is the Euler characteristic of the closed
orbifold with the multiplicities of the pairs, in any order, as orders of its cone points. -/
theorem baseChar_eq (I : SeifertSymbol) {r : ℕ} (α : Fin r → ℕ)
    (h : I.pairs.map Prod.fst = Finset.univ.val.map α) :
    baseChar I = Seifert.orbifoldEulerChar I.orientableBase I.genus 0 α := by
  have e : (I.pairs.map fun x => 1 - (x.1 : ℚ)⁻¹).sum = ∑ i, (1 - (α i : ℚ)⁻¹) := by
    have := congrArg (fun s : Multiset ℕ => (s.map fun a : ℕ => 1 - (a : ℚ)⁻¹).sum) h
    rw [Multiset.map_map, Multiset.map_map] at this
    exact this
  rw [baseChar, Seifert.orbifoldEulerChar, e, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  cases I.orientableBase <;> simp

/-- The multiplicities of the pairs of a symbol can be listed. -/
theorem exists_eq_map (I : SeifertSymbol) :
    ∃ (r : ℕ) (α : Fin r → ℕ), I.pairs.map Prod.fst = Finset.univ.val.map α := by
  obtain ⟨l, hl⟩ := Quot.exists_rep (I.pairs.map Prod.fst)
  refine ⟨l.length, l.get, hl.symm.trans ?_⟩
  rw [Fin.univ_val_map, List.ofFn_get]
  rfl

/-- The six triples of multiplicities are the official ones. -/
theorem mem_rigidTriples_iff (s : Multiset ℕ) :
    s ∈ rigidTriples ↔ s ∈ Seifert.nonDihedralTriples := by
  simp [rigidTriples, Seifert.nonDihedralTriples]

end Published3.Links.SeifertBase
