/-
Codes of Seifert invariants, and when two of them belong to one manifold.
-/
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Code
import Canon.Lemmas.Links3.Proofs.Manifold3.SeifertSymbol
import Canon.Published3.Seifert.SymbolEquivalence

/-!
# Codes of Seifert invariants

The proofs that decide isomorphism of the groups of closed Seifert spaces write the invariants as a
code, with a list for the pairs.  The test of the codes is the equivalence of the symbols.

## Main results

* `Published3.Links.SeifertCode.symbol_eq_kleinBottleSymbol_iff`,
  `Published3.Links.SeifertCode.symbol_eq_pillowcaseSymbol_iff`: the codes of the flat manifold.
* `Published3.Links.SeifertCode.reverseSymbol_symbol`: reversed orientation.
* `Published3.Links.SeifertCode.seifertTest_iff`: the test.
-/

open LowDimensionalTopology.ClosedFibred Published3.Seifert

namespace Published3.Links.SeifertCode

/-- The symbol of a code, which forgets the order of the pairs. -/
abbrev symbol (c : SeifertCode) : Manifold3.SeifertSymbol :=
  SeifertSymbol.toSymbol (ofCode c)

/-- The parts of the symbol of a code. -/
theorem symbol_eq (c : SeifertCode) : symbol c = ⟨c.2.2, c.1.1, c.1.2, c.2.1⟩ :=
  Manifold3.SeifertSymbol.ext rfl rfl rfl
    ((Fin.univ_val_map _).trans (congrArg _ (List.ofFn_getElem (xs := c.2.1))))

/-- Two codes have one symbol exactly when they agree up to the order of the pairs. -/
theorem symbol_eq_iff (c d : SeifertCode) :
    symbol c = symbol d ↔ c.1 = d.1 ∧ c.2.1.Perm d.2.1 ∧ c.2.2 = d.2.2 := by
  rw [symbol_eq, symbol_eq, Manifold3.SeifertSymbol.mk.injEq, Multiset.coe_eq_coe, Prod.ext_iff]
  tauto

/-- The symbol of the fibration over the Klein bottle has one code, the one of the proofs. -/
theorem symbol_eq_kleinBottleSymbol_iff (c : SeifertCode) :
    symbol c = kleinBottleSymbol ↔ c = kleinCode := by
  have h : symbol kleinCode = kleinBottleSymbol := symbol_eq _
  rw [← h, symbol_eq_iff, Prod.ext_iff (x := c), Prod.ext_iff (x := c.2)]
  exact and_congr_right fun _ => and_congr_left fun _ => List.perm_nil

/-- The symbol of the fibration over the sphere has one code, the one of the proofs. -/
theorem symbol_eq_pillowcaseSymbol_iff (c : SeifertCode) :
    symbol c = pillowcaseSymbol ↔ c = pillowCode := by
  have h : symbol pillowCode = pillowcaseSymbol := symbol_eq _
  rw [← h, symbol_eq_iff, Prod.ext_iff (x := c), Prod.ext_iff (x := c.2)]
  exact and_congr_right fun _ => and_congr_left fun _ => List.perm_replicate (n := 4) (a := (2, 1))

/-- **Reversed orientation.**  The pairs of the reversed symbol are the mirrored pairs of the
proofs. -/
theorem reverseSymbol_symbol (c : SeifertCode) : reverseSymbol (symbol c) =
    symbol (c.1, mirrorPairs c.2.1, -c.2.2 - (c.2.1.length : ℤ)) := by
  rw [symbol_eq, symbol_eq]
  rfl

/-- **The test** of the codes says that the symbols are equivalent. -/
theorem seifertTest_iff (c d : SeifertCode) :
    seifertTest (c, d) = true ↔ IsEquivalentSymbol (symbol c) (symbol d) := by
  simp only [IsEquivalentSymbol, reverseSymbol_symbol, symbol_eq_kleinBottleSymbol_iff,
    symbol_eq_pillowcaseSymbol_iff, symbol_eq_iff, seifertTest, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, samePairs_iff, Prod.mk.injEq, List.perm_comm (l₁ := d.2.1),
    eq_comm (a := d.1)]
  tauto

end Published3.Links.SeifertCode
