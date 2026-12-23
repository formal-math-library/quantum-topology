import Canon.Lemmas.Braid.OrthoschemeComplex.StarChart

/-!
# The top of a chart of the dual simple elements

The orthoscheme complex of a braid group is studied in copies of the ordered set of dual simple
elements, for instance the noncrossing partitions (`Braid.DualChart`). The element
`Braid.DualChart.top` of such a copy is the copy of the official dual Garside element
`Braid.dualGarside` and of no other simple element; both are singled out as the greatest elements
of their ordered sets.
-/

namespace SharedLemmas

open Braid

variable {n : ℕ} {P : Type*} [PartialOrder P] (G : DualChart n P) {c : P}

/-- An element of a copy of the simple elements stands for the dual Garside element exactly when it
is the top. -/
theorem dualChart_symm_eq_dualGarside_iff :
    (G.simple.symm c : BraidGroup n) = dualGarside n ↔ c = G.top :=
  ⟨fun h => G.high_injective (h.trans G.high_top.symm), fun h => h ▸ G.high_top⟩

/-- An element of a copy of the simple elements is the greatest one exactly when it stands for the
dual Garside element. -/
theorem dualChart_isTop_iff : IsTop c ↔ (G.simple.symm c : BraidGroup n) = dualGarside n := by
  rw [dualChart_symm_eq_dualGarside_iff]
  exact ⟨fun h => (G.le_top c).antisymm (h G.top), fun h => h ▸ G.le_top⟩

/-- The dual Garside element is the only simple element of which every simple element is a prefix,
as its copy is the only greatest element of a chart. -/
theorem forall_dualPrefixLE_iff (s : Garside.simples (bandGenerators n) (dualGarside n)) :
    (∀ t : Garside.simples (bandGenerators n) (dualGarside n),
      dualPrefixLE (t : BraidGroup n) s) ↔ G.simple s = G.top := by
  rw [← dualChart_symm_eq_dualGarside_iff, ← dualChart_isTop_iff]
  simp only [IsTop, G.simple.surjective.forall, G.le_iff]

end SharedLemmas
