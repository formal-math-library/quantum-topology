import Canon.ThreeDIndex.Index

/-!
# Where the 3D index is well defined its sum converges

The index is well defined at a row of turning numbers when up to each power of `q ^ (1 / 2)` only
finitely many summands have a non-zero coefficient.  This says that the summands are a summable
family of Laurent series.

## Main results

* `TuraevViro.GluedTetrahedra.isWellDefinedAt_iff_exists_summableFamily`
-/

open HahnSeries

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- **The index is well defined exactly when its sum converges** in the Laurent series in
`q ^ (1 / 2)`, where each coefficient is then a finite sum of integers. -/
theorem isWellDefinedAt_iff_exists_summableFamily (Q : T.Tet → Fin 3) (B : Finset T.Edge)
    (ω : T.Tet → Fin 3 → ℤ) :
    T.IsWellDefinedAt Q B ω ↔ ∃ s : SummableFamily ℤ ℤ ({e // e ∈ B} → ℤ),
      ∀ k, s k = T.quadSummand Q ω (T.extendWeights B k) := by
  constructor
  · intro h
    refine ⟨⟨fun k => T.quadSummand Q ω (T.extendWeights B k), ?_, fun j =>
      (h j).subset fun k hk => ⟨j, le_rfl, hk⟩⟩, fun _ => rfl⟩
    refine Set.IsPWO.mono (((h 0).toFinset.isPWO_bUnion.2 fun k _ =>
      (T.quadSummand Q ω (T.extendWeights B k)).isPWO_support).union
        (Set.isPWO_iff_isWF.2 (BddBelow.isWF (bddBelow_Ioi (a := (0 : ℤ)))))) ?_
    rintro j ⟨_, ⟨k, rfl⟩, hk⟩
    rcases le_or_gt j 0 with hj | hj
    · exact Or.inl (Set.mem_biUnion ((h 0).mem_toFinset.2 ⟨j, hj, hk⟩) hk)
    · exact Or.inr hj
  · rintro ⟨s, hs⟩ n
    obtain ⟨m, hm⟩ : BddBelow (⋃ k, (s k).support) := by
      rcases (⋃ k, (s k).support).eq_empty_or_nonempty with hU | hU
      · rw [hU]
        exact bddBelow_empty
      · exact ⟨_, fun d hd => Set.IsWF.min_le s.isPWO_iUnion_support.isWF hU hd⟩
    refine ((Set.finite_Icc m n).biUnion fun d _ => s.finite_co_support d).subset ?_
    rintro k ⟨d, hd, hne⟩
    rw [← hs k] at hne
    exact Set.mem_biUnion ⟨hm (Set.mem_iUnion.2 ⟨k, hne⟩), hd⟩ hne

end TuraevViro.GluedTetrahedra
