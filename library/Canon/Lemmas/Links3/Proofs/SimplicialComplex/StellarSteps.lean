import Canon.Lemmas.Links3.Proofs.SimplicialComplex.PachnerSphere
import Canon.Lemmas.Links3.SimplicialComplex.StellarEquivalence

/-!
# Steps of stellar and bistellar equivalence

The proof of Pachner's theorem handles a finite complex as the set `Pachner.augment K` of its
simplices together with the empty set. Its chains `Pachner.Chain` of steps `Pachner.Step` are the
official equivalences, the stellar one for the parameter `none` and the bistellar one in dimension
`n` for the parameter `some (n + 1)`. A step is an exchange or renames the vertices.
-/

open Finset Pachner

namespace Published3.Links.StellarSteps

variable {V : Type*} [DecidableEq V] {K L : PreAbstractSimplicialComplex V} {A B : Finset V}

/-- The set of simplices of a complex and the empty set is a finite complex exactly when the complex
has finitely many simplices. -/
theorem isFiniteComplex_augment_iff : IsFiniteComplex (augment K) ↔ K.faces.Finite := by
  refine ⟨fun h ↦ ?_, isFiniteComplex_augment⟩
  obtain ⟨U, hU⟩ := h.bounded
  exact U.powerset.finite_toSet.subset fun t ht ↦ mem_powerset.2 (hU t (Or.inr ht))

/-- The exchanges that can be made are the official ones. -/
theorem isExchange_augment_iff (hK : K.faces.Finite) :
    IsExchange (augment K) A B ↔ IsExchangePair K A B := by
  rw [isExchangePair_iff]
  constructor
  · intro h
    have hA (t : Finset V) : A ∪ t ∈ augment K ↔ A ∪ t ∈ K.faces :=
      mem_augment_iff_of_nonempty (h.nonempty_left.mono subset_union_left)
    refine ⟨(mem_augment_iff_of_nonempty h.nonempty_left).1 h.mem, h.nonempty_right,
      fun hB ↦ h.not_mem (Or.inr hB), h.disjoint, fun t ht ↦ ?_⟩
    rw [← hA, ← hA, h.union_mem_iff (isFiniteComplex_augment hK) ht.symm]
  · rintro ⟨hA, hB, hB', hd, h⟩
    have hn := (K.isRelLowerSet_faces hA).1
    exact ⟨hn, hB, hd, Or.inr hA, fun h' ↦ hB' ((mem_augment_iff_of_nonempty hB).1 h'),
      fun t ht hBt hm ↦ Or.inr ((h t ht.symm).2 ⟨hBt,
        (mem_augment_iff_of_nonempty (hn.mono subset_union_left)).1 hm⟩)⟩

/-- The result of an exchange is the official one. -/
theorem augment_exchange (hA : A.Nonempty) :
    augment (Published3.exchange K A B) = Pachner.exchange (augment K) A B := by
  ext t
  have e : A ∪ t \ (A ∪ B) = A ∪ t \ B := by grind
  rw [Pachner.mem_exchange, mem_augment_iff_of_nonempty (t := A ∪ t \ B)
    (hA.mono subset_union_left), mem_augment, mem_augment]
  constructor
  · rintro (rfl | ⟨ht, hAt⟩ | ⟨-, hAt, ht⟩)
    · exact ⟨fun h ↦ hA.ne_empty (subset_empty.1 h), Or.inl (Or.inl rfl)⟩
    · exact ⟨hAt, Or.inl (Or.inr ht)⟩
    · exact ⟨hAt, Or.inr (e ▸ ht)⟩
  · rintro ⟨hAt, (rfl | ht) | ht⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨ht, hAt⟩)
    · obtain rfl | hn := t.eq_empty_or_nonempty
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hn, hAt, e.symm ▸ ht⟩)

/-- The steps without a restriction are the stellar exchanges and the renamings. -/
theorem step_none_iff : Step none (augment K) (augment L) ↔ K.faces.Finite ∧
    ((∃ A B, IsExchangePair K A B ∧ L = Published3.exchange K A B) ∨
      ∃ π : Equiv.Perm V, L = K.map π) := by
  rw [Step, isFiniteComplex_augment_iff]
  refine and_congr_right fun hK ↦ or_congr (exists₂_congr fun A B ↦ ?_) (exists_congr fun π ↦ ?_)
  · rw [isExchange_augment_iff hK]
    refine and_congr_right fun h ↦ ?_
    rw [← augment_exchange (K.isRelLowerSet_faces h.mem).1, augment_injective.eq_iff]
    exact and_iff_right fun d hd ↦ absurd hd (by simp)
  · rw [← augment_map, augment_injective.eq_iff]

/-- The steps with the parameter `n + 1` are the bistellar moves in dimension `n` and the
renamings. -/
theorem step_some_iff {n : ℕ} : Step (some (n + 1)) (augment K) (augment L) ↔
    K.faces.Finite ∧ (K.IsBistellarMoveOfDim n L ∨ ∃ π : Equiv.Perm V, L = K.map π) := by
  rw [Step, isFiniteComplex_augment_iff]
  refine and_congr_right fun hK ↦ or_congr ⟨?_, fun h ↦ ?_⟩ (exists_congr fun π ↦ ?_)
  · rintro ⟨A, B, h, hadm, hL⟩
    obtain ⟨L', hL', e⟩ := exists_isBistellarMoveOfDim (isFiniteComplex_augment hK) h hadm
    rwa [augment_injective (hL.trans e.symm)]
  · obtain ⟨A, B, hAB, rfl⟩ := isBistellarMoveOfDim_iff.1 h
    have hA := (K.isRelLowerSet_faces hAB.mem).1
    refine ⟨A, B, (isExchange_augment_iff hK).2 hAB.isExchangePair, fun d hd ↦ ?_,
      augment_exchange hA⟩
    obtain rfl : n + 1 = d := by simpa using hd
    refine ⟨hAB.card_add_card, fun w hAw hBw hw ↦ ?_⟩
    by_contra hne
    have hw' : w ∈ (K.link A).faces := ⟨nonempty_iff_ne_empty.2 hne, hAw.symm, union_comm A w ▸
      (mem_augment_iff_of_nonempty (hA.mono subset_union_left)).1 hw⟩
    rw [hAB.link_eq] at hw'
    exact hne (disjoint_self.1 (hBw.mono_left hw'.2.subset))
  · rw [← augment_map, augment_injective.eq_iff]

/-- A chain of steps between complexes is a chain of the corresponding official steps. -/
theorem chain_iff {D : Option ℕ} {r : PreAbstractSimplicialComplex V →
      PreAbstractSimplicialComplex V → Prop}
    (h : ∀ K L, Step D (augment K) (augment L) ↔ r K L) :
    Chain D (augment K) (augment L) ↔ Relation.ReflTransGen r K L := by
  refine ⟨fun hKL ↦ ?_, fun hKL ↦ hKL.lift augment fun K L ↦ (h K L).2⟩
  suffices key : ∀ M, Chain D (augment K) M → ∃ L, augment L = M ∧ Relation.ReflTransGen r K L by
    obtain ⟨L', e, hL'⟩ := key _ hKL
    rwa [← augment_injective e]
  intro M hM
  induction hM with
  | refl => exact ⟨K, rfl, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨L, rfl, hL⟩ := ih
    obtain ⟨L', -, rfl⟩ := isFiniteComplex_iff.1 hstep.isFiniteComplex
    exact ⟨L', rfl, hL.tail ((h L L').1 hstep)⟩

variable [Infinite V]

/-- Between finite complexes the chains without a restriction are the stellar equivalences. -/
theorem chain_none_iff (hK : K.faces.Finite) :
    Chain none (augment K) (augment L) ↔ StellarEquivalent K L :=
  (chain_iff fun _ _ ↦ step_none_iff).trans (stellarEquivalent_iff_exchanges hK).symm

/-- Between finite complexes the chains with the parameter `n + 1` are the bistellar equivalences in
dimension `n`. -/
theorem chain_some_iff {n : ℕ} (hK : K.faces.Finite) :
    Chain (some (n + 1)) (augment K) (augment L) ↔ BistellarEquivalent n K L :=
  (chain_iff fun _ _ ↦ step_some_iff).trans (bistellarEquivalent_iff_steps hK).symm

end Published3.Links.StellarSteps
