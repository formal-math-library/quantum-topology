import Canon.Other.Proofs.Lemmas.Knot.Tangle.MoveSigns
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleCancellation
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LocalCut

/-!
# The bracket does not see a kink
-/

namespace Canon

open BarNatan CategoryTheory

namespace UnorientedVirtualTangleDiagram

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b}

/-- The states of a code, listed by themselves, are one block. -/
theorem bijective_joinState_refl (D : UnorientedVirtualTangleDiagram b) :
    Function.Bijective fun x : (_ : Unit) × Finset (Fin D.numCrossings) =>
      D.joinState (Function.Embedding.refl _) ∅ x.2 :=
  bijective_joinState (loc := fun _ : Unit => ∅) (fun _ _ => Finset.notMem_empty _)
    (fun _ _ _ => rfl) fun _ hL => ⟨(), (Finset.eq_empty_iff_forall_notMem.2 hL).symm⟩

/-- The two smoothings at an erased crossing split the states into two blocks. -/
theorem IsErasure.bijective_joinState {D' : UnorientedVirtualTangleDiagram b}
    {c : Fin D.numCrossings}
    {e : Fin D'.numCrossings → Fin D.numCrossings} (he : D.IsErasure {c} D' e) :
    Function.Bijective fun x : (_ : Bool) × Finset (Fin D'.numCrossings) =>
      D.joinState he.embedding (bif x.1 then insert c ∅ else ∅) x.2 := by
  refine UnorientedVirtualTangleDiagram.bijective_joinState
    (loc := fun a => bif a then insert c ∅ else ∅) (fun a i => ?_) ?_ fun L hL => ?_
  · exact he.embedding_not_mem (by cases a <;> simp) i
  · intro a a' h
    cases a <;> cases a' <;> simp_all
  · have hsub : L ⊆ {c} := fun x hx => by
      by_contra hx'
      obtain ⟨i, rfl⟩ := (he.exists_embedding_iff x).2 hx'
      exact hL i hx
    rcases Finset.subset_singleton_iff.1 hsub with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, by simp⟩]

end UnorientedVirtualTangleDiagram

namespace VirtualTangleDiagram

open UnorientedVirtualTangleDiagram

variable {b : ℕ} {D D' : VirtualTangleDiagram b} {k : Type*} [CommRing k]

/-- Taking out a kink keeps the bracket up to a homotopy equivalence whose degree is the change
of the writhe. -/
theorem IsReidemeisterOne.exists_homotopyEquiv (h : D.IsReidemeisterOne D') (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) :
    ∃ f : HomotopyEquiv (D.bracket k hD) (D'.bracket k hD'),
      IsHomogeneousMap ((D.numPositive : ℤ) - D.numNegative -
          (D'.numPositive - D'.numNegative)) f.hom ∧
        IsHomogeneousMap ((D'.numPositive : ℤ) - D'.numNegative -
          (D.numPositive - D.numNegative)) f.inv := by
  obtain ⟨-, c, s, e, hk, he, hsign⟩ := h
  have hc : ∀ i, he.embedding i ≠ c := fun i h =>
    (he.exists_embedding_iff c).1 ⟨i, h⟩ (Finset.mem_singleton_self c)
  have hn := numNegative_of_isErasure he hsign
  have hp := numPositive_of_isErasure he hsign
  rw [Finset.filter_singleton, isPositive_of_isKink hk] at hn hp
  rcases Nat.mod_two_eq_zero_or_one (s : ℕ) with hs | hs <;> simp [hs] at hn hp
  · have hcut := hk.isCut he (σ := ∅) (τ := insert c ∅) (by simp [hs]) (by simp [hs])
    obtain ⟨f, h₁, h₂, -⟩ := exists_homotopyEquiv_of_merge (k := k) hD hD' hc
      (Finset.notMem_empty c) he.bijective_joinState (bijective_joinState_refl _) (by simp; omega)
      (hcut.localMatch (he.embedding_not_mem (by simp)) (he.embedding_not_mem (by simp)))
      (hk.straightMatch he (by simp) (by simp [hs])) (.inl (c, s)) fun B h =>
        hcut.stateSaddle_eq_mergeAt hD _ _ (Finset.covBy_insert (Finset.notMem_empty c)) h
    exact ⟨f, (show (D.numPositive : ℤ) - D.numNegative - (D'.numPositive - D'.numNegative) = 1
      by omega) ▸ h₁, (show (D'.numPositive : ℤ) - D'.numNegative -
      (D.numPositive - D.numNegative) = -1 by omega) ▸ h₂⟩
  · have hcut := hk.isCut he (σ := insert c ∅) (τ := ∅) (by simp [hs]) (by simp [hs])
    obtain ⟨f, h₁, h₂, -⟩ := exists_homotopyEquiv_of_split (k := k) hD hD' hc
      (Finset.notMem_empty c) he.bijective_joinState (bijective_joinState_refl _) (by simp; omega)
      (hcut.localMatch (he.embedding_not_mem (by simp)) (he.embedding_not_mem (by simp)))
      (hk.straightMatch he (by simp) (by simp [hs])) (.inl (c, s)) fun B h =>
        hcut.stateSaddle_comp_relabel hD _ _ (Finset.covBy_insert (Finset.notMem_empty c)) h
    exact ⟨f, (show (D.numPositive : ℤ) - D.numNegative - (D'.numPositive - D'.numNegative) = -1
      by omega) ▸ h₁, (show (D'.numPositive : ℤ) - D'.numNegative -
      (D.numPositive - D.numNegative) = 1 by omega) ▸ h₂⟩

/-- Taking out a kink keeps the bracket up to homotopy. -/
theorem IsReidemeisterOne.nonempty_bracket_iso (h : D.IsReidemeisterOne D') (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) :
    Nonempty ((HomotopyCategory.quotient _ _).obj (D.bracket k hD) ≅
      (HomotopyCategory.quotient _ _).obj (D'.bracket k hD')) :=
  let ⟨f, _⟩ := h.exists_homotopyEquiv (k := k) hD hD'
  ⟨HomotopyCategory.isoOfHomotopyEquiv f⟩

end VirtualTangleDiagram

end Canon
