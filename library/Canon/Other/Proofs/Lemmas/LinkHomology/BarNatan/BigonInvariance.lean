import Canon.Other.Proofs.Lemmas.Knot.Tangle.MoveSigns
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LocalCut
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KinkInvariance
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SquareCancellation

/-!
# The bracket does not see a bigon
-/

namespace Canon

open BarNatan CategoryTheory

namespace UnorientedVirtualTangleDiagram

variable {b : ℕ} {D D' : UnorientedVirtualTangleDiagram b} {c d : Fin D.numCrossings}
  {e : Fin D'.numCrossings → Fin D.numCrossings}

/-- The four smoothings at two erased crossings split the states into four blocks. -/
theorem IsErasure.bijective_joinState_square (hcd : c ≠ d) (he : D.IsErasure {c, d} D' e) :
    Function.Bijective fun x : (_ : Bool × Bool) × Finset (Fin D'.numCrossings) =>
      D.joinState he.embedding (squareState ∅ c d x.1) x.2 := by
  refine UnorientedVirtualTangleDiagram.bijective_joinState (loc := squareState ∅ c d)
      (fun a i => ?_) ?_
    fun L hL => ?_
  · refine he.embedding_not_mem ?_ i
    rcases a with ⟨_ | _, _ | _⟩ <;> simp [squareState, Finset.insert_subset_iff]
  · intro a a' h
    have h₁ := congrArg (c ∈ ·) h
    have h₂ := congrArg (d ∈ ·) h
    rcases a with ⟨_ | _, _ | _⟩ <;> rcases a' with ⟨_ | _, _ | _⟩ <;>
      simp [squareState, hcd, hcd.symm] at h₁ h₂ ⊢
  · have hsub : ∀ x ∈ L, x = c ∨ x = d := fun x hx => by
      by_contra hx'
      obtain ⟨i, rfl⟩ := (he.exists_embedding_iff x).2 (by simpa using hx')
      exact hL i hx
    refine ⟨(decide (d ∈ L), decide (c ∈ L)), Finset.ext fun x => ?_⟩
    by_cases hxc : x = c
    · subst hxc
      by_cases hc : x ∈ L <;> by_cases hd : d ∈ L <;> simp [squareState, hc, hd, hcd]
    by_cases hxd : x = d
    · subst hxd
      by_cases hc : c ∈ L <;> by_cases hd : x ∈ L <;> simp [squareState, hc, hd, hxc]
    have hx : x ∉ L := fun h => (hsub x h).elim hxc hxd
    by_cases hc : c ∈ L <;> by_cases hd : d ∈ L <;> simp [squareState, hc, hd, hx, hxc, hxd]

end UnorientedVirtualTangleDiagram

namespace VirtualTangleDiagram

open UnorientedVirtualTangleDiagram

variable {b : ℕ} {D D' : VirtualTangleDiagram b} {k : Type*} [CommRing k]

/-- A bigon that starts at an even slot makes a square with a circle at one corner. -/
theorem exists_circleSquare_of_isBigon {c d : Fin D.numCrossings} {s t : Fin 4}
    {e : Fin D'.numCrossings → Fin D.numCrossings} (hD : D.IsPlanar)
    (hk : D.IsBigon c d s t) (hs : (s : ℕ) % 2 = 0)
    (he : D.IsErasure {c, d} D'.toUnorientedVirtualTangleDiagram e)
    (hsign : ∀ x, D'.isPositive x = D.isPositive (e x)) :
    (∃ (M₀ : LocalMatch D.toUnorientedVirtualTangleDiagram D.toUnorientedVirtualTangleDiagram
          he.embedding he.embedding (insert c ∅) ∅ Unit)
        (M₁ : LocalMatch D.toUnorientedVirtualTangleDiagram D.toUnorientedVirtualTangleDiagram
          he.embedding he.embedding (insert c ∅) (insert d (insert c ∅)) Unit) (x : D.Place),
      IsCircleSquare hD M₀ M₁ x) ∧
    (((∅ : Finset (Fin D.numCrossings)).card : ℤ) + 1 - D.numNegative =
      (∅ : Finset (Fin D'.numCrossings)).card - D'.numNegative) := by
  have hcd := hk.1
  have ht : (t : ℕ) % 2 = 0 := hk.2.2.2 ▸ hs
  have ho : ∀ i, he.embedding i ≠ c ∧ he.embedding i ≠ d := fun i =>
    ⟨fun h => (he.exists_embedding_iff c).1 ⟨i, h⟩ (Finset.mem_insert_self c _),
      fun h => (he.exists_embedding_iff d).1 ⟨i, h⟩
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self d))⟩
  have hn := numNegative_of_isErasure he hsign
  rw [Finset.filter_insert, Finset.filter_singleton, isPositive_of_isBigon hk] at hn
  obtain ⟨φ₀, h₀⟩ := hk.exists_isCut he (σ := insert c ∅) (τ := ∅) (by simp [hs])
    (by simp [ht, hcd.symm]) (by simp)
  obtain ⟨φ₁, h₁⟩ := hk.exists_isCut he (σ := insert c ∅) (τ := insert d (insert c ∅))
    (by simp [hs]) (by simp [ht, hcd.symm]) (by simp)
  have hσ : ∀ i, he.embedding i ∉ insert c (∅ : Finset (Fin D.numCrossings)) :=
    he.embedding_not_mem (by simp)
  refine ⟨⟨h₀.localMatch hσ (he.embedding_not_mem (by simp)),
    h₁.localMatch hσ (he.embedding_not_mem (by simp [Finset.insert_subset_iff])), .inl (c, s),
    ⟨fun i => (ho i).1, fun i => (ho i).2, hcd, Finset.notMem_empty c, Finset.notMem_empty d, ?_,
      fun B h => ?_, fun B h => ?_⟩⟩, ?_⟩
  · rw [h₀.localMatch_circles_symm, h₁.localMatch_circles_symm]
    simp only [IsCut.circleMap, Sum.elim_inr]
  · exact h₀.stateSaddle_comp_relabel hD _ _ (Finset.covBy_insert (Finset.notMem_empty c)) h
  · exact h₁.stateSaddle_eq_mergeAt hD _ _ (Finset.covBy_insert (by simp [hcd.symm])) h
  · cases hp : D.isPositive c <;> simp [hp] at hn <;> simp <;> omega

/-- A bigon that starts at an even slot can be taken out. -/
theorem nonempty_bracket_iso_of_isBigon {c d : Fin D.numCrossings} {s t : Fin 4}
    {e : Fin D'.numCrossings → Fin D.numCrossings} (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (hk : D.IsBigon c d s t) (hs : (s : ℕ) % 2 = 0)
    (he : D.IsErasure {c, d} D'.toUnorientedVirtualTangleDiagram e)
    (hsign : ∀ x, D'.isPositive x = D.isPositive (e x)) :
    Nonempty ((HomotopyCategory.quotient _ _).obj (D.bracket k hD) ≅
      (HomotopyCategory.quotient _ _).obj (D'.bracket k hD')) := by
  have ht : (t : ℕ) % 2 = 0 := hk.2.2.2 ▸ hs
  obtain ⟨⟨M₀, M₁, x, h⟩, hdeg⟩ := exists_circleSquare_of_isBigon hD hk hs he hsign
  obtain ⟨T, -, -, hf, hg, hh⟩ := exists_retraction_of_square (k := k) hD' h
    (he.bijective_joinState_square hk.1) (bijective_joinState_refl _) hdeg
    (hk.straightMatch he (by simp) (by simp [hs, hk.1]) (by simp [ht]))
  exact nonempty_bracket_iso_of_retraction hD hD' T hf hg hh

/-- Taking out a bigon keeps the bracket up to homotopy. -/
theorem IsReidemeisterTwo.nonempty_bracket_iso (h : D.IsReidemeisterTwo D') (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) :
    Nonempty ((HomotopyCategory.quotient _ _).obj (D.bracket k hD) ≅
      (HomotopyCategory.quotient _ _).obj (D'.bracket k hD')) := by
  obtain ⟨-, c, d, s, t, e, hk, he, hsign⟩ := h
  rcases Nat.mod_two_eq_zero_or_one (s : ℕ) with hs | hs
  · exact nonempty_bracket_iso_of_isBigon hD hD' hk hs he hsign
  · have key : ∀ t : Fin 4, (t : ℕ) % 2 = 1 → ((t + 1 : Fin 4) : ℕ) % 2 = 0 := by decide
    exact nonempty_bracket_iso_of_isBigon hD hD' hk.symm (key t (hk.2.2.2 ▸ hs))
      (Finset.pair_comm c d ▸ he) hsign

end VirtualTangleDiagram

end Canon
