import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StateBlocks

/-!
# Entries of maps into and out of blocks of states

A map into a block, put among all states, has its entries at the states of that block, with the
sign of the block; likewise a map out of a block.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram

open BarNatan CategoryTheory

variable {b : ℕ} {D : UnorientedVirtualTangleDiagram b} {O : Type} [Fintype O] [LinearOrder O]
  {o : O ↪ Fin D.numCrossings} {k : Type*} [CommRing k] {hD : D.IsPlanar}
  {κ : Type} [DecidableEq κ] {loc : κ → Finset (Fin D.numCrossings)} {a : κ}
  (h : Function.Bijective fun x : (_ : κ) × Finset O => D.joinState o (loc x.1) x.2)

/-- The entry of a map into a block at a state of that block. -/
theorem diagonal_comp_ι_apply {X : Finset O → UndottedCob k b}
    (φ : ∀ B, X B ⟶ ⟨stateSmoothing hD (D.joinState o (loc a) B)⟩) (B : Finset O)
    (hB : blockSign o (loc a) B = 0) :
    (Mat_.diagonal φ ≫ (stateSplitting k hD h).ι a) B (D.joinState o (loc a) B) = φ B := by
  refine (Mat_.diagonal_comp φ _ B _).trans ?_
  refine (congrArg (φ B ≫ ·) (dif_pos rfl)).trans ?_
  simp only [negOnePowIso, hB, pow_zero]
  exact (congrArg (fun f => φ B ≫ f ≫ eqToHom _) (one_smul k _)).trans
    ((congrArg (φ B ≫ ·) (Category.id_comp _)).trans (Category.comp_id _))

/-- A map into a block has no entries at other states. -/
theorem diagonal_comp_ι_apply_of_ne {X : Finset O → UndottedCob k b}
    (φ : ∀ B, X B ⟶ ⟨stateSmoothing hD (D.joinState o (loc a) B)⟩) (B : Finset O)
    {S : Finset (Fin D.numCrossings)} (hS : S ≠ D.joinState o (loc a) B) :
    (Mat_.diagonal φ ≫ (stateSplitting k hD h).ι a) B S = 0 := by
  refine (Mat_.diagonal_comp φ _ B _).trans ?_
  exact (congrArg (φ B ≫ ·) (dif_neg fun e => hS e.symm)).trans Limits.comp_zero

/-- The entry of a map out of a block at a state of that block. -/
theorem π_comp_apply {N : Mat_ (UndottedCob k b)}
    (G : blockStates o k hD (loc a) ⟶ N) (B : Finset O) (j : N.ι)
    (hB : blockSign o (loc a) B = 0) :
    ((stateSplitting k hD h).π a ≫ G) (D.joinState o (loc a) B) j = G B j := by
  refine (Mat_.comp_apply_of_unique_left ((stateSplitting k hD h).π a) G B fun z hz => ?_).trans ?_
  · refine dif_neg fun e => hz ?_
    simpa using h.injective (a₁ := ⟨a, z⟩) (a₂ := ⟨a, B⟩) e
  · refine (congrArg (· ≫ G B j) (dif_pos rfl)).trans ?_
    simp only [negOnePowIso, hB, pow_zero]
    exact (congrArg (fun f => (eqToHom _ ≫ f) ≫ G B j) (one_smul k _)).trans
      ((congrArg (· ≫ G B j) (Category.comp_id _)).trans (Category.id_comp _))

variable {P : UnorientedVirtualTangleDiagram b} {hP : P.IsPlanar} {o₀ : O ↪ Fin P.numCrossings}
  {loc₀ : Unit → Finset (Fin P.numCrossings)}
  (h₀ : Function.Bijective fun x : (_ : Unit) × Finset O => P.joinState o₀ (loc₀ x.1) x.2)

/-- A map out of a block into a code all of whose states form one block, entry by entry. -/
theorem π_comp_diagonal_comp_ι_apply
    (φ : ∀ B, (⟨stateSmoothing hD (D.joinState o (loc a) B)⟩ : UndottedCob k b) ⟶
      ⟨stateSmoothing hP (P.joinState o₀ (loc₀ ()) B)⟩)
    (B : Finset O) (hB : blockSign o (loc a) B = 0) (hB₀ : blockSign o₀ (loc₀ ()) B = 0) :
    ((stateSplitting k hD h).π a ≫ Mat_.diagonal φ ≫ (stateSplitting k hP h₀).ι ())
      (D.joinState o (loc a) B) (P.joinState o₀ (loc₀ ()) B) = φ B :=
  (π_comp_apply h _ B _ hB).trans (diagonal_comp_ι_apply h₀ φ B hB₀)

/-- Such a map has no entry into a state from any state but that of the same outer state. -/
theorem π_comp_diagonal_comp_ι_apply_of_ne
    (φ : ∀ B, (⟨stateSmoothing hD (D.joinState o (loc a) B)⟩ : UndottedCob k b) ⟶
      ⟨stateSmoothing hP (P.joinState o₀ (loc₀ ()) B)⟩)
    (B : Finset O) {S : Finset (Fin D.numCrossings)} (hS : S ≠ D.joinState o (loc a) B) :
    ((stateSplitting k hD h).π a ≫ Mat_.diagonal φ ≫ (stateSplitting k hP h₀).ι ())
      S (P.joinState o₀ (loc₀ ()) B) = 0 := by
  refine (Mat_.comp_apply ((stateSplitting k hD h).π a)
    (Mat_.diagonal φ ≫ (stateSplitting k hP h₀).ι ()) S (P.joinState o₀ (loc₀ ()) B)).trans
    (Finset.sum_eq_zero fun z _ => ?_)
  by_cases hz : D.joinState o (loc a) z = S
  · have hne : z ≠ B := fun e => hS (e ▸ hz.symm)
    exact (congrArg (_ ≫ ·) (diagonal_comp_ι_apply_of_ne h₀ φ z fun e => hne
      (by simpa using h₀.injective (a₁ := ⟨(), z⟩) (a₂ := ⟨(), B⟩) e.symm))).trans Limits.comp_zero
  · exact (congrArg (· ≫ _) (dif_neg hz)).trans Limits.zero_comp

/-- The states of a code, listed by themselves, have no sign. -/
theorem blockSign_refl (D : UnorientedVirtualTangleDiagram b) (B : Finset (Fin D.numCrossings)) :
    blockSign (Function.Embedding.refl _) (∅ : Finset (Fin D.numCrossings)) B = 0 := by
  have h₁ : ((B ×ˢ B).filter fun x => x.1 < x.2 ∧
      Function.Embedding.refl _ x.2 < Function.Embedding.refl _ x.1) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x _ h => lt_asymm h.1 h.2
  rw [blockSign, h₁, Finset.product_empty, Finset.filter_empty]
  rfl

/-- A state of a code, listed by itself, is that state. -/
theorem joinState_refl (D : UnorientedVirtualTangleDiagram b) (B : Finset (Fin D.numCrossings)) :
    D.joinState (Function.Embedding.refl _) ∅ B = B :=
  (Finset.union_empty _).trans Finset.map_refl

end Canon.UnorientedVirtualTangleDiagram
